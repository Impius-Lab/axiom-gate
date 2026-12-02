;; fixtures/ffi/math_oracle.wat
(module
  ;; Export 2 linear memory pages (128 KiB)
  (memory (export "memory") 2)

  ;; Guest bump allocator pointer initialized past page header at offset 1024
  (global $bump_ptr (mut i32) (i32.const 1024))

  ;; Exports guest memory allocator
  (func $axiom_guest_alloc (export "axiom_guest_alloc") (param $size i32) (result i32)
    (local $old i32)
    ;; Align size to 8 bytes: size = (size + 7) & ~7
    (local.set $size (i32.and (i32.add (local.get $size) (i32.const 7)) (i32.const -8)))
    (local.set $old (global.get $bump_ptr))
    (global.set $bump_ptr (i32.add (local.get $old) (local.get $size)))
    (local.get $old)
  )

  ;; add_u64: returns a + b
  (func $add_u64 (export "add_u64") (param $a i64) (param $b i64) (result i64)
    (i64.add (local.get $a) (local.get $b))
  )

  ;; vector_dot_product: reads f64 slices from ptr_a and ptr_b of length len
  (func $vector_dot_product (export "vector_dot_product")
    (param $ptr_a i32)
    (param $ptr_b i32)
    (param $len i32)
    (result f64)
    (local $sum f64)
    (local $i i32)
    (local.set $sum (f64.const 0.0))
    (local.set $i (i32.const 0))
    (block $exit
      (loop $loop
        ;; if i >= len, break
        (br_if $exit (i32.ge_s (local.get $i) (local.get $len)))
        ;; sum += load(ptr_a + i*8) * load(ptr_b + i*8)
        (local.set $sum
          (f64.add
            (local.get $sum)
            (f64.mul
              (f64.load (i32.add (local.get $ptr_a) (i32.shl (local.get $i) (i32.const 3))))
              (f64.load (i32.add (local.get $ptr_b) (i32.shl (local.get $i) (i32.const 3))))
            )
          )
        )
        (local.set $i (i32.add (local.get $i) (i32.const 1)))
        (br $loop)
      )
    )
    (local.get $sum)
  )

  ;; dgemm_sandboxed: C = alpha * (A * B) + beta * C
  ;; Assumes row-major layout, trans_a == 0, trans_b == 0
  (func $dgemm_sandboxed (export "dgemm_sandboxed")
    (param $trans_a i32)
    (param $trans_b i32)
    (param $m i32)
    (param $n i32)
    (param $k i32)
    (param $alpha f64)
    (param $ptr_a i32)
    (param $ptr_b i32)
    (param $beta f64)
    (param $ptr_c i32)
    (result i32)
    (local $i i32)
    (local $j i32)
    (local $p i32)
    (local $sum f64)
    (local $c_offset i32)

    (local.set $i (i32.const 0))
    (block $row_exit
      (loop $row_loop
        (br_if $row_exit (i32.ge_s (local.get $i) (local.get $m)))
        (local.set $j (i32.const 0))
        (block $col_exit
          (loop $col_loop
            (br_if $col_exit (i32.ge_s (local.get $j) (local.get $n)))

            ;; Compute dot product of row i of A and col j of B
            (local.set $sum (f64.const 0.0))
            (local.set $p (i32.const 0))
            (block $inner_exit
              (loop $inner_loop
                (br_if $inner_exit (i32.ge_s (local.get $p) (local.get $k)))
                ;; sum += A[i * k + p] * B[p * n + j]
                (local.set $sum
                  (f64.add
                    (local.get $sum)
                    (f64.mul
                      (f64.load
                        (i32.add
                          (local.get $ptr_a)
                          (i32.shl
                            (i32.add (i32.mul (local.get $i) (local.get $k)) (local.get $p))
                            (i32.const 3)
                          )
                        )
                      )
                      (f64.load
                        (i32.add
                          (local.get $ptr_b)
                          (i32.shl
                            (i32.add (i32.mul (local.get $p) (local.get $n)) (local.get $j))
                            (i32.const 3)
                          )
                        )
                      )
                    )
                  )
                )
                (local.set $p (i32.add (local.get $p) (i32.const 1)))
                (br $inner_loop)
              )
            )

            ;; C[i * n + j] = alpha * sum + beta * C[i * n + j]
            (local.set $c_offset
              (i32.add
                (local.get $ptr_c)
                (i32.shl
                  (i32.add (i32.mul (local.get $i) (local.get $n)) (local.get $j))
                  (i32.const 3)
                )
              )
            )
            (f64.store
              (local.get $c_offset)
              (f64.add
                (f64.mul (local.get $alpha) (local.get $sum))
                (f64.mul (local.get $beta) (f64.load (local.get $c_offset)))
              )
            )

            (local.set $j (i32.add (local.get $j) (i32.const 1)))
            (br $col_loop)
          )
        )
        (local.set $i (i32.add (local.get $i) (i32.const 1)))
        (br $row_loop)
      )
    )
    (local.get $ptr_c)
  )

  ;; string_reverse: reverses len bytes from ptr_src into ptr_dst
  (func $string_reverse (export "string_reverse")
    (param $ptr_src i32)
    (param $ptr_dst i32)
    (param $len i32)
    (result i32)
    (local $i i32)
    (local.set $i (i32.const 0))
    (block $exit
      (loop $loop
        (br_if $exit (i32.ge_s (local.get $i) (local.get $len)))
        ;; dst[i] = src[len - 1 - i]
        (i32.store8
          (i32.add (local.get $ptr_dst) (local.get $i))
          (i32.load8_u
            (i32.add
              (local.get $ptr_src)
              (i32.sub (i32.sub (local.get $len) (i32.const 1)) (local.get $i))
            )
          )
        )
        (local.set $i (i32.add (local.get $i) (i32.const 1)))
        (br $loop)
      )
    )
    (local.get $ptr_dst)
  )
)
