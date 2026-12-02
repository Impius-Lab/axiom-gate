;; fixtures/ffi/infinite_loop.wat
(module
  ;; Unconditional infinite loop branch
  (func (export "run_forever")
    (loop $inf
      (br $inf)
    )
  )

  ;; Counted loop for deterministic fuel consumption benchmarking
  (func (export "spin_iterations") (param $iterations i32)
    (local $i i32)
    (local.set $i (i32.const 0))
    (block $exit
      (loop $loop
        (br_if $exit (i32.ge_s (local.get $i) (local.get $iterations)))
        (local.set $i (i32.add (local.get $i) (i32.const 1)))
        (br $loop)
      )
    )
  )
)
