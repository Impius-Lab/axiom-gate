;; fixtures/ffi/malicious_oob.wat
(module
  ;; Single 64 KiB linear memory page
  (memory (export "memory") 1)

  ;; Attempts to load 4 bytes from offset 0xFFFF_FFFF (-1)
  (func (export "trigger_oob_read") (result i32)
    (i32.load (i32.const -1))
  )

  ;; Attempts to store 4 bytes to offset 0xFFFF_FFFF (-1)
  (func (export "trigger_oob_write") (param $val i32)
    (i32.store (i32.const -1) (local.get $val))
  )

  ;; Signed integer division by zero
  (func (export "trigger_div_zero") (result i32)
    (i32.div_s (i32.const 42) (i32.const 0))
  )

  ;; Explicit unreachable instruction
  (func (export "trigger_unreachable")
    (unreachable)
  )
)
