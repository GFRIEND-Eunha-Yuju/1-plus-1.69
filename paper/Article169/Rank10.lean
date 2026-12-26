import Article169.X01
import Article169.X08
import Article169.Check1000

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 50000000
namespace Article169.Pattern

theorem sign10 : (X01.enum X08.pr 10 1149 0).all (fun s => decide (score s ≤ -510418868)) = true := by
  have h : X01.enum X08.pr 10 1149 0 =
      dataCheck1000 := by decide +kernel
  rw [h]
  exact okCheck1000

end Article169.Pattern
