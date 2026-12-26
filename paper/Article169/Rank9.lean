import Article169.X01
import Article169.X08
import Article169.Check0900
import Article169.Check0901
import Article169.Check0902
import Article169.Check0903
import Article169.Check0904
import Article169.Check0905

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 50000000
namespace Article169.Pattern

theorem sign9 : (X01.enum X08.pr 9 1149 0).all (fun s => decide (score s ≤ -83617927)) = true := by
  have h : X01.enum X08.pr 9 1149 0 =
      dataCheck0900 ++
      dataCheck0901 ++
      dataCheck0902 ++
      dataCheck0903 ++
      dataCheck0904 ++
      dataCheck0905 := by decide +kernel
  rw [h]
  simp only [List.all_append, okCheck0900, okCheck0901, okCheck0902, okCheck0903, okCheck0904, okCheck0905, Bool.and_true]

end Article169.Pattern
