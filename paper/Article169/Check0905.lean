import Article169.Pattern

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 50000000
namespace Article169.Pattern

def dataCheck0905 : List (List ℕ) := [
  [0,1,1,1,1,1,2,2,4],
  [0,1,1,1,1,1,2,2,5],
  [0,1,1,1,1,1,2,3,3],
  [0,1,1,1,1,2,2,2,2],
  [0,1,1,1,1,2,2,2,3],
  [0,1,1,1,2,2,2,2,2],
  [1,1,1,1,1,1,1,1,1],
  [1,1,1,1,1,1,1,1,2],
  [1,1,1,1,1,1,1,1,3],
  [1,1,1,1,1,1,1,1,4],
  [1,1,1,1,1,1,1,1,5],
  [1,1,1,1,1,1,1,2,2],
  [1,1,1,1,1,1,1,2,3],
  [1,1,1,1,1,1,1,2,4],
  [1,1,1,1,1,1,1,3,3],
  [1,1,1,1,1,1,2,2,2],
  [1,1,1,1,1,1,2,2,3],
  [1,1,1,1,1,2,2,2,2]]

theorem okCheck0905 : dataCheck0905.all (fun s => decide (score s ≤ -83617927)) = true := by
  decide +kernel

end Article169.Pattern
