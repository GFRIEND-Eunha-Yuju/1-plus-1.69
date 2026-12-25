import Article169.Joint
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 25000000
namespace Article169.Top
open Tables
theorem six :
    units [0,0,0,0,0,0,0,0,0,0,0] ≤ 0 ∧
    units [0,0,0,0,0,0,0,0,0,0,1] ≤ 0 ∧
    units [0,0,0,0,0,0,0,0,0,0,2] ≤ 0 ∧
    units [0,0,0,0,0,0,0,0,0,1,1] ≤ 0 ∧
    units [0,0,0,0,0,0,0,0,0,1,2] ≤ 0 ∧
    units [0,0,0,0,0,0,0,0,0,2,2] ≤ 0 := by decide +kernel
end Article169.Top
