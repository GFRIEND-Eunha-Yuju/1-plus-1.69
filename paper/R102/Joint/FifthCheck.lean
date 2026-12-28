import FifthFees
set_option maxRecDepth 450000
set_option maxHeartbeats 2800000000
namespace Article169.FifthFees
theorem check : (Z18.labels 5).all test = true := by decide +kernel
#print axioms check
end Article169.FifthFees
