import Fine66Base

namespace Article169.Fine66
set_option maxHeartbeats 64000000
set_option maxRecDepth 65536
theorem cert3 : check 3 := by decide +kernel
#print axioms cert3
end Article169.Fine66
