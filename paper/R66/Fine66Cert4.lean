import Fine66Base

namespace Article169.Fine66
set_option maxHeartbeats 64000000
set_option maxRecDepth 65536
theorem cert4 : check 4 := by decide +kernel
#print axioms cert4
end Article169.Fine66
