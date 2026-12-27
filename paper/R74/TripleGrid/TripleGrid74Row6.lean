import TripleGrid74Core

set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 24000000
namespace Article169.TripleGrid74
open Finset Sift

theorem rows6 : ∀ i ∈ range 1, rowOk (i+432) := by decide +kernel

end Article169.TripleGrid74
