import TripleGrid74Core

set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 24000000
namespace Article169.TripleGrid74
open Finset Sift

theorem rows4 : ∀ i ∈ range 72, rowOk (i+288) := by decide +kernel

end Article169.TripleGrid74
