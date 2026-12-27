import TripleGrid74Cost
import TripleGrid74Index
import TripleGrid74Row0
import TripleGrid74Row1
import TripleGrid74Row2
import TripleGrid74Row3
import TripleGrid74Row4
import TripleGrid74Row5
import TripleGrid74Row6

set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 24000000
namespace Article169.TripleGrid74
open Finset Sift

private theorem rows : ∀ t ∈ range 433, rowOk t := by
  intro t ht
  have h := mem_range.mp ht
  by_cases h0 : t < 72
  · have hh := rows0 (t - 0) (mem_range.mpr (by omega))
    rwa [Nat.sub_add_cancel (by omega : 0 ≤ t)] at hh
  by_cases h1 : t < 144
  · have hh := rows1 (t - 72) (mem_range.mpr (by omega))
    rwa [Nat.sub_add_cancel (by omega : 72 ≤ t)] at hh
  by_cases h2 : t < 216
  · have hh := rows2 (t - 144) (mem_range.mpr (by omega))
    rwa [Nat.sub_add_cancel (by omega : 144 ≤ t)] at hh
  by_cases h3 : t < 288
  · have hh := rows3 (t - 216) (mem_range.mpr (by omega))
    rwa [Nat.sub_add_cancel (by omega : 216 ≤ t)] at hh
  by_cases h4 : t < 360
  · have hh := rows4 (t - 288) (mem_range.mpr (by omega))
    rwa [Nat.sub_add_cancel (by omega : 288 ≤ t)] at hh
  by_cases h5 : t < 432
  · have hh := rows5 (t - 360) (mem_range.mpr (by omega))
    rwa [Nat.sub_add_cancel (by omega : 360 ≤ t)] at hh
  by_cases h6 : t < 433
  · have hh := rows6 (t - 432) (mem_range.mpr (by omega))
    rwa [Nat.sub_add_cancel (by omega : 432 ≤ t)] at hh
  omega

variable {N : ℕ}
theorem main000 (hn : threshold ≤ N) (he : Even N) :
    (∑ t ∈ (J12a.band N 0).powersetCard 3, BG17.main N t) ≤
      0.00160891918284432 * (T09.X N * Q11.density (small N ordinary)) := by
  exact main_of_rows verifiedCost verifiedIndex rows hn he

#print axioms main000
end Article169.TripleGrid74
