import CompactWireFixed

namespace GoldbachBelowTwo.Upper170.TrackG

open Filter Finset Classical Sieve GoldbachBelowTwo.Distribution
open Lower170 Lower170.Decomp Lower170.Wire.Transfer
open Distribution.TransferEuler.Inputs

/-- Exact rank-six k=2 target requested by the G4 stage ABI. -/
def G4K2 : Prop :=
  EvLowerEven
    (fun N ↦ pza4RefStageDensity (fun _ ↦ 233 / 384) N 2 -
      pza4RefStageDensity (fun _ ↦ 233 / 384) N 3)
    (7498788642322 / 10 ^ (15 : ℕ)) g4EulerScale

/-- The available Euler-cut wrapper reduces the target to the compact certificate. -/
theorem G4K2_of_compact
    (hM : MertensRSPremise) (hCompact : G4RankSixCompactBound) : G4K2 := by
  have hRank := g4_rank_six_bound_of_compact_euler hM hCompact
  change EvLowerEven (g4SignedDrop 2 6) _ _ at hRank
  rw [show (6 : ℕ) = 2 + 4 from rfl,
    funext (g4SignedDrop_eq_ref_sub 2)] at hRank
  exact hRank

end GoldbachBelowTwo.Upper170.TrackG
