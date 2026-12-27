import StageAssembly
import GoldbachBelowTwo.Upper170.TreeStage5Prefix

namespace GoldbachBelowTwo.Upper170.TrackG

open Finset Classical
open Sieve Linear Lower170.Wire.Transfer Lower170.Decomp
open PrunePrice TreeMass TreeMass.Sample TreeMass.Stage5

/-- Signed prefix decomposition on the physical reference tree, with no selector. -/
noncomputable def g4SignedDrop (stage rank N : ℕ) : ℝ :=
  ∑ top ∈ (PZA4 N).powerset.filter (fun top ↦ top.card = rank),
    ((-1 : ℝ) ^ rank * ∏ p ∈ top, gShift p) *
      (altW gShift (relTree (prunedRef g4StageTheta N stage) top) (belowSet (PZA4 N) top) -
       altW gShift (relTree (prunedRef g4StageTheta N (stage + 1)) top) (belowSet (PZA4 N) top))

/-- Open inequality on the signed rank-seven sum, at the full replacement credit. -/
def G4RankSevenBound : Prop :=
  EvLowerEven (g4SignedDrop 3 7) (880630758098 / 10 ^ (15 : ℕ)) g4EulerScale

/-- Open inequality on the signed rank-six sum. -/
def G4RankSixBound : Prop :=
  EvLowerEven (g4SignedDrop 2 6) (7498788642322 / 10 ^ (15 : ℕ)) g4EulerScale

/-- Open inequality on the signed rank-five sum. -/
def G4RankFiveBound : Prop :=
  EvLowerEven (g4SignedDrop 1 5) (22151785559228 / 10 ^ (15 : ℕ)) g4EulerScale

/-- Open inequality on the signed rank-four sum; this is the 0→1 drop, not stage zero. -/
def G4RankFourBound : Prop :=
  EvLowerEven (g4SignedDrop 0 4) (31489324427750 / 10 ^ (15 : ℕ)) g4EulerScale

end GoldbachBelowTwo.Upper170.TrackG
