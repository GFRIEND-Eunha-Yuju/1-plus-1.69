import Pinned16
import Disjoint15
import Article15
import Journal14
import Printed13
import I14
import H13
import H18
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 125000
noncomputable section
open scoped Classical ComplexConjugate ContDiff UpperHalfPlane MatrixGroups
open MeasureTheory Filter Topology Set
open GoldbachBelowTwo.V7Port.Spectral Review207.Budget.Fold.Journal
open Review207.Budget.Fold.Journal.Book Audit236 Z216.Fold.Print.T17
namespace GoldbachBelowTwo.Hydra051.Independent
open FoldPairs FoldPairs.EKBlock Review208 Review189 Review161
open Z216.Fold.Print (holo)
open Z216.Fold.Modes.Edge051 Review200.PrintedRaw Geo208.BookSieve
open GoldbachBelowTwo.Zhu
open GoldbachBelowTwo.Hydra051.Cut59 Shift56 Column51 Single49 Axis53 PairRead60 Gauge62 RealCut68
open FoldPairs.ReadLine FoldPairs.RaySum EKUnique

open Projective59 SeriesBridge LongBar66 T17Bridge74

open GoldbachBelowTwo.Hydra051
namespace R17
open R16
open R15
open R14
open R13
open R12
open R9 R10 R11
open R7 R7.Published
open R6 R6.Sources R6.Page Article4 Article5 FullTest

namespace N17

/-- Both choices of the second cusp use a scaling matrix at level q. -/
theorem scaling (q : ℕ) [NeZero q] (w : Bool) :
    IsScalingMatrix q (R13.TwoCusps.chart q w) := by
  have hq := NeZero.pos q
  cases w
  · exact (Z216.Fold.Print.T17.charts hq).1
  · change IsScalingMatrix q (fricke q hq)
    -- The primitive column (0,1) has width q, as in LongBar66.hol_scaling.
    let u : Review200.PrintedRaw.Lift := ⟨0, -1, 1, 0, by norm_num⟩
    have hw : (0 : ℤ) < q := by exact_mod_cast hq
    have hd : ∀ j : ℤ, (q : ℤ) ∣ u.c ^ 2 * j ↔ (q : ℤ) ∣ j := by simp [u]
    have he : u.mat * Projective59.diag q hw = fricke q hq := by
      ext i j
      fin_cases i <;> fin_cases j <;> change ent _ _ _ = ent _ _ _ <;>
        simp only [lsEnt_mul] <;>
        simp [u, Review200.PrintedRaw.Lift.mat, Projective59.diag, fricke, ent, div_eq_mul_inv]
    rw [← he]
    exact (Projective59.scale_diag u q hw hd (Bridge38.conj_iff q u)).1

/-- The mixed cusp pair has no zero cell at levels greater than one. -/
theorem mixed_ne_zero {q : ℕ} [NeZero q] (hq : 1 < q) {g : SL2R} (hg : InGamma0 q g) :
    ent (g * R13.TwoCusps.chart q true) 1 0 ≠ 0 := by
  intro hz
  change ent (g * fricke q (NeZero.pos q)) 1 0 = 0 at hz
  have hs : Real.sqrt (q : ℝ) ≠ 0 := by positivity
  have hd : ent g 1 1 = 0 := by
    rw [lsEnt_mul] at hz
    apply (mul_eq_zero.mp (show ent g 1 1 * Real.sqrt (q : ℝ) = 0 by
      simpa [fricke, ent] using hz)).resolve_right hs
  obtain ⟨M, hM, hc⟩ := hg
  have hdet : ent g 0 0 * ent g 1 1 - ent g 0 1 * ent g 1 0 = 1 := by
    simpa only [Matrix.det_fin_two, ent] using g.property
  rw [hd, mul_zero, zero_sub, hM 0 1, hM 1 0] at hdet
  have hi : -(M 0 1 * M 1 0) = (1 : ℤ) := by exact_mod_cast hdet
  have hdvd : (q : ℤ) ∣ 1 := hi ▸ dvd_neg.mpr (dvd_mul_of_dvd_right hc (M 0 1))
  have hn : q ∣ 1 := by exact_mod_cast hdvd
  exact (not_le_of_gt hq) (Nat.le_of_dvd Nat.one_pos hn)

#print axioms scaling
#print axioms mixed_ne_zero

end N17
end R17
end GoldbachBelowTwo.Hydra051.Independent
