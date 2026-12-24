import Push21
import Finish20
import R26
import R22
import Joint20
import Opposite20
import Positive20
import OrbitSum19
import Common19
import Read19
import Finish18
import Matrices18
import Local18
import Anchor17
import Printed17
import Final17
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
namespace R22
open R21
open R20
open R19
open R18
open R17
open R16
open R15
open R14
open R13
open R12
open R9 R10 R11
open R7 R7.Published
open R6 R6.Sources R6.Page Article4 Article5 FullTest

open GoldbachBelowTwo.External.Zhu.A10.CuspPair
open GoldbachBelowTwo.Spectral.R1
open Reverse64.Phase R8 R10.Journal R10.Kuz R11.Sampling R11.H10 R14.Fixed14
open Pairing ClassicalSeries Moves Papers

namespace Piece24

/-- Two normalized representatives in the same parabolic coset at infinity coincide. -/
theorem equal_reps {q : ℕ} [NeZero q] {σ : SL2R} (r s : R17.Cells.Representatives q σ)
    (h : ent (r.val * s.val⁻¹) 1 0 = 0) : r = s := by
  have hI : IsScalingMatrix q 1 := Period21.valid (q := q) false
  have hm : InGamma0 q (1 * (r.val * s.val⁻¹) * (1 : SL2R)⁻¹) := by
    simpa only [one_mul, inv_one, mul_one] using
      inGamma0_mul r.property.1 (inGamma0_inv s.property.1)
  obtain ⟨n, hn⟩ := J10.eq_N_or_neg_N hI h hm
  have hN : J10.N n = intSL 1 n 0 1 (by simp) := by
    apply Matrix.SpecialLinearGroup.ext
    intro i j
    fin_cases i <;> fin_cases j
    · exact (Int.cast_one (R := ℝ)).symm
    · rfl
    · exact (Int.cast_zero (R := ℝ)).symm
    · exact (Int.cast_one (R := ℝ)).symm
  rw [hN] at hn
  obtain ⟨_, hc, hd, ha⟩ := R17.N08.leftShift_spec s.property.1 σ n
  have hr : r.val = R17.N08.leftShift n s.val := by
    have e : r.val = r.val * s.val⁻¹ * s.val := by rw [mul_assoc, inv_mul_cancel, mul_one]
    rcases hn with hp | hm'
    · rw [hp] at e
      exact e
    · rw [hm', neg_mul] at e
      have pos := r.property.2.1
      rw [e, neg_mul] at pos
      change 0 < -ent (R17.N08.leftShift n s.val * σ) 1 0 at pos
      rw [hc] at pos
      exact (not_lt_of_ge (neg_nonpos.mpr s.property.2.1.le) pos).elim
  rw [← hr] at hc hd ha
  have bound := r.property.2.2.2
  rw [hc] at bound
  have eqA := (R17.N09.unique_left _ _ _ n s.property.2.1 s.property.2.2.1
    s.property.2.2.2 r.property.2.2.1 bound (by rw [ha, mul_comm, add_comm])).1
  exact Subtype.ext (mul_right_cancel (R17.N08.unique r.property.2.1.ne' eqA.symm hc hd))

#print axioms equal_reps

end Piece24
end R22
end GoldbachBelowTwo.Hydra051.Independent
