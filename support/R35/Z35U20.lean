import GroundR34
import SplitR33
import SourcesR32
import Z30U24
import FinalR30
import FinalR29
import FinalR28
import UnitGateR27
import GreenFrontR26
import FrontR25
import Front23
import Finish22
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
namespace R35
open R34
open R33
open R32 R31
open R30
open R29
open R28
open R27
open R26
open R25
open R24
open R23
open R22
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
namespace Lemma20
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x

/-- The two coordinate vectors control both Gaussian coefficients uniformly along a compact arc. -/
theorem coeff (q : ℕ) [NeZero q] (z : ℝ → ℍ) (hz : Continuous z) :
    ∃ L : ℝ, 0 < L ∧ ∀ x ∈ Icc (0 : ℝ) 1, ∀ w : ℍ, ∀ Y : ℝ, 1 ≤ Y →
      (∀ v : ℤ × ℤ, ThetaBase60.form w v ≤ Y * ThetaBase60.form (z x) v) →
      ThetaBase60.AA q w.im ≤ L * Y ∧ ThetaBase60.BB q w.im ≤ L * Y := by
  have hc (v : ℤ × ℤ) : Continuous (fun x ↦ ThetaBase60.form (z x) v) := by
    unfold ThetaBase60.form
    refine Continuous.div ?_ (UpperHalfPlane.continuous_im.comp hz) (fun x ↦ (z x).im_pos.ne')
    exact ((continuous_const.mul (UpperHalfPlane.continuous_coe.comp hz)).add
      continuous_const).norm.pow 2
  have hk : IsCompact (Icc (0 : ℝ) 1) := isCompact_Icc
  obtain ⟨C, hC⟩ := hk.bddAbove_image ((hc (1, 0)).max (hc (0, 1))).continuousOn
  refine ⟨max 1 ((q : ℝ)^2 * C), zero_lt_one.trans_le (le_max_left _ _), ?_⟩
  intro x hx w Y hY hform
  have hY₀ : 0 ≤ Y := zero_le_one.trans hY
  have hmax : max (ThetaBase60.form (z x) (1, 0)) (ThetaBase60.form (z x) (0, 1)) ≤ C :=
    hC ⟨x, hx, rfl⟩
  have bound (v : ℤ × ℤ) (hv : ThetaBase60.form (z x) v ≤ C) :
      (q : ℝ)^2 * ThetaBase60.form w v ≤ max 1 ((q : ℝ)^2 * C) * Y := by
    calc
      _ ≤ (q : ℝ)^2 * (Y * C) := mul_le_mul_of_nonneg_left
        ((hform v).trans (mul_le_mul_of_nonneg_left hv hY₀)) (sq_nonneg _)
      _ = (q : ℝ)^2 * C * Y := by rw [mul_comm Y, mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hY₀
  have him : w.im ≤ ThetaBase60.form w (1, 0) := by
    simp only [ThetaBase60.form, Int.cast_one, Int.cast_zero, one_mul, add_zero]
    rw [le_div_iff₀ w.im_pos, ← sq]
    exact pow_le_pow_left₀ w.im_pos.le (Complex.im_le_norm (w : ℂ)) 2
  constructor
  · exact (mul_le_mul_of_nonneg_left him (sq_nonneg ((q : ℝ)))).trans
      (bound (1, 0) (max_le_iff.mp hmax).1)
  · simpa [ThetaBase60.BB, ThetaBase60.form, div_eq_mul_inv] using
      bound (0, 1) (max_le_iff.mp hmax).2

#print axioms coeff

end Lemma20
end R35
end GoldbachBelowTwo.Hydra051.Independent
