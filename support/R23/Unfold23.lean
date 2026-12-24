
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
namespace R23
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
namespace Unfold23
open Review208 Core22 Piece06 Measure22
variable {q : ℕ} [NeZero q] {σ : SL2R}

theorem from_strip (hσ : IsScalingMatrix q σ) {f : ℍ → ℂ}
    (hf : Measurable f) (hp : ∀ j : ℤ, ∀ x : ℍ, f ((ModularGroup.T ^ j) • x) = f x)
    (hs : ∀ z, Summable (fun i : Cosets hσ => ‖f (Cosets21.point i z)‖))
    (hi : IntegrableOn f strip) :
    Integrable (fun z => ∑' i : Cosets hσ, f (Cosets21.point i z)) (areaAt q) ∧
    (∫ z, ∑' i : Cosets hσ, f (Cosets21.point i z) ∂areaAt q) = ∫ z in strip, f z := by
  have h : Countable (Cosets hσ) := Series21.countable_cosets hσ
  let P (i : Cosets hσ × ℤ) := ⇑(piece hσ i)
  have m (i) : Measurable (P i) := (piece hσ i).measurable
  have t (z : ℍ) := Piece09.prod_trace (τ := T_zpow_equiv) (E := strip)
    (f := f) existsUnique_T_zpow_re_mem_Ico hp (fun i : Cosets hσ => Cosets21.point i z) (hs z)
  have hc (z : ℍ) : (∑' i, (strip.indicator f) (P i z)) =
      ∑' i : Cosets hσ, f (Cosets21.point i z) := (t z).2.2.1
  have a := Piece08.integrable_integral_tsum_map m (Tess22.tiling hσ) (hf.indicator measurable_strip)
    ((integrable_indicator_iff measurable_strip).mpr hi)
  simp_rw [hc] at a
  rw [integral_indicator measurable_strip] at a
  exact a

def twisted (q : ℕ) [NeZero q] (b : Bool) (n : ℕ) (f : ℍ → ℂ) (F : ℝ → ℂ) (z : ℍ) :=
  f (Period21.chart q b • z) *
    conj (Cell29.G (Period21.shape F n b) (Kuz.signed b n) z)

variable {b : Bool} {n : ℕ} {f : ℍ → ℂ} {F : ℝ → ℂ}

theorem periodic (hi : ∀ γ, InGamma0 q γ → ∀ z, f (γ • z) = f z)
    (k : ℤ) (z : ℍ) :
    twisted q b n f F ((ModularGroup.T ^ k) • z) = twisted q b n f F z := by
  have e := hi _ (Piece10.normalizes q (Period21.valid b) k) (Period21.chart q b • z)
  rw [mul_smul, inv_smul_smul, mul_smul] at e
  change f (Period21.chart q b • ((ModularGroup.T ^ k) • z)) = f (Period21.chart q b • z) at e
  unfold twisted
  rw [e, UpperHalfPlane.modular_T_zpow_smul, Cell29.G_periodic]

theorem term (hi : ∀ γ, InGamma0 q γ → ∀ z, f (γ • z) = f z)
    (i : Cosets (Period21.valid (q := q) b)) (z : ℍ) :
    twisted q b n f F (Cosets21.point i z) = f z * conj (Period21.term q n b F i z) := by
  have e : Period21.chart q b • Cosets21.point i z = i.out.val • z := by
    unfold Cosets21.point
    rw [mul_smul,smul_inv_smul]
  unfold twisted
  rw [e,hi _ i.out.property]
  rfl

theorem sum (hi : ∀ γ, InGamma0 q γ → ∀ z, f (γ • z) = f z) (z : ℍ) :
    (∑' i : Cosets (Period21.valid (q := q) b), twisted q b n f F (Cosets21.point i z)) =
      f z * conj (Period21.series q n b F z) := by
  simp_rw [term hi]
  rw [tsum_mul_left, ← Complex.conj_tsum]
  rfl

theorem summable (hi : ∀ γ, InGamma0 q γ → ∀ z, f (γ • z) = f z)
    (hn : 0 < n) (hf : FoldPairs.test F) (z : ℍ) :
    Summable (fun i : Cosets (Period21.valid (q := q) b) =>
      ‖twisted q b n f F (Cosets21.point i z)‖) := by
  simp_rw [term hi,norm_mul,RCLike.norm_conj]
  exact (Norm22.abs_sum hn hf b z).mul_left _

theorem cont (q : ℕ) [NeZero q] (hf : FoldPairs.test F) (h : Continuous f) :
    Continuous (twisted q b n f F) := by
  have hm : Continuous (fun z : ℍ => Period21.chart q b • z) := by fun_prop
  have hu : Continuous (Cell29.G (Period21.shape F n b) (Kuz.signed b n)) := by
    have t := hf.1.continuous
    cases b <;> unfold Cell29.G Period21.shape eAdd <;> simp only [Bool.false_eq_true,↓reduceIte]
    all_goals fun_prop
  exact (h.comp hm).mul (Complex.continuous_conj.comp hu)
#print axioms from_strip
#print axioms periodic
#print axioms sum
#print axioms summable
#print axioms cont
end Unfold23
end R23
end GoldbachBelowTwo.Hydra051.Independent
