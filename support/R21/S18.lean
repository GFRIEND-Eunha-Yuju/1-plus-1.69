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
namespace R21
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

namespace Cell18

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {P : E → ℝ → ℝ → ℂ} {Y b : E → ℝ}

/-- Freeze the parameter and retain joint smoothness in the two real coordinates. -/
theorem contDiff_fixed
    (hP : ContDiff ℝ (⊤ : ℕ∞) (fun x : E × ℝ × ℝ ↦ P x.1 x.2.1 x.2.2)) (e : E) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ × ℝ ↦ P e x.1 x.2) :=
  hP.comp (f := fun x : ℝ × ℝ ↦ (e, x)) (contDiff_const.prodMk contDiff_id)

/-- Smoothness in the first real coordinate. -/
theorem contDiff_z
    (hP : ContDiff ℝ (⊤ : ℕ∞) (fun x : E × ℝ × ℝ ↦ P x.1 x.2.1 x.2.2)) (e : E) (v : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun z : ℝ ↦ P e z v) :=
  (contDiff_fixed hP e).comp (f := fun z : ℝ ↦ (z, v)) (contDiff_id.prodMk contDiff_const)

/-- Smoothness in the second real coordinate. -/
theorem contDiff_v
    (hP : ContDiff ℝ (⊤ : ℕ∞) (fun x : E × ℝ × ℝ ↦ P x.1 x.2.1 x.2.2)) (e : E) (z : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun v : ℝ ↦ P e z v) :=
  (contDiff_fixed hP e).comp (f := fun v : ℝ ↦ (z, v)) (contDiff_const.prodMk contDiff_id)

/-- Differentiate only in z, retaining joint smoothness in (e, z, v). -/
theorem contDiff_deriv_z
    (hP : ContDiff ℝ (⊤ : ℕ∞) (fun x : E × ℝ × ℝ ↦ P x.1 x.2.1 x.2.2)) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x : E × ℝ × ℝ ↦ deriv (fun t ↦ P x.1 t x.2.2) x.2.1) := by
  have haux : ContDiff ℝ (⊤ : ℕ∞)
      (fun p : (E × ℝ × ℝ) × ℝ ↦ P p.1.1 p.2 p.1.2.2) := by
    apply hP.comp (f := fun p : (E × ℝ × ℝ) × ℝ ↦ (p.1.1, p.2, p.1.2.2))
    fun_prop
  exact ContDiff.fderiv_apply
    (f := fun (x : E × ℝ × ℝ) (t : ℝ) ↦ P x.1 t x.2.2)
    (g := fun x ↦ x.2.1) (k := fun _ ↦ 1) haux (contDiff_fst.comp contDiff_snd)
    contDiff_const le_rfl

/-- The first-order operator for the mixed term. -/
def step (Y b : E → ℝ) (P : E → ℝ → ℝ → ℂ) (e : E) (z v : ℝ) : ℂ :=
  (Y e : ℂ) * deriv (fun t ↦ P e t v) z -
    ((4 * b e * Real.exp (4 * z) * v : ℝ) : ℂ) * Complex.I * P e z v

/-- The operator preserves joint smoothness. -/
theorem contDiff_step
    (hP : ContDiff ℝ (⊤ : ℕ∞) (fun x : E × ℝ × ℝ ↦ P x.1 x.2.1 x.2.2))
    (hY : ContDiff ℝ (⊤ : ℕ∞) Y) (hb : ContDiff ℝ (⊤ : ℕ∞) b) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x : E × ℝ × ℝ ↦ step Y b P x.1 x.2.1 x.2.2) := by
  have hY' : ContDiff ℝ (⊤ : ℕ∞) (fun x : E × ℝ × ℝ ↦ (Y x.1 : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (hY.comp contDiff_fst)
  have hc : ContDiff ℝ (⊤ : ℕ∞)
      (fun x : E × ℝ × ℝ ↦ 4 * b x.1 * Real.exp (4 * x.2.1) * x.2.2) := by
    fun_prop
  have hc' : ContDiff ℝ (⊤ : ℕ∞)
      (fun x : E × ℝ × ℝ ↦ ((4 * b x.1 * Real.exp (4 * x.2.1) * x.2.2 : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp hc
  exact (hY'.mul (contDiff_deriv_z hP)).sub ((hc'.mul (contDiff_const (c := Complex.I))).mul hP)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- The support bound is preserved, including the two endpoints. -/
theorem step_eq_zero (Y b : E → ℝ) (hP : ∀ e z v, 1 ≤ |v| → P e z v = 0)
    (e : E) (z v : ℝ) (hv : 1 ≤ |v|) : step Y b P e z v = 0 := by
  have hz : (fun t ↦ P e t v) = (fun _ : ℝ ↦ (0 : ℂ)) := funext fun t ↦ hP e t v hv
  unfold step
  rw [hz, deriv_const, hP e z v hv, mul_zero, mul_zero, sub_zero]

#print axioms contDiff_fixed
#print axioms contDiff_z
#print axioms contDiff_v
#print axioms contDiff_deriv_z
#print axioms contDiff_step
#print axioms step_eq_zero

end Cell18
end R21
end GoldbachBelowTwo.Hydra051.Independent
