import Review12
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
namespace R13
open R12
open R9 R10 R11
open R7 R7.Published
open R6 R6.Sources R6.Page Article4 Article5 FullTest

namespace J08

variable {q : ℕ} {σ : SL2R}

/-- The actual parabolic quotient, with the relative matrix written left-associatively. -/
theorem coset_mk_eq_iff (hs : IsScalingMatrix q σ) (γ δ : Review208.GammaAt q) :
    Quotient.mk (Review208.parabolicRel hs) γ = Quotient.mk _ δ ↔
      ent (σ⁻¹ * γ.val * δ.val⁻¹ * σ) 1 0 = 0 := by
  rw [mul_assoc σ⁻¹ γ.val δ.val⁻¹]
  constructor
  · intro h
    exact Quotient.exact h
  · intro h
    apply Quotient.sound
    exact h

/-- Test equality on chosen representatives without identifying them as group elements. -/
theorem coset_eq_iff_out (hs : IsScalingMatrix q σ) (x y : Review208.Cosets hs) :
    x = y ↔ ent (σ⁻¹ * x.out.val * y.out.val⁻¹ * σ) 1 0 = 0 := by
  rw [← coset_mk_eq_iff hs x.out y.out, Quotient.out_eq, Quotient.out_eq]

/-- Evaluate a quotient summand using the chosen representative of the same coset. -/
theorem cosetTerm_out (hs : IsScalingMatrix q σ) (z : ℍ) (s : Review208.HalfPlane)
    (x : Review208.Cosets hs) :
    Review208.cosetTerm hs z s x = (((σ⁻¹ * x.out.val) • z : ℍ).im : ℂ) ^ s.val := by
  exact congrArg (Review208.cosetTerm hs z s) (Quotient.out_eq x).symm

/-- The lower row in any target chart τ gives the shifted summand. -/
theorem cosetTerm_smul_out (hs : IsScalingMatrix q σ) (τ : SL2R) (z : ℍ)
    (s : Review208.HalfPlane) (x : Review208.Cosets hs) :
    Review208.cosetTerm hs (τ • z) s x =
      ((z.im / Complex.normSq ((ent (σ⁻¹ * x.out.val * τ) 1 0 : ℂ) * z +
        ent (σ⁻¹ * x.out.val * τ) 1 1) : ℝ) : ℂ) ^ s.val := by
  rw [cosetTerm_out, ← mul_smul, Review208.height_action]

variable [NeZero q]

/-- The equality criterion for a member of the supplied incident family. -/
theorem incident_coset_mk_eq_iff (J : Article5.Incident q) (i : J.ι)
    (γ δ : Review208.GammaAt q) :
    Quotient.mk (Review208.parabolicRel (J.hs i)) γ = Quotient.mk _ δ ↔
      ent ((J.σ i)⁻¹ * γ.val * δ.val⁻¹ * J.σ i) 1 0 = 0 :=
  coset_mk_eq_iff (J.hs i) γ δ

/-- Evaluate the supplied convergent series at a translated point, once per coset. -/
theorem incident_hasSum_out (J : Article5.Incident q) (i : J.ι) (τ : SL2R) (z : ℍ)
    (s : Review208.HalfPlane) :
    HasSum (fun x : Review208.Cosets (J.hs i) ↦
      ((((J.σ i)⁻¹ * x.out.val * τ) • z : ℍ).im : ℂ) ^ s.val)
      (J.E i (τ • z) s.val) := by
  have he : Review208.cosetTerm (J.hs i) (τ • z) s =
      fun x : Review208.Cosets (J.hs i) ↦
        ((((J.σ i)⁻¹ * x.out.val * τ) • z : ℍ).im : ℂ) ^ s.val := by
    funext x
    rw [cosetTerm_out, ← mul_smul]
  rw [← he]
  exact (J.cont i (τ • z)).2 s

#print axioms coset_mk_eq_iff
#print axioms coset_eq_iff_out
#print axioms cosetTerm_out
#print axioms cosetTerm_smul_out
#print axioms incident_coset_mk_eq_iff
#print axioms incident_hasSum_out

end J08
end R13
end GoldbachBelowTwo.Hydra051.Independent
