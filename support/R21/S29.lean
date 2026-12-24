import J08
import J10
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

namespace Cell29

variable {q : ℕ} {σ : SL2R}

/-- Related representatives differ by an integral translation in the scaled chart. -/
theorem parabolic_translate (hσ : IsScalingMatrix q σ) (γ δ : Review208.GammaAt q)
    (h : (Review208.parabolicRel hσ).r γ δ) :
    ∃ n : ℤ, ∀ z : ℍ, (σ⁻¹ * γ.val) • z = (n : ℝ) +ᵥ ((σ⁻¹ * δ.val) • z) := by
  let g := σ⁻¹ * γ.val * δ.val⁻¹ * σ
  have hu : ent g 1 0 = 0 := (J08.coset_mk_eq_iff hσ γ δ).mp (Quotient.sound h)
  have hm : InGamma0 q (σ * g * σ⁻¹) := by
    rw [show σ * g * σ⁻¹ = γ.val * δ.val⁻¹ by unfold g; group]
    exact inGamma0_mul γ.property (inGamma0_inv δ.property)
  obtain ⟨n, hn⟩ := J10.eq_N_or_neg_N hσ hu hm
  obtain ⟨hshift, hdil⟩ := J10.signed_shift hn
  refine ⟨n, fun z => ?_⟩
  rw [show σ⁻¹ * γ.val = g * (σ⁻¹ * δ.val) by unfold g; group, mul_smul]
  apply UpperHalfPlane.ext_re_im
  · rw [J01.re_smul hu, hdil, one_mul, hshift, UpperHalfPlane.vadd_re, add_comm]
  · rw [J01.im_smul hu, hdil, one_mul, UpperHalfPlane.vadd_im]

theorem periodic_parabolic (hσ : IsScalingMatrix q σ) (F : ℍ → ℂ)
    (hF : ∀ (n : ℤ) (w : ℍ), F ((n : ℝ) +ᵥ w) = F w)
    (z : ℍ) (γ δ : Review208.GammaAt q) (h : (Review208.parabolicRel hσ).r γ δ) :
    F ((σ⁻¹ * γ.val) • z) = F ((σ⁻¹ * δ.val) • z) := by
  obtain ⟨n, hn⟩ := parabolic_translate hσ γ δ h
  rw [hn z, hF]

def G (f : ℝ → ℂ) (m : ℤ) (w : ℍ) : ℂ :=
  f w.im * eAdd ((m : ℝ) * w.re)

theorem G_periodic (f : ℝ → ℂ) (m n : ℤ) (w : ℍ) :
    G f m ((n : ℝ) +ᵥ w) = G f m w := by
  unfold G eAdd
  rw [UpperHalfPlane.vadd_im, UpperHalfPlane.vadd_re, mul_add, ← Int.cast_mul,
    Complex.ofReal_add, Complex.ofReal_intCast, mul_add, Complex.exp_add,
    mul_comm _ ((↑(m * n) : ℂ)), Complex.exp_int_mul_two_pi_mul_I, one_mul]

theorem G_parabolic (hσ : IsScalingMatrix q σ) (f : ℝ → ℂ) (m : ℤ)
    (z : ℍ) (γ δ : Review208.GammaAt q) (h : (Review208.parabolicRel hσ).r γ δ) :
    G f m ((σ⁻¹ * γ.val) • z) = G f m ((σ⁻¹ * δ.val) • z) :=
  periodic_parabolic hσ (G f m) (G_periodic f m) z γ δ h

/-- Any representative gives the same Fourier seed as the chosen representative. -/
theorem G_eq_out (hσ : IsScalingMatrix q σ) (f : ℝ → ℂ) (m : ℤ) (z : ℍ)
    (γ : Review208.GammaAt q) (x : Review208.Cosets hσ)
    (hx : Quotient.mk (Review208.parabolicRel hσ) γ = x) :
    f ((σ⁻¹ * γ.val) • z).im * eAdd ((m : ℝ) * ((σ⁻¹ * γ.val) • z).re) =
    f ((σ⁻¹ * x.out.val) • z).im * eAdd ((m : ℝ) * ((σ⁻¹ * x.out.val) • z).re) :=
  G_parabolic hσ f m z γ x.out (Quotient.exact (hx.trans (Quotient.out_eq x).symm))

#print axioms parabolic_translate
#print axioms periodic_parabolic
#print axioms G_periodic
#print axioms G_parabolic
#print axioms G_eq_out

end Cell29
end R21
end GoldbachBelowTwo.Hydra051.Independent
