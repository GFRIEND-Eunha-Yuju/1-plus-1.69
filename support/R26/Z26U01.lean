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
namespace R26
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

namespace Lemma01

open scoped FourierTransform SchwartzMap

set_option maxHeartbeats 300000 in
private theorem classical_pair (g : SchwartzMap ℝ ℂ) (F : ℝ → ℂ) (hi : Integrable F) :
    (∫ x, (𝓕 g) x • F x) = ∫ x, g x • 𝓕 F x := by
  simpa only [flip_innerₗ] using! VectorFourier.integral_fourierIntegral_smul_eq_flip
    (L := innerₗ ℝ) (f := (g : ℝ → ℂ)) (g := F)
    Real.continuous_fourierChar continuous_inner g.integrable hi

set_option maxHeartbeats 300000 in
private theorem hilbert_pair (g : SchwartzMap ℝ ℂ) (u : Lp ℂ 2 (volume : Measure ℝ)) :
    (∫ x, (𝓕 g) x • u x) = ∫ x, g x • (𝓕 u) x := by
  have hd := congrArg (fun T : TemperedDistribution ℝ ℂ => T g)
    (Lp.fourier_toTemperedDistribution_eq u)
  rw [TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply,
    Lp.toTemperedDistribution_apply] at hd
  exact hd

set_option maxHeartbeats 300000 in
/-- The classical transform represents the Hilbert space transform almost everywhere. -/
theorem p_fourier_ae (F : ℝ → ℂ) (hi : Integrable F) (h2 : MemLp F 2 volume) :
    𝓕 F =ᵐ[volume] ⇑(𝓕 (h2.toLp F) : Lp ℂ 2 (volume : Measure ℝ)) := by
  let u := h2.toLp F
  have hc : Continuous (𝓕 F) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hi
  have ht (g : SchwartzMap ℝ ℂ) :
      (∫ x, g x • 𝓕 F x) = ∫ x, g x • (𝓕 u) x := by
    rw [← classical_pair g F hi, ← hilbert_pair g u]
    apply integral_congr_ae
    filter_upwards [h2.coeFn_toLp] with x hx
    exact congrArg (fun z : ℂ => (𝓕 g) x • z) hx.symm
  apply ae_eq_of_integral_contDiff_smul_eq hc.locallyIntegrable
    ((Lp.memLp (𝓕 u)).locallyIntegrable one_le_two)
  intro g hg hgk
  have hk : HasCompactSupport (Complex.ofRealCLM ∘ g) := hgk.comp_left rfl
  have hs : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ g) := by fun_prop
  simpa using ht (hk.toSchwartzMap hs)

/-- Plancherel for the integral transform with the negative sign. -/
theorem p_fourier_sq (F : ℝ → ℂ) (hi : Integrable F) (h2 : MemLp F 2 volume) :
    (∫ x, ‖𝓕 F x‖ ^ 2) = ∫ t, ‖F t‖ ^ 2 := by
  let u := h2.toLp F
  calc
    _ = ∫ x, ‖(𝓕 u) x‖ ^ 2 := by
      apply integral_congr_ae
      filter_upwards [p_fourier_ae F hi h2] with x hx
      rw [hx]
    _ = ∫ x, ‖u x‖ ^ 2 := by
      apply Complex.ofRealLI.injective
      have hu := Lp.inner_fourier_eq u u
      rw [L2.inner_def, L2.inner_def] at hu
      simpa [← LinearIsometry.integral_comp_comm, inner_self_eq_norm_sq_to_K] using hu
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [h2.coeFn_toLp] with x hx
      rw [show u x = F x from hx]

/-- The positive phase is Mathlib's Fourier transform at the reflected frequency. -/
theorem p_reflect (F : ℝ → ℂ) (x : ℝ) :
    (∫ t : ℝ, Complex.exp (((2 * Real.pi * x * t : ℝ) : ℂ) * Complex.I) * F t) =
      𝓕 F (-x) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  apply integral_congr_ae
  filter_upwards with t
  rw [smul_eq_mul, show -2 * Real.pi * t * -x = 2 * Real.pi * x * t by ring]

theorem p_integrable (F : ℝ → ℂ) (hi : Integrable F) (h2 : MemLp F 2 volume) :
    Integrable (fun x : ℝ =>
      ‖∫ t : ℝ, Complex.exp (((2 * Real.pi * x * t : ℝ) : ℂ) * Complex.I) * F t‖ ^ 2) := by
  have hm : MemLp (𝓕 F) 2 volume :=
    (Lp.memLp (𝓕 (h2.toLp F))).ae_eq (p_fourier_ae F hi h2).symm
  simp_rw [p_reflect]
  exact hm.norm.integrable_sq.comp_neg

theorem p_limit (F : ℝ → ℂ) (hi : Integrable F) (h2 : MemLp F 2 volume) :
    Tendsto (fun N : ℕ => ∫ x in Icc (-(N : ℝ)) N,
      ‖∫ t : ℝ, Complex.exp (((2 * Real.pi * x * t : ℝ) : ℂ) * Complex.I) * F t‖ ^ 2)
      atTop (𝓝 (∫ t, ‖F t‖ ^ 2)) := by
  let s : ℕ → Set ℝ := fun N => Icc (-(N : ℝ)) N
  have hmono : Monotone s := by
    intro m n h
    have hmn : (m : ℝ) ≤ n := by exact_mod_cast h
    exact Icc_subset_Icc (neg_le_neg hmn) hmn
  have hall : (⋃ n, s n) = univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨n, hn⟩ := exists_nat_gt |x|
    exact mem_iUnion.mpr ⟨n, abs_le.mp hn.le⟩
  have h := tendsto_setIntegral_of_monotone (fun _ => measurableSet_Icc) hmono
    (p_integrable F hi h2).integrableOn
  rw [hall, setIntegral_univ] at h
  simp_rw [p_reflect] at h ⊢
  rw [integral_neg_eq_self (fun x : ℝ => ‖𝓕 F x‖ ^ 2) volume, p_fourier_sq F hi h2] at h
  exact h

#print axioms p_integrable
#print axioms p_limit

end Lemma01
end R26
end GoldbachBelowTwo.Hydra051.Independent
