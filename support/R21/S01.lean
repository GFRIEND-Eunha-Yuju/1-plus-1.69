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
namespace Cell01


/-- A common compact set of support suffices for a smooth parameter integral. -/
theorem contDiff_integral {K : Set ℝ} (hK : IsCompact K) (F : ℝ × ℝ → ℝ → ℂ)
    (hF : ContDiff ℝ (⊤ : ℕ∞) (fun p : (ℝ × ℝ) × ℝ ↦ F p.1 p.2))
    (hz : ∀ z v, v ∉ K → F z v = 0) :
    ContDiff ℝ (⊤ : ℕ∞) (fun z ↦ ∫ v : ℝ, F z v) := by
  have heq : (fun z ↦ ∫ v in K, F z v) = (fun z ↦ ∫ v : ℝ, F z v) := by
    funext z
    exact setIntegral_eq_integral_of_forall_compl_eq_zero (hz z)
  rw [← heq]
  exact ContDiff.parametric_integral (μ := volume) (f := F) hK Subset.rfl
    hK.measure_lt_top.ne hF

/-- The support of η gives one compact integration set for all radii and frequencies. -/
theorem contDiff_four (g : ℝ → ℂ) (hg : FoldPairs.test g) :
    ContDiff ℝ (⊤ : ℕ∞) (fun z : ℝ × ℝ ↦ R19.Orbital19.four g z.1 z.2) := by
  simp_rw [R19.Orbital19.four, Real.fourier_real_eq_integral_exp_smul, smul_eq_mul]
  refine contDiff_integral R17.N12.compact_η.isCompact (fun z v ↦
    Complex.exp (↑(-2 * Real.pi * v * z.2) * Complex.I) * R19.Orbital19.lifted g z.1 v) ?_ ?_
  · have hp : ContDiff ℝ (⊤ : ℕ∞) (fun p : (ℝ × ℝ) × ℝ ↦ -2 * Real.pi * p.2 * p.1.2) :=
      (contDiff_const.mul contDiff_snd).mul (contDiff_snd.comp contDiff_fst)
    have hl : ContDiff ℝ (⊤ : ℕ∞) (fun p : (ℝ × ℝ) × ℝ ↦ (p.1.1, p.2)) := by fun_prop
    have hf := (R20.R08.contDiff_lifted g hg).comp hl
    dsimp only [Function.comp_def] at hf
    exact ((Complex.ofRealCLM.contDiff.comp hp).mul (contDiff_const (c := Complex.I))).cexp.mul hf
  · intro z v hv
    rw [R19.Orbital19.lifted, image_eq_zero_of_notMem_tsupport hv, zero_mul, mul_zero]

/-- Smoothness on the exponential height curve with positive first height. -/
theorem contDiff_packet_exp (g : ℝ → ℂ) (hg : FoldPairs.test g) {u : ℝ} (hu : 0 < u) (k : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ ↦ R19.Heights19.packet g u (Real.exp (k + 4 * t))) := by
  have h : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ ↦
      (2 * Real.sqrt (u * Real.exp (k + 4 * t)),
        (Real.exp (k + 4 * t) - u) / (2 * Real.pi))) := by
    fun_prop (disch := intros; positivity)
  have hc : ContDiff ℝ (⊤ : ℕ∞)
      (fun t : ℝ ↦ (Real.exp (k + 4 * t) + u) / (2 * Real.pi)) := by
    fun_prop (disch := intros; positivity)
  have hf := (contDiff_four g hg).comp h
  dsimp only [Function.comp_def] at hf
  unfold R19.Heights19.packet
  exact (Complex.ofRealCLM.contDiff.comp hc).mul hf

#print axioms contDiff_integral
#print axioms contDiff_four
#print axioms contDiff_packet_exp

end Cell01
end R21
end GoldbachBelowTwo.Hydra051.Independent
