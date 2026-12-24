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

namespace Cell05

variable (g : ℝ → ℂ)

/-- The positive radial support gap makes the packet locally zero wherever u*w ≤ 0. -/
theorem contDiff_packet (hg : FoldPairs.test g)
    (hfour : ContDiff ℝ (⊤ : ℕ∞) (fun z : ℝ × ℝ ↦ R19.Orbital19.four g z.1 z.2)) :
    ContDiff ℝ (⊤ : ℕ∞) (fun z : ℝ × ℝ ↦ R19.Heights19.packet g z.1 z.2) := by
  rw [contDiff_iff_contDiffAt]
  intro p
  by_cases hp : 0 < p.1 * p.2
  · have hu : ContDiffAt ℝ (⊤ : ℕ∞) (fun z : ℝ × ℝ ↦ z.1) p := contDiffAt_fst
    have hw : ContDiffAt ℝ (⊤ : ℕ∞) (fun z : ℝ × ℝ ↦ z.2) p := contDiffAt_snd
    have hr : ContDiffAt ℝ (⊤ : ℕ∞)
        (fun z : ℝ × ℝ ↦ 2 * Real.sqrt (z.1 * z.2)) p :=
      contDiffAt_const.mul ((hu.mul hw).sqrt hp.ne')
    have hξ := (hw.sub hu).div_const (2 * Real.pi)
    have hc := Complex.ofRealCLM.contDiff.comp_contDiffAt p
      ((hw.add hu).div_const (2 * Real.pi))
    have hf := hfour.comp_contDiffAt p (hr.prodMk hξ)
    dsimp only [Function.comp_def, Complex.ofRealCLM_apply] at hc
    dsimp only [Function.comp_def] at hf
    unfold R19.Heights19.packet
    exact hc.mul hf
  · obtain ⟨a, ha, hs⟩ := R20.R22.exists_pos_le_of_four_ne_zero g hg
    have hr : Continuous (fun z : ℝ × ℝ ↦ 2 * Real.sqrt (z.1 * z.2)) := by fun_prop
    have hlt : 2 * Real.sqrt (p.1 * p.2) < a := by
      rwa [Real.sqrt_eq_zero_of_nonpos (le_of_not_gt hp), mul_zero]
    refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
    have hnear : ∀ᶠ z : ℝ × ℝ in 𝓝 p, 2 * Real.sqrt (z.1 * z.2) < a :=
      (hr.continuousAt (x := p)).eventually (gt_mem_nhds hlt)
    filter_upwards [hnear] with z hz
    have hz0 : R19.Orbital19.four g (2 * Real.sqrt (z.1 * z.2))
        ((z.2 - z.1) / (2 * Real.pi)) = 0 := by
      by_contra hne
      exact (not_le.mpr hz) (hs _ _ hne)
    simp only [R19.Heights19.packet, hz0, mul_zero]

/-- Localize the packet in the logarithmic height variable at any integer shift. -/
theorem contDiff_eta_packet (hg : FoldPairs.test g)
    (hfour : ContDiff ℝ (⊤ : ℕ∞) (fun z : ℝ × ℝ ↦ R19.Orbital19.four g z.1 z.2))
    (k : ℤ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun z : ℝ × ℝ ↦ R17.N12.η (4 * z.2) *
      R19.Heights19.packet g z.1 (Real.exp ((k : ℝ) + 4 * z.2))) := by
  have ht : ContDiff ℝ (⊤ : ℕ∞) (fun z : ℝ × ℝ ↦ 4 * z.2) :=
    contDiff_const.mul contDiff_snd
  have hw := ((contDiff_const (c := (k : ℝ))).add ht).exp
  have hu : ContDiff ℝ (⊤ : ℕ∞) (fun z : ℝ × ℝ ↦ z.1) := contDiff_fst
  have he := R17.N12.smooth_η.comp ht
  have hp := (contDiff_packet g hg hfour).comp (hu.prodMk hw)
  dsimp only [Function.comp_def] at he hp
  exact he.mul hp

#print axioms contDiff_packet
#print axioms contDiff_eta_packet

end Cell05
end R21
end GoldbachBelowTwo.Hydra051.Independent
