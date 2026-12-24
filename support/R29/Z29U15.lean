import GeoR29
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
namespace R29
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
namespace Lemma15

variable {X W X₁ W₁ : ℂ → ℂ}

private theorem shift_deriv {F F₁ : ℂ → ℂ}
    (he : ∀ u : ℂ, 0 < u.im → F₁ u = F (u + 1)) (z : ℂ) (hz : 0 < z.im) :
    fderiv ℝ F₁ z = fderiv ℝ F (z + 1) := by
  have hloc : F₁ =ᶠ[𝓝 z] (fun u ↦ F (u + 1)) := by
    filter_upwards [D18.openU.mem_nhds (show z ∈ D18.U from hz)] with u hu
    exact he u hu
  rw [hloc.fderiv_eq, fderiv_comp_add_right]

#print axioms shift_deriv

theorem translate
    (_hX : ContDiffOn ℝ ∞ X D18.U) (_hW : ContDiffOn ℝ ∞ W D18.U)
    (_hX₁ : ContDiffOn ℝ ∞ X₁ D18.U) (_hW₁ : ContDiffOn ℝ ∞ W₁ D18.U)
    (eX : ∀ u : ℂ, 0 < u.im → X₁ u = X (u + 1))
    (eW : ∀ u : ℂ, 0 < u.im → W₁ u = W (u + 1))
    (z : ℂ) (hz : 0 < z.im) :
    WeakR28.one X₁ W₁ 1 z = WeakR28.one X W 1 (z + 1) := by
  unfold WeakR28.one PlaneR28.dir
  rw [eX z hz, eW z hz, shift_deriv eX z hz, shift_deriv eW z hz]

#print axioms translate

open GeoR29 in
theorem side_eq
    (hX : ContDiffOn ℝ ∞ X D18.U) (hW : ContDiffOn ℝ ∞ W D18.U)
    (hX₁ : ContDiffOn ℝ ∞ X₁ D18.U) (hW₁ : ContDiffOn ℝ ∞ W₁ D18.U)
    (eX : ∀ u : ℂ, 0 < u.im → X₁ u = X (u + 1))
    (eW : ∀ u : ℂ, 0 < u.im → W₁ u = W (u + 1))
    {Y t : ℝ} (hY : 1 ≤ Y) (ht : t ∈ Icc (0 : ℝ) 1) :
    side (WeakR28.one X₁ W₁ 1) Y left t = side (WeakR28.one X W 1) Y right t := by
  have hb : base left = base right := by
    norm_num [GeoR29.base, left, GeoR29.right]
  have hz : 0 < (z Y left t).im := by
    simp only [z, D18.xy, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
      Complex.ofReal_re, Complex.I_im, Complex.I_re, mul_one, mul_zero, add_zero, zero_add]
    have hp : 0 < base left := Real.sqrt_pos.2 (by norm_num [left])
    unfold y
    rcases ht.2.eq_or_lt with h | h
    · rw [h, mul_one]
      linarith
    · nlinarith only [mul_pos hp (sub_pos.mpr h), mul_nonneg (le_trans zero_le_one hY) ht.1]
  have hshift : z Y left t + 1 = z Y right t := by
    unfold z y D18.xy
    rw [hb]
    push_cast [left, GeoR29.right]
    ring
  unfold GeoR29.side
  rw [translate hX hW hX₁ hW₁ eX eW _ hz, hshift, hb]

#print axioms side_eq

end Lemma15
end R29
end GoldbachBelowTwo.Hydra051.Independent
