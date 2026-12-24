import PublishedR38
import PublishedR37
import PublishedR36
import LimitR36
import GroundR35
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
namespace R39
open R38
open R37
open R36
open R35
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
namespace Lemma08
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x

open scoped NNReal

/-- A hyperbolic a.e. property holds on almost every horizontal line at positive height. -/
private theorem ae_horizontal {p : ℍ → Prop} (h : ∀ᵐ z ∂volume, p z) :
    ∀ᵐ y ∂volume.restrict (Ioi (0 : ℝ)), ∀ᵐ x ∂volume, p (Strip22.point x y) := by
  have hm : Measurable (fun z : ℂ ↦ (↑((1 / ‖z.im‖₊) ^ 2 : ℝ≥0) : ENNReal)) :=
    ((measurable_const.div Complex.continuous_im.measurable.nnNorm).pow_const 2).coe_nnreal_ennreal
  rw [ae_iff, UpperHalfPlane.volume_eq_lintegral, lintegral_eq_zero_iff hm] at h
  have hc : ∀ᵐ z : ℂ ∂volume, 0 < z.im → p (UpperHalfPlane.ofComplex z) := by
    filter_upwards [ae_imp_of_ae_restrict h] with z hz
    intro hy
    by_contra hn
    have hmem : z ∈ UpperHalfPlane.coe '' {w : ℍ | ¬p w} := by
      rw [UpperHalfPlane.ofComplex_apply_of_im_pos hy] at hn
      exact ⟨⟨z, hy⟩, hn, rfl⟩
    simpa [hy.ne'] using hz hmem
  have hp : ∀ᵐ a : ℝ × ℝ ∂volume, 0 < a.2 → p (Strip22.point a.1 a.2) := by
    rw [← Complex.volume_preserving_equiv_real_prod.map_eq,
      Complex.measurableEquivRealProd.measurableEmbedding.ae_map_iff]
    simpa only [Complex.measurableEquivRealProd_apply, Strip22.point, Complex.re_add_im] using hc
  rw [Measure.volume_eq_prod] at hp
  have hs : ∀ᵐ a ∂(volume : Measure ℝ).prod (volume : Measure ℝ),
      0 < a.1 → p (Strip22.point a.2 a.1) :=
    (Measure.measurePreserving_swap (μ := volume) (ν := volume)).quasiMeasurePreserving.ae hp
  apply (ae_restrict_iff' measurableSet_Ioi).2
  filter_upwards [Measure.ae_ae_of_ae_prod hs] with y hy
  exact fun hpos ↦ hy.mono fun x hx ↦ hx hpos

/-- The horizontal Fourier integral respects a.e. equality in chart coordinates. -/
theorem slice_eq {q : ℕ} [NeZero q] {f g : ℍ → ℂ} (b : Bool) (n : ℕ)
    (_hf : Measurable f) (_hg : Measurable g)
    (e : (fun z : ℍ ↦ f (Period21.chart q b • z)) =ᵐ[volume]
      (fun z ↦ g (Period21.chart q b • z))) :
    ∀ᵐ y ∂volume.restrict (Ioi (0 : ℝ)), Reading23.hor q b n f y = Reading23.hor q b n g y := by
  filter_upwards [ae_horizontal e] with y hy
  unfold Reading23.hor
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae hy] with x hx
  exact congrArg (fun w : ℂ ↦ w * eAdd (-(Kuz.signed b n : ℝ) * x)) hx

#print axioms ae_horizontal
#print axioms slice_eq

end Lemma08
end R39
end GoldbachBelowTwo.Hydra051.Independent
