import DecomposeR27
import VolumeR27
import Z27U13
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
namespace R27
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
namespace OrbitR27
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x
variable {q : ℕ} [NeZero q] {A : Frame q true} {ι : Type} [Fintype ι] {S T : Set ℝ}
open AtlasR27 VolumeR27 CutoffR27
variable (J : Incident q) (a : Atlas q J.ι)
def point (r : Base J.ι) (x : ℝ) :=
  J.σ ((Fintype.equivFin J.ι).symm r.1) • hpt x (VolumeR27.height r.2) (VolumeR27.pos r.2)
def Orbits : Prop :=
  ∀ᵐ r ∂a.ν, ∀ᵐ x ∂CollarR26.dx, ∃ γ : SL2R, InGamma0 q γ ∧ a.z (r,x) = γ • point J r x

theorem row_eq (h : Orbits J a) {F : ℍ → ℂ} (hi : Space23.invariant q F) :
    ∀ᵐ r ∂a.ν, TruncateR27.strip a F r =ᵐ[CollarR26.dx] (fun x => F (point J r x)) := by
  filter_upwards [h] with r hr
  filter_upwards [hr] with x hx
  obtain ⟨γ,hγ,e⟩ := hx
  unfold TruncateR27.strip
  rw [e,hi γ hγ _]

theorem cusp_row (h : Orbits J a) (C : Spatial.CuspBasis q) (i : ℕ) :
    DecomposeR27.Row a (C.form i) ∧ ∀ᵐ r ∂a.ν, avg a (C.form i) r = 0 := by
  have hi : Space23.invariant q (C.form i) := by
    intro γ hγ z
    obtain ⟨g,hg,rfl⟩ := Cast22.of_real hγ
    exact (Lemma13.smooth q C i).inv g hg z
  have he := row_eq J a h hi
  let l := fun r : Base J.ι => (Fintype.equivFin J.ι).symm r.1
  constructor
  · filter_upwards [he] with r hr
    exact (Lemma13.row q C i (J.σ (l r)) (J.hs _) _ (VolumeR27.pos r.2)).ae_eq hr.symm
  · filter_upwards [he] with r hr
    exact (integral_congr_ae hr).trans (Lemma13.mean q C i (J.σ (l r)) (J.hs _) _ (VolumeR27.pos r.2))

theorem uncut {G : ℍ → ℂ} (hg : Continuous G) (hm : ∀ᵐ r ∂a.ν, avg a G r = 0) (N : ℕ) :
    cut a N G =ᵐ[areaAt q] G := by
  have h : ∀ᵐ w ∂(areaAt q).restrict (AtlasR27.D a N)ᶜ, cut a N G w = G w := by
    rw [ChartR27.chart_map]
    have h1 : ∀ᵐ p ∂(μ a N).prod CollarR26.dx, avg a G p.1 = 0 :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_of_ae hm)
    have h2 : ∀ᵐ p ∂(μ a N).prod CollarR26.dx, a.r (a.z p) = p.1 :=
      a.inverse.filter_mono (ae_mono (Measure.prod_mono Measure.restrict_le_self le_rfl))
    apply (ae_map_iff a.mz.aemeasurable (measurableSet_eq_fun
      (CutoffR27.meas a N hg.measurable) hg.measurable)).2
    filter_upwards [h1,h2] with p hp hp'
    simp [CutoffR27.cut,hp',hp]
  have ho := (ae_restrict_iff' (core_ms a N).compl).mp h
  filter_upwards [ho] with w hw
  by_cases he : w ∈ AtlasR27.D a N
  · exact inner_eq a N G he
  · exact hw he

#print axioms row_eq
#print axioms cusp_row
#print axioms uncut
end OrbitR27
end R27
end GoldbachBelowTwo.Hydra051.Independent
