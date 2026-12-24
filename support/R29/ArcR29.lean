import FloorR29
import Z29U12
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
namespace ArcR29
open GeoR29 PlaneR28 FloorR29
def lower (F G : ℂ → ℂ) := GeoR29.rad (WeakR28.one F G 1) (WeakR28.one F G Complex.I)
theorem lower_eq (F G : ℂ → ℂ) (x u : ℝ) (h : GeoR29.base x = u) (hp : 0 < u) :
    lower F G x = WeakR28.one F G (D18.xy x u) (D18.xy x u) / (u:ℂ) := by
  unfold lower GeoR29.rad GeoR29.slope
  rw [h]
  exact Lemma12.radial F G x u hp
theorem oppose (F G R S : ℂ → ℂ) (hf : ContDiffOn ℝ ∞ F D18.U)
    (hg : ContDiffOn ℝ ∞ G D18.U) (hr : ContDiffOn ℝ ∞ R D18.U)
    (hs : ContDiffOn ℝ ∞ S D18.U)
    (h1 : ∀ v : ℂ, 0 < v.im → F v = R (-v⁻¹)) (h2 : ∀ v : ℂ, 0 < v.im → G v = S (-v⁻¹))
    (x : ℝ) (hx : x ∈ GeoR29.arc) : lower F G x = -lower R S (-x) := by
  have hp := bpos x hx
  obtain ⟨u,du⟩ := FloorR29.refl F R hf hr h1 x hx
  obtain ⟨v,dv⟩ := FloorR29.refl G S hg hs h2 x hx
  rw [lower_eq F G x _ rfl hp, lower_eq R S (-x) _ (Lemma01.bot_neg x) hp,
    Lemma12.one_neg u v du dv,neg_div]
  rfl
#print axioms oppose
end ArcR29
end R29
end GoldbachBelowTwo.Hydra051.Independent
