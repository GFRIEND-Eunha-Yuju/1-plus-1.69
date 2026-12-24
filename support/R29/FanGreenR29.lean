import AnnularR29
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
namespace FanGreenR29
open R18.ClassicalTrace FanR29 Lemma14
attribute [local instance] Incident.fin
variable {q : ℕ} [NeZero q] {J : Incident q} {f g : ℍ → ℂ}
variable {a b : ℝ}

variable {D : AtlasR27.Atlas q J.ι}
theorem green (P : Fans J) (hD : D.ν = VolumeR27.cyl J.ι) (ho : OrbitR27.Orbits J D)
    (fi : Space23.invariant q f) (gi : Space23.invariant q g)
    (hf : SmoothEigen a (WeakR28.up f)) (hg : SmoothEigen b (WeakR28.up g)) :
    EdgeR27.Green J D f g ((a:ℂ)-(b:ℂ)) := by
  have cf := TestR28.reg hf
  have cg := TestR28.reg hg
  have hi : Space23.invariant q (fun w => f w * conj (g w)) := by
    intro γ hγ w
    dsimp only
    rw [fi γ hγ,gi γ hγ]
  refine Eventually.of_forall fun N => ?_
  unfold DecomposeR27.gram
  rw [← AnnularR29.compare P D hD ho hi (cf.mul cg.star) N,StackR29.eval P N cf cg]
  exact (BoundaryR29.sum fi gi hf hg P _ (StackR29.pos N)).trans (RibbonR28.at_level J hf hg N)
#print axioms green
open R26.ScatterR26 R26.CollarR26 EdgeR27 WeakR28 RibbonR28 LocalBoundR26
variable {A : Frame q true}
def core (b : RawR27.Exterior A) (h : Fans A.J) : HydraR28.Core A where
  b := b
  pair := by
    intro S hs j k
    filter_upwards [R26.Lemma04.mem_prod S hs.seg.1,
      CrossR26.first (S:=S) (ae_restrict_of_ae (SeamR28.state A j)),
      CrossR26.second (S:=S) (ae_restrict_of_ae (SeamR28.state A k))] with p hp ht hu
    obtain ⟨it,et⟩ := ht (ScatterR26.positive hs hp.1)
    obtain ⟨iu,eu⟩ := hu (ScatterR26.positive hs hp.2)
    have e := green h b.measure b.orbits it iu et eu
    convert e using 1
    push_cast
    ring
  cusp := by
    intro i j
    filter_upwards [SeamR28.state A j] with t ht hp
    obtain ⟨it,et⟩ := ht hp
    have hi : Space23.invariant q (A.C.form i) := by
      intro γ hγ z
      obtain ⟨g,hg,rfl⟩ := Cast22.of_real hγ
      exact (R27.Lemma13.smooth q A.C i).inv g hg z
    have e := green h b.measure b.orbits it hi et (A.C.eig i).eig
    rw [Complex.ofReal_sub]
    exact e


#print axioms core
end FanGreenR29
end R29
end GoldbachBelowTwo.Hydra051.Independent
