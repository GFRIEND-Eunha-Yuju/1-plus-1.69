import ExtendR31
import DenseR31
import InsertR31
import DeriveR31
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
namespace R31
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

namespace FrontR31
open R18.ClassicalTrace
def Law : Prop :=
  ∀ (q : ℕ) [NeZero q], ∃ A : Frame q true, Nonempty (HeightR31.Cut A) ∧ TotalR26.Unique A

theorem positive (d : Law) : ResidualR25.Positive := by
  intro q _
  obtain ⟨A,⟨c⟩,hu⟩ := d q
  exact ⟨A,ExtendR31.orthogonal c,fun _ hx _ => DenseR31.dense c hu hx⟩
theorem minus (d : Law) : Frames21.Row true := OneRayR25.minus (positive d)
#print axioms positive
#print axioms minus
end FrontR31
namespace GreenFrontR31
open R18.ClassicalTrace
def LocalLaw : Prop :=
  ∀ (q : ℕ) [NeZero q], ∃ A : Frame q true, Nonempty (GreenR31.Geometry A) ∧ TotalR26.Unique A
theorem height (d : LocalLaw) : FrontR31.Law := by
  intro q _
  obtain ⟨A,⟨c⟩,hu⟩ := d q
  exact ⟨A,⟨CrossR31.build c⟩,hu⟩
theorem minus (d : LocalLaw) : Frames21.Row true := FrontR31.minus (height d)
#print axioms height
#print axioms minus
end GreenFrontR31
namespace Front27R31
open R18.ClassicalTrace
def Law : Prop :=
  ∀ (q : ℕ) [NeZero q], ∃ A : Frame q true, ∃ b : RawR31.Exterior A,
    RawR31.MainGreen b ∧ RawR31.CuspGreen b ∧ TotalR26.Unique A
theorem fixed (d : Law) : GreenFrontR31.LocalLaw := by
  intro q _
  obtain ⟨A,b,h,hc,hu⟩ := d q
  exact ⟨A,⟨InsertR31.build b h hc⟩,hu⟩
theorem minus (d : Law) : Frames21.Row true := GreenFrontR31.minus (fixed d)
#print axioms fixed
#print axioms minus
end Front27R31
namespace HydraR31
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x
variable {q : ℕ} [NeZero q] {A : Frame q true} {ι : Type} [Fintype ι] {S T : Set ℝ}
open EdgeR27 LimitPairR27 RealizationR27 LocalBoundR26
structure Core (A : Frame q true) where
  b : RawR31.Exterior A
  pair : ∀ S, Band S → ∀ j k, ∀ᵐ p ∂sqμ S, EdgeR27.Green A.J b.a
    (RealizationR27.E A.J j p.1) (RealizationR27.E A.J k p.2) ((p.1:ℂ)^2 - (p.2:ℂ)^2)
  cusp : ∀ i j, ∀ᵐ t : ℝ, 0 < t → EdgeR27.Green A.J b.a
    (RealizationR27.E A.J j t) (A.C.form i) (Complex.ofReal ((1/4:ℝ)+t^2 - A.C.ev i))

def Law : Prop :=
  ∀ (q : ℕ) [NeZero q], ∃ A : Frame q true, Nonempty (Core A) ∧ TotalR26.Unique A

theorem trace (b : RawR31.Exterior A) (j : A.J.ι) :
    ∀ᵐ t : ℝ, 0 < t → JetsR28.Trace A.J (RealizationR27.E A.J j t)
      (fun l n => FluxR26.boundary b.P j l n t) (fun l n => FluxR26.normal b.P j l n t) :=
  EisR31.trace b (SpatialR28.eigen A) j

def build (e : Core A) : DeriveR31.Inputs A :=
  ⟨e.b, SpatialR28.eigen A, e.pair, e.cusp⟩

theorem fixed (d : Law) : Front27R31.Law := by
  intro q _
  obtain ⟨A,⟨e⟩,hu⟩ := d q
  exact ⟨A,e.b,DeriveR31.pair (build e),DeriveR31.cusp (build e),hu⟩

theorem minus (d : Law) : Frames21.Row true := Front27R31.minus (fixed d)
#print axioms trace
#print axioms fixed
#print axioms minus
open UnitSignR27
end HydraR31
namespace FanGreenR31
open R18.ClassicalTrace FanR29 R29.Lemma14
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
def core (b : RawR31.Exterior A) (h : Fans A.J) : HydraR31.Core A where
  b := b
  pair := by
    intro S hs j k
    filter_upwards [R26.Lemma04.mem_prod S hs.seg.1,
      CrossR31.first (S:=S) (ae_restrict_of_ae (SeamR28.state A j)),
      CrossR31.second (S:=S) (ae_restrict_of_ae (SeamR28.state A k))] with p hp ht hu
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
end FanGreenR31
namespace BridgeR31
open R18.ClassicalTrace FanR29 R13.J01 R22.Cast22
attribute [local instance] Incident.fin
variable {q : ℕ} [NeZero q] {J : Incident q} {σ B C : SL2R}
open UnitSignR27
def Law : Prop := ∀ (q : ℕ) [NeZero q], ∃ A : Frame q true,
    Nonempty (RawR31.Exterior A) ∧ TotalR26.Unique A

def construct {A : Frame q true} (b : RawR31.Exterior A) : HydraR31.Core A :=
  FanGreenR31.core b (Classical.choice (GroupingR29.fans A.J))

theorem to_core (d : Law) : HydraR31.Law := by
  intro q _
  obtain ⟨A,⟨b⟩,u⟩ := d q
  exact ⟨A,⟨construct b⟩,u⟩

theorem equiv : Law ↔ HydraR31.Law := by
  refine ⟨to_core,fun d q _ => ?_⟩
  obtain ⟨A,⟨e⟩,u⟩ := d q
  exact ⟨A,⟨e.b⟩,u⟩

theorem minus (d : Law) : Frames21.Row true := Front27R31.minus (HydraR31.fixed (to_core d))
#print axioms construct
#print axioms to_core
#print axioms equiv
#print axioms minus
end BridgeR31
namespace OuterR31
open R18.ClassicalTrace R29.FanR29 R27.AtlasR27
attribute [local instance] Incident.fin Packet24.finite_area CollarR26.finite_x
variable {q : ℕ} [NeZero q] {J : Incident q} (P : Fans J) {H : ℍ → ℂ}

open R26.ScatterR26 R26.LocalBoundR26 R27.VolumeR27 R27.OrbitR27
variable {A : Frame q true}

def Expansion (J : Incident q) (P : Scattering J.ι) : Prop :=
  ∀ j, ∀ᵐ t : ℝ, 0 < t → ∃ B : ℝ, ∀ᵐ r ∂VolumeR27.cyl J.ι,
    (∫ x, J.E j (OrbitR27.point J r x) (spectral t) ∂CollarR26.dx) = avg0 P j t r ∧
    ∀ᵐ x ∂CollarR26.dx, ‖J.E j (OrbitR27.point J r x) (spectral t) - avg0 P j t r‖ ≤ B

structure Spectrum (A : Frame q true) where
  matrix : Scattering A.J.ι
  modes : Expansion A.J matrix

theorem realize (s : Spectrum A) : Nonempty (RawR31.Exterior A) := by
  obtain ⟨a,hν,ho⟩ := AtlasR30.geometry A.J
  refine ⟨⟨a,s.matrix,hν,ho,?_⟩⟩
  unfold IncomingR27.Expansion
  rw [hν]
  exact s.modes

theorem realization_iff : Nonempty (Spectrum A) ↔ Nonempty (RawR31.Exterior A) := by
  refine ⟨fun ⟨s⟩ => realize s,?_⟩
  rintro ⟨e⟩
  refine ⟨⟨e.P,?_⟩⟩
  have hm := e.modes
  unfold IncomingR27.Expansion at hm
  rw [e.measure] at hm
  exact hm

def Law : Prop := ∀ (q : ℕ) [NeZero q], ∃ A : Frame q true,
    Nonempty (Spectrum A) ∧ TotalR26.Unique A
theorem convert_law (d : Law) : BridgeR31.Law := by
  intro q _
  obtain ⟨A,⟨e⟩,hu⟩ := d q
  exact ⟨A,realize e,hu⟩
theorem equiv : Law ↔ BridgeR31.Law := by
  refine ⟨convert_law,fun d q _ => ?_⟩
  obtain ⟨A,e,hu⟩ := d q
  exact ⟨A,OuterR31.realization_iff.mpr e,hu⟩
#print axioms realize
#print axioms realization_iff
#print axioms convert_law
#print axioms equiv
end OuterR31

end R31
end GoldbachBelowTwo.Hydra051.Independent
