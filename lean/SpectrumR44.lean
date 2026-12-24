import PapersR44
import Asymp10
import CommonR43
import Operator10
import SelectedR42
import PhaseR42
import PairedR41
import PublishedR40
import PublishedR39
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
namespace R44
open R43
open R42
open R41
open R40
open R39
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
namespace SpectrumR44
open R33.FixedR33 R42.DuoR42 R42.QuadR42 R28.Lemma42 R28.Lemma44
open R10.Resolution
open scoped InnerProductSpace
variable {q : ℕ} [NeZero q] {h n : ℕ} {f : ℝ → ℂ} {w b : Bool}
set_option maxHeartbeats 680000

/-- A complete orthonormal Laplace basis on a space containing the smooth cusp tests.
    The space need not be identified with a particular completion in the input. -/
structure Spectrum (q : ℕ) where
  ι : Type
  lam : ι → ℝ
  form : ι → ℍ → ℂ
  mem : ∀ i, MemLp (form i) 2 (areaAt q)
  eigen : ∀ i, IsMaassCuspForm q (spec (lam i)) (form i)
  V : Submodule ℂ (L q)
  test : SpaceR44.generators q ⊆ (V : Set (L q))
  basis : HilbertBasis ι ℂ V
  repr : ∀ i, (mem i).toLp (form i) = (basis i).val

variable (F : Spectrum q)

theorem contains (i : F.ι) :
    (F.mem i).toLp (F.form i) ∈ SpaceR44.generators q := by
  have h := F.eigen i
  exact ⟨_,F.mem i,rfl,h.smooth,h.invariant,h.bounded,
    fun σ e => (R7.good_of_cusp h).norm_zero σ e⟩

theorem equal : F.V = SpaceR44.cusp q := by
  have H := Lemma06.span_of_basis F.form F.mem F.V F.basis F.repr
  apply le_antisymm
  · rw [← H]
    apply Submodule.topologicalClosure_mono
    apply Submodule.span_mono
    rintro _ ⟨i,rfl⟩
    exact contains F i
  · have hc : IsComplete (F.V : Set (L q)) :=
      completeSpace_coe_iff_isComplete.mp F.basis.repr.toIsometryEquiv.completeSpace
    exact Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr F.test) hc.isClosed

theorem transport {V W : Submodule ℂ (L q)} (e : V = W) {ι : Type}
    (u : HilbertBasis ι ℂ V) :
    ∃ v : HilbertBasis ι ℂ W, ∀ i, (u i).val = (v i).val := by
  subst W
  exact ⟨u,fun _ => rfl⟩

def family : SpaceR44.Family q :=
  { ι := F.ι
    lam := F.lam
    form := F.form
    mem := F.mem
    eigen := F.eigen
    basis := (transport (equal F) F.basis).choose
    repr := fun i => (F.repr i).trans ((transport (equal F) F.basis).choose_spec i) }

abbrev ListOfBases := ∀ q : ℕ, [NeZero q] → Spectrum q
def atlas (A : ListOfBases) : RawR44.Atlas := fun q _ => family (A q)

open Asymptotics
/-- Projective congruence surface, dim = 2. Metric scale and leading constant may depend on q. -/
def Weyl : Prop :=
  ∀ (A : ListOfBases) (q : ℕ) [NeZero q], ∃ a c : ℝ, 0 < a ∧ 0 < c ∧
    (fun x : ℝ => (Nat.card {i : (A q).ι // a * (A q).lam i ≤ x} : ℝ)) ~[atTop] (fun x => c*x)

theorem resolve (law : Weyl) (A : ListOfBases) : PapersR44.resolution (atlas A) := by
  intro q inst
  obtain ⟨a,c,ha,hc,h⟩ := law A q
  exact ⟨a,c,ha,hc,R10.asymptotic hc h⟩

#print axioms contains
#print axioms equal
#print axioms transport
#print axioms family
#print axioms resolve
end SpectrumR44
end R44
end GoldbachBelowTwo.Hydra051.Independent
