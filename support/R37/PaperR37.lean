import FreeR37
import Z37U17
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
namespace R37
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
namespace PaperR37
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x
variable {q : ℕ} [NeZero q] {A : Frame q true} {J : Incident q}
open R23.Columns23 R23.Parse23 R21.Cell24
open R33.FixedR33
variable {X Y : ℍ → ℂ} {F H : ℝ → ℂ}
set_option maxHeartbeats 500000

open Lemma08
/-- DI (3.14) on the bounded compact-modulo-group subspace only.
    Index zero is constant. The positive indices have no ordering requirement. -/
def Statement (q : ℕ) [NeZero q] : Prop :=
  ∃ (S : Catalog q) (a : ℂ) (v : ℕ → ℝ) (φ : ℕ → ℍ → ℂ),
    (∀ i, Spatial.Eigen q (v i) (φ i)) ∧
    (∀ i j, (∫ z, φ i z * conj (φ j z) ∂areaAt q) = if i = j then 1 else 0) ∧
    ∀ X : ℍ → ℂ, Measurable X → Space23.invariant q X → MemLp X 2 (areaAt q) →
      Bound23.Bdd X → Small24.CompactMod q X →
      (∫ z, ‖X z‖^2 ∂areaAt q) =
      (∑' i : ℕ, ‖∫ z, X z * conj
        (Nat.casesOn (motive := fun _ => ℂ) i a (fun j => φ j z)) ∂areaAt q‖^2) +
      1/(4*Real.pi) * (∑ j, ∫ t : ℝ, ‖∫ z, X z * conj (S.E j z (spectral t)) ∂areaAt q‖^2)

def code : Option ℕ ≃ ℕ where
  toFun := fun o => Option.elim o 0 Nat.succ
  invFun := fun i => Nat.casesOn i none some
  left_inv := by intro o;cases o <;> rfl
  right_inv := by intro i;cases i <;> rfl

theorem diagonal (h : Statement q) : FreeR37.DI q := by
  obtain ⟨S,a,v,φ,e,g,r⟩ := h
  let V : FreeR37.Family q :=
    ⟨ℕ,φ,⟨fun i => Lemma17.smooth (e i),fun i j => by rw [g]; split <;> simp_all⟩,a,S⟩
  refine ⟨V,fun X hm hi hl hb hc => ?_⟩
  change (∫ z, ‖X z‖^2 ∂areaAt q) = _
  rw [r X hm hi hl hb hc, FreeR37.total]
  apply congrArg (fun x => x + 1/(4*Real.pi)*CatalogR37.spectrum S X)
  rw [← code.tsum_eq]
  exact tsum_congr fun i => by cases i <;> rfl

def Law : Prop := ∀ (q : ℕ) [NeZero q], Statement q
theorem use_di (d : Law) : FreeR37.Law :=
  FreeR37.of_di (fun q _ => diagonal (d q))
#print axioms diagonal
#print axioms use_di
end PaperR37
end R37
end GoldbachBelowTwo.Hydra051.Independent
