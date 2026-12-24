import Z44U01
import Z44U02
import Z44U03
import Z44U04
import Z44U05
import Z44U06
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
namespace SpaceR44
open R33.FixedR33 R42.DuoR42 R42.QuadR42 R28.Lemma42 R28.Lemma44
open R10.Resolution
open scoped InnerProductSpace
variable {q : ℕ} [NeZero q] {h n : ℕ} {f : ℝ → ℂ} {w b : Bool}
set_option maxHeartbeats 680000

/-- The level-q Hilbert cusp space is the closure of the smooth bounded cusp tests. -/
def generators (q : ℕ) : Set (L q) :=
  {v | ∃ (F : ℍ → ℂ) (m : MemLp F 2 (areaAt q)),
    m.toLp F = v ∧
    ContDiffOn ℝ ∞ (F ∘ UpperHalfPlane.ofComplex) {z : ℂ | 0 < z.im} ∧
    Invar q F ∧ (∃ B : ℝ, ∀ z, ‖F z‖ ≤ B) ∧
    (∀ σ, IsScalingMatrix q σ → ∀ y : ℝ, ∀ hy : 0 < y,
      (∫ x in (0:ℝ)..1, F (σ • hpt x y hy)) = 0)}

def cusp (q : ℕ) : Submodule ℂ (L q) :=
  (Submodule.span ℂ (generators q)).topologicalClosure

structure Family (q : ℕ) where
  ι : Type
  lam : ι → ℝ
  form : ι → ℍ → ℂ
  mem : ∀ i, MemLp (form i) 2 (areaAt q)
  eigen : ∀ i, IsMaassCuspForm q (spec (lam i)) (form i)
  basis : HilbertBasis ι ℂ (cusp q)
  repr : ∀ i, (mem i).toLp (form i) = (basis i).val

variable (F : Family q)

def Weyl (F : Family q) : Prop :=
  ∃ c : ℝ, 0 < c ∧ Tendsto
    (fun T : ℝ => (Nat.card {i : F.ι // ‖spec (F.lam i)‖ ≤ T} : ℝ) / T^2) atTop (𝓝 c)
def Kim (F : Family q) : Prop := ∀ i, |(spec (F.lam i)).im| ≤ 7/64

theorem pos (k : Kim F) (i : F.ι) : 0 < F.lam i := Lemma04.positive _ (k i)

theorem law (v : Weyl F) (k : Kim F) : R10.Resolution.Law F.lam := by
  obtain ⟨c,hc,z⟩ := v
  exact Lemma02.weyl_law F.lam hc z (fun x hx i => Lemma01.cutoff hx (pos F k i))

theorem order (v : Weyl F) (k : Kim F) :
    ∃ p : ℕ ≃ F.ι, Monotone (F.lam ∘ p) := by
  have h := law F v k
  let : Infinite F.ι := R10.Resolution.infinite h
  exact R10.G03.sort F.lam (R10.Resolution.finite h)

theorem orth : Orthonormal ℂ (fun i => (F.mem i).toLp (F.form i)) :=
  Lemma06.orth_of_basis F.form F.mem (cusp q) F.basis F.repr

theorem gram (p : ℕ ≃ F.ι) :
    ∀ i j, (∫ z, F.form (p i) z * conj (F.form (p j) z) ∂areaAt q) = if i = j then 1 else 0 :=
  Lemma06.orth_reindex F.form F.mem (orth F) p

theorem parseval (p : ℕ ≃ F.ι) : Spatial.Parseval q (F.form ∘ p) := by
  apply Lemma03.parseval F.form F.mem (orth F) p
  intro f sm inv bd m zero
  rw [Lemma06.span_of_basis F.form F.mem (cusp q) F.basis F.repr]
  exact (Submodule.span ℂ (generators q)).le_topologicalClosure
    (Submodule.subset_span (s:=generators q) ⟨f,m,rfl,sm,inv,bd,zero⟩)

#print axioms law
#print axioms order
#print axioms orth
#print axioms gram
#print axioms parseval
end SpaceR44
end R44
end GoldbachBelowTwo.Hydra051.Independent
