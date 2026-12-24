import J21
import J22
import Flow13
import J20
import Review12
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
namespace R13
open R12
open R9 R10 R11
open R7 R7.Published
open R6 R6.Sources R6.Page Article4 Article5 FullTest

namespace Absolute
open R10.Kuz R11.Moves

theorem per_test : PerTest := by
  intro X D f hx hg b
  exact combine hx (J22.local_bound (T := 16 * max X 1) hx hg b) (J21.tail hg hx b)

theorem all_balance : Axis.AllBalance := every per_test

theorem balance : Axis.Balance :=
  fun q _ b _ f w => all_balance q b f w.2.1

theorem first_row {q : ℕ} [NeZero q] {f : ℝ → ℂ}
    (u : Topa24) (s : Sieve) (C : Spatial.CuspBasis q)
    {H : HolData} (a : B2.AreaHol q H) (J : Incident q) (b : Bool) (hf : FoldPairs.test f) :
    (∀ h n, 0 < h → 0 < n → geo q b h n f = side C H J b f h n) ↔
      FirstRow C H J b f := by
  rw [Axis.all_rows u s C a J b hf]
  exact ⟨And.left, fun e => ⟨e,all_balance q b f hf⟩⟩

theorem scalar (u : R10.Journal.Kernels)
    (s : ∃ D : Original.Bases, G17.Hol128 D ∧ G17.Maass129 D) :
    Printed23 ↔ Axis.First := by
  rw [Axis.scalar u s]
  exact ⟨And.left, fun v => ⟨v,balance⟩⟩

theorem one (u : R10.Journal.Kernels) (D : Original.Bases)
    (s : G17.Hol128 D ∧ G17.Maass129 D) :
    Printed23 ↔ J20.FixedMassOne D := by
  rw [J20.scalar_fixedMassOne u D s]
  exact ⟨And.left, fun v => ⟨v,balance⟩⟩

#print axioms per_test
#print axioms all_balance
#print axioms balance
#print axioms first_row
#print axioms scalar
#print axioms one
end Absolute
end R13
end GoldbachBelowTwo.Hydra051.Independent
