import UnitSignR27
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
namespace UnitGateR27
open R18.ClassicalTrace UnitSignR27
theorem restricted_iff (s : Mixed18.SieveInfty) (d : FrontEdgeR27.Law) (p : OneSign false) :
    R17.Printed.Same ↔ CuspPatch24.Restricted := by
  have di := Journals.sieve_iff.mp (Mixed18.sieve s)
  have v := UnitSignR27.both s d p
  have m := (Trace19.iff_trace s).mpr (UnitSignR27.concrete s d p)
  constructor
  · intro a
    have h := (R17.Printed.iff_theorem23 s.choose s.choose_spec).mpr ⟨v,a⟩
    exact CuspPatch24.restrict ((R18.ClassicalTrace.iff_both di).mpr h).2
  · intro a
    have h := (Trace19.both s).mp ⟨m,CuspPatch24.recover s a⟩
    exact R18.ClassicalTrace.same di h.2

theorem data (s : Mixed18.SieveInfty) (d : FrontEdgeR27.Law) (p : OneSign false)
    (a : R17.Printed.Same) : T17Data ∧ F07Data := by
  have di := Journals.sieve_iff.mp (Mixed18.sieve s)
  exact R17.Cited.data ⟨s.choose,di s.choose⟩ (UnitSignR27.both s d p) a

theorem t17 (s : Mixed18.SieveInfty) (d : FrontEdgeR27.Law) (p : OneSign false)
    (a : R17.Printed.Same) : T17Data := (data s d p a).1
theorem f07 (s : Mixed18.SieveInfty) (d : FrontEdgeR27.Law) (p : OneSign false)
    (a : R17.Printed.Same) : F07Data := (data s d p a).2
#print axioms restricted_iff
#print axioms data
#print axioms t17
#print axioms f07

theorem target
    (s : Mixed18.SieveInfty) (d : FrontEdgeR27.Law) (p : OneSign false)
    (r : Exchange.point) (m : Exchange.maa) (h : Exchange.holomorphic)
    (g : Paper19.RightGRH) (k : Paper19.Gap) :
    ∃ T : ℕ, ∀ N : ℕ, Even N → T ≤ N → LiLiu b170 N := by
  have mix := UnitSignR27.concrete s d p
  obtain ⟨l39,l38,m28,h28,ks⟩ := Sources24.estimates s r m h k mix
  exact Cut59.mixed23_b170 (estimate24 Proven.topa) (exact_residual.mpr mix)
    l39 l38 m28 h28 (Sources24.dirichlet g) ks

theorem target_exact
    (s : Mixed18.SieveInfty) (d : FrontEdgeR27.Law) (p : OneSign false)
    (r : Exchange.point) (m : Exchange.maa) (h : Exchange.holomorphic)
    (g : Paper19.RightGRH) (k : Paper19.Gap) :
    ∃ T : ℕ, ∀ N : ℕ, Even N → T ≤ N →
      LiLiu ((1.69719243072854 : ℝ) - 1) N ∧
      (∃ p : ℕ, Nat.Prime p ∧ p < N ∧ ((∃ q : ℕ, Nat.Prime q ∧ N = p + q) ∨
        ∃ r q : ℕ, Nat.Prime r ∧ Nat.Prime q ∧ r < q ∧ N = p + r*q ∧
          r^100000000000000 < q^69719243072854)) := by
  have mix := UnitSignR27.concrete s d p
  obtain ⟨l39,l38,m28,h28,ks⟩ := Sources24.estimates s r m h k mix
  exact Cut59.exact_mixed23 (estimate24 Proven.topa) (exact_residual.mpr mix)
    l39 l38 m28 h28 (Sources24.dirichlet g) ks


#print axioms target
#print axioms target_exact
end UnitGateR27
end R27
end GoldbachBelowTwo.Hydra051.Independent
