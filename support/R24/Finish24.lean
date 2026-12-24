import Sources24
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
namespace R24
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
namespace Finish24
open R18.ClassicalTrace

theorem joint (s : Mixed18.SieveInfty) (v : Finish23.Both) : Concrete23 :=
  Finish23.trace s v

theorem target
    (s : Mixed18.SieveInfty) (v : Finish23.Both)
    (r : Exchange.point) (m : Exchange.maa) (h : Exchange.holomorphic)
    (g : Paper19.RightGRH) (k : Paper19.Gap) :
    ∃ T : ℕ, ∀ N : ℕ, Even N → T ≤ N → LiLiu b170 N := by
  have mix := joint s v
  obtain ⟨l39,l38,m28,h28,ks⟩ := Sources24.estimates s r m h k mix
  exact Cut59.mixed23_b170 (estimate24 Proven.topa) (exact_residual.mpr mix)
    l39 l38 m28 h28 (Sources24.dirichlet g) ks

theorem target_exact
    (s : Mixed18.SieveInfty) (v : Finish23.Both)
    (r : Exchange.point) (m : Exchange.maa) (h : Exchange.holomorphic)
    (g : Paper19.RightGRH) (k : Paper19.Gap) :
    ∃ T : ℕ, ∀ N : ℕ, Even N → T ≤ N →
      LiLiu ((1.69719243072854 : ℝ) - 1) N ∧
      (∃ p : ℕ, Nat.Prime p ∧ p < N ∧ ((∃ q : ℕ, Nat.Prime q ∧ N = p + q) ∨
        ∃ r q : ℕ, Nat.Prime r ∧ Nat.Prime q ∧ r < q ∧ N = p + r*q ∧
          r^100000000000000 < q^69719243072854)) := by
  have mix := joint s v
  obtain ⟨l39,l38,m28,h28,ks⟩ := Sources24.estimates s r m h k mix
  exact Cut59.exact_mixed23 (estimate24 Proven.topa) (exact_residual.mpr mix)
    l39 l38 m28 h28 (Sources24.dirichlet g) ks

theorem by_papers
    (s : Mixed18.SieveInfty) (v : R18.ClassicalTrace.AtChart true)
    (r : Exchange.point) (m : Exchange.maa) (h : Exchange.holomorphic)
    (g : Paper19.RightGRH) (k : Paper19.Gap) :
    ∃ T : ℕ, ∀ N : ℕ, Even N → T ≤ N → LiLiu b170 N :=
  target s (Finish23.of_paper v) r m h g k

theorem exact_by_papers
    (s : Mixed18.SieveInfty) (v : R18.ClassicalTrace.AtChart true)
    (r : Exchange.point) (m : Exchange.maa) (h : Exchange.holomorphic)
    (g : Paper19.RightGRH) (k : Paper19.Gap) :
    ∃ T : ℕ, ∀ N : ℕ, Even N → T ≤ N →
      LiLiu ((1.69719243072854 : ℝ) - 1) N ∧
      (∃ p : ℕ, Nat.Prime p ∧ p < N ∧ ((∃ q : ℕ, Nat.Prime q ∧ N = p + q) ∨
        ∃ r q : ℕ, Nat.Prime r ∧ Nat.Prime q ∧ r < q ∧ N = p + r*q ∧
          r^100000000000000 < q^69719243072854)) :=
  target_exact s (Finish23.of_paper v) r m h g k

theorem combined
    (s : Mixed18.SieveInfty) (v : R18.ClassicalTrace.AtChart true)
    (r : Exchange.point) (m : Exchange.maa) (h : Exchange.holomorphic)
    (g : Paper19.RightGRH) (k : Paper19.Gap) (a : R18.ClassicalTrace.AtChart false) :
    T17Data ∧ F07Data ∧ Concrete23 ∧
    (∃ T : ℕ, ∀ N : ℕ, Even N → T ≤ N → LiLiu b170 N) := by
  have b := Finish23.of_paper v
  obtain ⟨_,x,y⟩ := Finish23.data s b a
  exact ⟨x,y,joint s b,target s b r m h g k⟩

#print axioms joint
#print axioms target
#print axioms target_exact
#print axioms by_papers
#print axioms exact_by_papers
#print axioms combined
end Finish24
end R24
end GoldbachBelowTwo.Hydra051.Independent
