import Law23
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
namespace R23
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

namespace Finish23
open R18.ClassicalTrace
def Both : Prop := ∀ b, Frames21.Row b

theorem of_paper (v : R18.ClassicalTrace.AtChart true) : Both := Frames21.journal_row v

theorem spatial (s : Mixed18.SieveInfty) (v : Both) : Signs20.SpatialPair :=
  Signs20.of_mixed s (Frames21.mixed s (v true) (v false))

theorem from_norm (d : Law23.NormLaw) (p : Law23.SameSign) : Both := by
  intro b
  cases b
  · exact Frames21.plus_iff.mp (Law23.plus p)
  · exact Law23.minus d

theorem trace (s : Mixed18.SieveInfty) (v : Both) : Concrete23 :=
  Signs20.trace s (spatial s v)

theorem iff_trace (s : Mixed18.SieveInfty) : Both ↔ Concrete23 := by
  refine ⟨trace s, fun e => ?_⟩
  exact of_paper ((Trace19.at_chart s).mp ((Trace19.iff_trace s).mpr e))

theorem data (s : Mixed18.SieveInfty) (v : Both) (a : R18.ClassicalTrace.AtChart false) :
    Common19.Uniform ∧ T17Data ∧ F07Data := Signs20.data s (spatial s v) a

theorem concrete (s : Mixed18.SieveInfty) (d : Law23.NormLaw) (p : Law23.SameSign) : Concrete23 :=
  trace s (from_norm d p)

theorem seed_data (s : Mixed18.SieveInfty) (d : Law23.NormLaw) (p : Law23.SameSign)
    (a : R18.ClassicalTrace.AtChart false) : Common19.Uniform ∧ T17Data ∧ F07Data :=
  data s (from_norm d p) a

theorem f07 (s : Mixed18.SieveInfty) (a : R18.ClassicalTrace.AtChart false) : F07Data :=
  Forum19.data s a

theorem t17 (s : Mixed18.SieveInfty) (d : Law23.NormLaw) (p : Law23.SameSign)
    (a : R18.ClassicalTrace.AtChart false) : T17Data :=
  (seed_data s d p a).2.1

#print axioms f07
#print axioms t17
#print axioms concrete
#print axioms seed_data
#print axioms of_paper
#print axioms spatial
#print axioms from_norm
#print axioms trace
#print axioms iff_trace
#print axioms data
theorem target
    (s : Mixed18.SieveInfty) (v : Both)
    (r : Exchange.point) (m : Exchange.maa) (h : Exchange.holomorphic)
    (g : Paper19.RightGRH) (k : Paper19.Gap) :
    ∃ T : ℕ, ∀ N : ℕ, Even N → T ≤ N → LiLiu b170 N := by
  have mix := trace s v
  obtain ⟨l39,l38,m28,h28,ks⟩ := Paper19.estimates s r m h k mix
  exact Cut59.mixed23_b170 (estimate24 Proven.topa) (exact_residual.mpr mix)
    l39 l38 m28 h28 (d14_grh_iff.mpr (Q17.grh_iff_half_plane.mpr g)) ks

theorem target_exact
    (s : Mixed18.SieveInfty) (v : Both)
    (r : Exchange.point) (m : Exchange.maa) (h : Exchange.holomorphic)
    (g : Paper19.RightGRH) (k : Paper19.Gap) :
    ∃ T : ℕ, ∀ N : ℕ, Even N → T ≤ N →
      LiLiu ((1.69719243072854 : ℝ) - 1) N ∧
      (∃ p : ℕ, Nat.Prime p ∧ p < N ∧ ((∃ q : ℕ, Nat.Prime q ∧ N = p + q) ∨
        ∃ r q : ℕ, Nat.Prime r ∧ Nat.Prime q ∧ r < q ∧ N = p + r*q ∧
          r^100000000000000 < q^69719243072854)) := by
  have mix := trace s v
  obtain ⟨l39,l38,m28,h28,ks⟩ := Paper19.estimates s r m h k mix
  exact Cut59.exact_mixed23 (estimate24 Proven.topa) (exact_residual.mpr mix)
    l39 l38 m28 h28 (d14_grh_iff.mpr (Q17.grh_iff_half_plane.mpr g)) ks

theorem target_1697
    (s : Mixed18.SieveInfty) (v : Both)
    (r : Exchange.point) (m : Exchange.maa) (h : Exchange.holomorphic)
    (g : Paper19.RightGRH) (k : Paper19.Gap) :
    ∃ T : ℕ, ∀ N : ℕ, Even N → T ≤ N → LiLiu ((1.69719243072854 : ℝ) - 1) N := by
  obtain ⟨T,t⟩ := target_exact s v r m h g k
  exact ⟨T,fun N e a => (t N e a).1⟩

theorem target_strict
    (s : Mixed18.SieveInfty) (v : Both)
    (r : Exchange.point) (m : Exchange.maa) (h : Exchange.holomorphic)
    (g : Paper19.RightGRH) (k : Paper19.Gap) :
    StrictPair.pairs := by
  obtain ⟨T,t⟩ := target_exact s v r m h g k
  refine ⟨T,?_⟩
  intro N e a
  obtain ⟨p,hp,lt,w⟩ := (t N e a).2
  refine ⟨p,hp,lt,?_⟩
  rcases w with sum | ⟨r,q,hr,hq,ord,eq,rq⟩
  · exact Or.inl sum
  · exact Or.inr ⟨r,q,hr,hq,ord,eq,rq,StrictPair.descend hq rq⟩

theorem by_papers
    (s : Mixed18.SieveInfty) (v : R18.ClassicalTrace.AtChart true)
    (r : Exchange.point) (m : Exchange.maa) (h : Exchange.holomorphic)
    (g : Paper19.RightGRH) (k : Paper19.Gap) :
    ∃ T : ℕ, ∀ N : ℕ, Even N → T ≤ N → LiLiu b170 N :=
  target s (of_paper v) r m h g k

theorem exact_by_papers
    (s : Mixed18.SieveInfty) (v : R18.ClassicalTrace.AtChart true)
    (r : Exchange.point) (m : Exchange.maa) (h : Exchange.holomorphic)
    (g : Paper19.RightGRH) (k : Paper19.Gap) :
    ∃ T : ℕ, ∀ N : ℕ, Even N → T ≤ N →
      LiLiu ((1.69719243072854 : ℝ) - 1) N ∧
      (∃ p : ℕ, Nat.Prime p ∧ p < N ∧ ((∃ q : ℕ, Nat.Prime q ∧ N = p + q) ∨
        ∃ r q : ℕ, Nat.Prime r ∧ Nat.Prime q ∧ r < q ∧ N = p + r*q ∧
          r^100000000000000 < q^69719243072854)) :=
  target_exact s (of_paper v) r m h g k

theorem combined
    (s : Mixed18.SieveInfty) (v : R18.ClassicalTrace.AtChart true)
    (r : Exchange.point) (m : Exchange.maa) (h : Exchange.holomorphic)
    (g : Paper19.RightGRH) (k : Paper19.Gap) (a : R18.ClassicalTrace.AtChart false) :
    T17Data ∧ F07Data ∧ Concrete23 ∧
    (∃ T : ℕ, ∀ N : ℕ, Even N → T ≤ N → LiLiu b170 N) := by
  have t := of_paper v
  obtain ⟨_,x,y⟩ := data s t a
  exact ⟨x,y,trace s t,target s t r m h g k⟩

theorem target_from_norm
    (s : Mixed18.SieveInfty) (d : Law23.NormLaw) (p : Law23.SameSign)
    (r : Exchange.point) (m : Exchange.maa) (h : Exchange.holomorphic)
    (g : Paper19.RightGRH) (k : Paper19.Gap) :
    ∃ T : ℕ, ∀ N : ℕ, Even N → T ≤ N → LiLiu b170 N :=
  target s (from_norm d p) r m h g k

theorem exact_from_norm
    (s : Mixed18.SieveInfty) (d : Law23.NormLaw) (p : Law23.SameSign)
    (r : Exchange.point) (m : Exchange.maa) (h : Exchange.holomorphic)
    (g : Paper19.RightGRH) (k : Paper19.Gap) :
    ∃ T : ℕ, ∀ N : ℕ, Even N → T ≤ N →
      LiLiu ((1.69719243072854 : ℝ) - 1) N ∧
      (∃ p : ℕ, Nat.Prime p ∧ p < N ∧ ((∃ q : ℕ, Nat.Prime q ∧ N = p + q) ∨
        ∃ r q : ℕ, Nat.Prime r ∧ Nat.Prime q ∧ r < q ∧ N = p + r*q ∧
          r^100000000000000 < q^69719243072854)) :=
  target_exact s (from_norm d p) r m h g k

#print axioms target
#print axioms target_exact
#print axioms target_1697
#print axioms target_strict
#print axioms by_papers
#print axioms exact_by_papers
#print axioms combined
#print axioms target_from_norm
#print axioms exact_from_norm

end Finish23
end R23
end GoldbachBelowTwo.Hydra051.Independent
