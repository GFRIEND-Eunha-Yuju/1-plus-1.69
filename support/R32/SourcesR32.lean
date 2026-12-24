import FinalR32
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
namespace R32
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
namespace SourcesR32
open R28.Lemma42 R28.Lemma44
/-- Fix the bases furnished by the mixed-cusp chart before choosing any
window lengths, test functions, or epsilon. -/
def levels (v : TwoCusps.Theorem23) : Original.Bases := fun q _ => (v q true).choose

variable (v : TwoCusps.Theorem23)
    (a : EstimateDI (hol128 (levels v))) (b : EstimateDI (maass129 (levels v)))
include a b

theorem sieve : Mixed18.SieveInfty :=
  R28.Lemma42.sieveInfty_of_split (levels v) a b

theorem data : T17Data ∧ F07Data := by
  have di := Journals.sieve_iff.mp (Mixed18.sieve (sieve v a b))
  obtain ⟨u,w⟩ := R17.Printed.from_theorem23 v
  exact R17.Cited.data ⟨levels v,di (levels v)⟩ u w

theorem concrete : Concrete23 := by
  have di := Journals.sieve_iff.mp (Mixed18.sieve (sieve v a b))
  exact ((Anchor.iff_trace di).mp (R17.Printed.from_theorem23 v).1).2

variable (r : FirstInfinity (levels v))
    (u : ThirdInfinity (Exchange.canonical (levels v)))
    (m : R28.Lemma24.Shared215 (levels v))
    (g : R7.GRH)
    (k : ∀ (q : ℕ) [NeZero q] (i : ℕ), (975 : ℝ) / 4096 ≤ (levels v q).ev i)
include r u m g k
theorem inputs : ArticlesR28.Six :=
  ArticlesR28.use_all (D:=levels v) ⟨a,b,r,u,m,g,k⟩

theorem target : ∃ T : ℕ, ∀ N : ℕ, Even N → T ≤ N → LiLiu b170 N := by
  obtain ⟨s,pt,ma,ho,gr,ks⟩ := inputs v a b r u m g k
  have mix := concrete v a b
  obtain ⟨l39,l38,m28,h28,gap⟩ := Sources24.estimates s pt ma ho ks mix
  exact Cut59.mixed23_b170 (estimate24 Proven.topa) (exact_residual.mpr mix)
    l39 l38 m28 h28 (Sources24.dirichlet gr) gap

theorem exact_target :
    ∃ T : ℕ, ∀ N : ℕ, Even N → T ≤ N →
      LiLiu ((1.69719243072854 : ℝ) - 1) N ∧
      (∃ p : ℕ, Nat.Prime p ∧ p < N ∧ ((∃ q : ℕ, Nat.Prime q ∧ N = p + q) ∨
        ∃ r q : ℕ, Nat.Prime r ∧ Nat.Prime q ∧ r < q ∧ N = p + r*q ∧
          r^100000000000000 < q^69719243072854)) := by
  obtain ⟨s,pt,ma,ho,gr,ks⟩ := inputs v a b r u m g k
  have mix := concrete v a b
  obtain ⟨l39,l38,m28,h28,gap⟩ := Sources24.estimates s pt ma ho ks mix
  exact Cut59.exact_mixed23 (estimate24 Proven.topa) (exact_residual.mpr mix)
    l39 l38 m28 h28 (Sources24.dirichlet gr) gap

#print axioms levels
#print axioms sieve
#print axioms data
#print axioms concrete
#print axioms inputs
#print axioms target
#print axioms exact_target
#check data
#check target
#check exact_target
end SourcesR32
end R32
end GoldbachBelowTwo.Hydra051.Independent
