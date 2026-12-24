import FamilyR43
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
namespace R43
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
namespace CommonR43
open R18.ClassicalTrace R28.Lemma42 R42.DuoR42
open FamilyR43

variable (p : SelectedR42.Selected true)
variable (a : EstimateDI (holSum (FamilyR43.Base p))) (b : EstimateDI (maaSum (FamilyR43.Base p)))
include p a b

theorem trace : Concrete23 :=
  DoubleR43.trace (DoubleR43.from_paper p)
    (GroundR42.sieve ((FamilyR43.sieve_h _).mpr a) ((FamilyR43.sieve_m _).mpr b))

theorem data (w : SelectedR42.Selected false) : T17Data ∧ F07Data :=
  DoubleR43.data (DoubleR43.from_paper p) ((FamilyR43.sieve_h _).mpr a)
    ((FamilyR43.sieve_m _).mpr b) w

variable (r : FamilyR43.PointM (FamilyR43.Base p)) (u : FamilyR43.PointH (FamilyR43.Base p))
variable (m : FamilyR43.Moments (FamilyR43.Base p)) (g : R7.GRH) (k : FamilyR43.KS (FamilyR43.Base p))
include r u m g k

theorem combined : ArticlesR28.Six :=
  PartialR43.combine ((FamilyR43.sieve_h _).mpr a) ((FamilyR43.sieve_m _).mpr b)
    (PointR43.first_tail ((FamilyR43.first _).mpr r))
    (PointR43.third_tail ((FamilyR43.third _).mpr u))
    (MomentR43.restrict ((FamilyR43.moment _).mpr m)) g
    (PartialR43.bottom_iff.mpr ((FamilyR43.gap _).mpr k))

#print axioms trace
#print axioms data
#print axioms combined

theorem target : ∃ T : ℕ, ∀ N : ℕ, Even N → T ≤ N → LiLiu b170 N := by
  obtain ⟨s,pt,ma,ho,gr,ks⟩ := combined p a b r u m g k
  have mix := DoubleR43.trace (DoubleR43.from_paper p) s
  obtain ⟨l39,l38,m28,h28,ks⟩ := Sources24.estimates s pt ma ho ks mix
  exact Cut59.mixed23_b170 (estimate24 Proven.topa) (exact_residual.mpr mix)
    l39 l38 m28 h28 (Sources24.dirichlet gr) ks

theorem exact_target :
    ∃ T : ℕ, ∀ N : ℕ, Even N → T ≤ N →
      LiLiu ((1.69719243072854 : ℝ) - 1) N ∧
      (∃ p : ℕ, Nat.Prime p ∧ p < N ∧ ((∃ q : ℕ, Nat.Prime q ∧ N = p + q) ∨
        ∃ r q : ℕ, Nat.Prime r ∧ Nat.Prime q ∧ r < q ∧ N = p + r*q ∧
          r^100000000000000 < q^69719243072854)) := by
  obtain ⟨s,pt,ma,ho,gr,ks⟩ := combined p a b r u m g k
  have mix := DoubleR43.trace (DoubleR43.from_paper p) s
  obtain ⟨l39,l38,m28,h28,ks⟩ := Sources24.estimates s pt ma ho ks mix
  exact Cut59.exact_mixed23 (estimate24 Proven.topa) (exact_residual.mpr mix)
    l39 l38 m28 h28 (Sources24.dirichlet gr) ks

#print axioms target
#print axioms exact_target
end CommonR43
end R43
end GoldbachBelowTwo.Hydra051.Independent
