import SeamR28
import RootR28
import ArticlesR28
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
namespace R28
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
namespace FinalR28
open R18.ClassicalTrace UnitSignR27
theorem concrete (s : Mixed18.SieveInfty) (d : SeamR28.Law) (p : OneSign false) :
    Concrete23 := HydraR28.concrete s (SeamR28.to_core d) p

theorem data (s : Mixed18.SieveInfty) (d : SeamR28.Law) (p : OneSign false)
    (a : R17.Printed.Same) : T17Data ∧ F07Data :=
  RootR28.data s (SeamR28.to_core d) p a

theorem target
    (s : Mixed18.SieveInfty) (d : SeamR28.Law) (p : OneSign false)
    (r : Exchange.point) (m : Exchange.maa) (h : Exchange.holomorphic)
    (g : Paper19.RightGRH) (k : Paper19.Gap) :
    ∃ T : ℕ, ∀ N : ℕ, Even N → T ≤ N → LiLiu b170 N :=
  RootR28.target s (SeamR28.to_core d) p r m h g k

theorem linked {D : Original.Bases} (u : ArticlesR28.Journal D)
    (d : SeamR28.Law) (p : OneSign false) :
    ∃ T : ℕ, ∀ N : ℕ, Even N → T ≤ N → LiLiu b170 N := by
  obtain ⟨s,r,m,h,g,k⟩ := ArticlesR28.use_all u
  exact target s d p r m h g k

/-- Separate paper route. It still requires the full two-chart identity. -/
theorem by_source (D : Original.Bases)
    (s : Lemma42.EstimateDI (Lemma42.hol128 D)) (z : Lemma42.EstimateDI (Lemma42.maass129 D))
    (v : R18.ClassicalTrace.AtChart true)
    (r : Lemma44.FirstInfinity D) (c : Lemma44.ThirdInfinity (Exchange.canonical D))
    (b : Lemma24.Shared215 D) (g : R7.GRH)
    (k : ∀ (q : ℕ) [NeZero q] (i : ℕ), (975 : ℝ) / 4096 ≤ (D q).ev i) :
    ∃ T : ℕ, ∀ N : ℕ, Even N → T ≤ N → LiLiu b170 N := by
  obtain ⟨s',r',m',h',g',k'⟩ := ArticlesR28.use_all (D:=D) ⟨s,z,r,c,b,g,k⟩
  exact Finish24.by_papers s' v r' m' h' g' k'

theorem joint_sources {D : Original.Bases} (u : ArticlesR28.Journal D)
    (v : R18.ClassicalTrace.AtChart true) (a : R18.ClassicalTrace.AtChart false) :
    T17Data ∧ F07Data ∧ Concrete23 ∧
    (∃ T : ℕ, ∀ N : ℕ, Even N → T ≤ N → LiLiu b170 N) := by
  obtain ⟨s,r,m,h,g,k⟩ := ArticlesR28.use_all u
  exact Finish24.combined s v r m h g k a
#print axioms concrete
#print axioms data
#print axioms target
#print axioms linked
#print axioms by_source
#print axioms joint_sources
end FinalR28
end R28
end GoldbachBelowTwo.Hydra051.Independent
