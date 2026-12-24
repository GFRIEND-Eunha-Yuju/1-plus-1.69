import IncrementR38
import Z38U04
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
namespace R38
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
namespace WavesR38
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x
variable {q : ℕ} [NeZero q] {A : Frame q true} {J : Incident q}
open R23.Columns23 R23.Parse23 R21.Cell24
open R33.FixedR33
variable {X Y : ℍ → ℂ} {F H : ℝ → ℂ}
set_option maxHeartbeats 500000

open R25.SpectrumR25 R25.BisectR25
variable {o : Bool} {S T : Set ℝ}

def box (N : ℕ) : Set ℝ := Icc (-(N:ℝ)) N
theorem cover : AECover volume atTop box := by
  refine ⟨ae_of_all _ (fun t => ?_), fun _ => measurableSet_Icc⟩
  obtain ⟨N,hN⟩ := exists_nat_gt |t|
  filter_upwards [eventually_ge_atTop N] with n hn
  exact abs_le.mp (hN.le.trans (Nat.cast_le.mpr hn))

theorem mono : Monotone box := by
  intro m n h
  have hm : (m:ℝ) ≤ n := by exact_mod_cast h
  exact Icc_subset_Icc (neg_le_neg hm) hm

theorem seg (n : ℕ) : segment (box n) := ⟨measurableSet_Icc,n,Subset.rfl⟩

def one (J : Incident q) (b : ℝ → J.ι → ℂ) (o : Bool) (N : ℕ) :=
  SpectrumR25.wave J b (box N ∩ side o)

theorem cauchy (ho : SpectrumR25.Orthogonal A o) (b : ℝ → A.J.ι → ℂ)
    (hb : ∀ j, MemLp (fun t => b t j) 2 volume) :
    ∃ h : ∀ n, MemLp (one A.J b o n) 2 (areaAt q),
      CauchySeq (fun n => (h n).toLp (one A.J b o n)) := by
  have ht (n : ℕ) : segment (box n ∩ side o) :=
    sub_segment (seg n) (measurableSet_Icc.inter (side_meas o)) inter_subset_left
  have hs (n : ℕ) : Sq (box n ∩ side o) b := fun j => (hb j).restrict _
  have mem (n : ℕ) := (ho.packet b _ (ht n) inter_subset_right (hs n)).2.1
  refine ⟨mem,Lemma03.cauchy _ _ (Lemma04.side_limit b hb box cover o) ?_⟩
  intro m n hmn
  exact (DenseR31.sq (mem n) (mem m)).symm.trans
    (IncrementR38.wave_sq ho b (ht n) inter_subset_right (hs n) (ht m).1
      (fun _ h => ⟨mono hmn h.1,h.2⟩))

#print axioms cover
#print axioms cauchy
end WavesR38
end R38
end GoldbachBelowTwo.Hydra051.Independent
