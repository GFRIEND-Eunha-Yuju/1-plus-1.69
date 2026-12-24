import FanR29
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
namespace R29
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
namespace CycleR29
open FanR29
variable {n : ℕ}
theorem cycle (hn : 0 < n) (c : ℝ) :
    ∃ e : Equiv.Perm (Fin n), ∀ (k : Fin n) (x : ℝ),
      coord n c k (x+1) = coord n c (e k) x ∨
      coord n c k (x+1) = coord n c (e k) x + 1 := by
  letI : NeZero n := ⟨hn.ne'⟩
  let e : Equiv.Perm (Fin n) := finRotate n
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  refine ⟨e,?_⟩
  intro k x
  have eq : (e k).val = (k.val + 1) % n := by
    simp only [e,finRotate_apply]
    rw [Fin.val_add,Fin.val_one',Nat.add_mod_mod]
  by_cases h : k.val+1 < n
  · have he : ((e k).val:ℝ) = (k.val:ℝ)+1 := by
      rw [eq, Nat.mod_eq_of_lt h,Nat.cast_add,Nat.cast_one]
    left
    unfold FanR29.coord
    rw [he]
    ring
  · have he : (e k).val = 0 := by rw [eq,show k.val + 1 = n by omega,Nat.mod_self]
    have hk : (k.val:ℝ)+1 = n := by exact_mod_cast (show k.val + 1 = n by omega)
    right
    unfold FanR29.coord
    rw [he,Nat.cast_zero]
    field_simp
    linarith
#print axioms cycle
end CycleR29
end R29
end GoldbachBelowTwo.Hydra051.Independent
