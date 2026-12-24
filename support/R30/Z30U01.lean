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
namespace R30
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
namespace Lemma01

/-- A tile interior can meet a closed tile only at the same index. -/
theorem interiors {q : ℕ} [NeZero q] {i j : R29.FanR29.Tile q} {w v : ℍ}
    (hw : w ∈ ModularGroup.fdo) (hv : v ∈ ModularGroup.fd)
    (h : i.val • w = j.val • v) : i = j := by
  have hg : (j.val⁻¹ * i.val) • w ∈ ModularGroup.fd := by
    rwa [mul_smul, h, inv_smul_smul]
  have hr : Reps q (repsAt q) := repsAt_ok (NeZero.pos q)
  refine (hr i.val).unique ?_ ?_
  · rw [mul_inv_cancel]
    exact (CongruenceSubgroup.Gamma0 q).one_mem
  · rcases ModularGroup.eq_one_or_neg_one_of_mem_fdo_mem_fd hw hg with he | he
    · rw [inv_mul_eq_iff_eq_mul.mp he, mul_one, mul_inv_cancel]
      exact (CongruenceSubgroup.Gamma0 q).one_mem
    · rw [inv_mul_eq_iff_eq_mul.mp he, mul_neg_one, neg_mul, mul_inv_cancel]
      exact R22.Cast22.neg_one_mem q

/-- The two fundamental-domain coordinates at such an intersection coincide. -/
theorem interiors_point {q : ℕ} [NeZero q] {i j : R29.FanR29.Tile q} {w v : ℍ}
    (hw : w ∈ ModularGroup.fdo) (hv : v ∈ ModularGroup.fd)
    (h : i.val • w = j.val • v) : v = w := by
  rw [interiors hw hv h] at h
  exact (MulAction.injective j.val) h.symm

#print axioms interiors
#print axioms interiors_point

end Lemma01
end R30
end GoldbachBelowTwo.Hydra051.Independent
