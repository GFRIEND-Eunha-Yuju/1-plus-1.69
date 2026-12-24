import PartialR28
import Z28U09
import Z28U11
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
namespace PartsR28
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x
variable {q : ℕ} [NeZero q] {A : Frame q true} {ι : Type} [Fintype ι] {S T : Set ℝ}
open FieldR28
open PartialR28
variable {F G : FieldFn}
theorem row (h : FieldR28.Smooth F) (u : ℝ) : Continuous (F u) :=
  FieldR28.slice (ContDiff.continuous h) u
theorem sx (h : FieldR28.Smooth F) : FieldR28.Smooth (FieldR28.X F) := smoothD h (0,1)
theorem su (h : FieldR28.Smooth F) : FieldR28.Smooth (FieldR28.U F) := smoothD h (1,0)
theorem cross_self (F : FieldFn) (u : ℝ) : FieldR28.cross F F u = FieldR28.sq F u := by
  unfold FieldR28.cross FieldR28.sq
  apply integral_congr_ae
  filter_upwards with x
  rw [Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]

theorem parts (hf : FieldR28.Smooth F) (hg : FieldR28.Smooth G) (xf : FieldR28.Periodic (FieldR28.X F)) (pg : FieldR28.Periodic G) (u : ℝ) :
    FieldR28.cross (FieldR28.X (FieldR28.X F)) G u = -FieldR28.cross (FieldR28.X F) (FieldR28.X G) u :=
  Lemma09.parts _ _ _ _ (row (sx hf) u) (row hg u)
    (row (sx (sx hf)) u) (row (sx hg) u) (dhor (sx hf) u) (dhor hg u)
    (by simpa only [zero_add] using xf u 0) (by simpa only [zero_add] using pg u 0)

theorem diagonal (hf : FieldR28.Smooth F) (pf : FieldR28.Periodic F) (xf : FieldR28.Periodic (FieldR28.X F)) (u : ℝ) :
    FieldR28.cross (FieldR28.X (FieldR28.X F)) F u = -FieldR28.sq (FieldR28.X F) u := by
  rw [parts hf hf xf pf,cross_self]

theorem energy (hf : FieldR28.Smooth F) (pf : FieldR28.Periodic F) (xf : FieldR28.Periodic (FieldR28.X F)) {k : ℝ}
    (p : FieldR28.PDE F k) (u : ℝ) :
    sq2 F (FieldR28.U F) (FieldR28.U (FieldR28.U F)) u =
      2 * FieldR28.sq (FieldR28.U F) u + 2 * (FieldR28.weight u * FieldR28.sq (FieldR28.X F) u) - 2 * k * FieldR28.sq F u := by
  have h := Lemma11.combine _ _ _ (FieldR28.weight u) k (row (su hf) u) (row (sx (sx hf)) u) (row hf u)
  unfold sq2
  simp_rw [p u]
  refine h.trans ?_
  have hh := diagonal hf pf xf u
  unfold FieldR28.cross at hh
  rw [hh]
  unfold FieldR28.sq
  ring
#print axioms parts
#print axioms energy
end PartsR28
end R28
end GoldbachBelowTwo.Hydra051.Independent
