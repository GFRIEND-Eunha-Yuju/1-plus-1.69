import PartsR28
import Z28U12
import Z28U13
import Z28U10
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
namespace HigherR28
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x
variable {q : ℕ} [NeZero q] {A : Frame q true} {ι : Type} [Fintype ι] {S T : Set ℝ}
open FieldR28
open PartialR28 PartsR28
variable {F : FieldFn} {k : ℝ}
theorem third (h : FieldR28.Smooth F) (p : FieldR28.PDE F k) (u x : ℝ) :
    FieldR28.U (FieldR28.U (FieldR28.U F)) u x =
      -(FieldR28.weight u:ℂ)* FieldR28.X (FieldR28.X (FieldR28.U F)) u x - (k:ℂ)*FieldR28.U F u x - 2 * (FieldR28.weight u:ℂ) * FieldR28.X (FieldR28.X F) u x := by
  have ht := Lemma13.third k F (FieldR28.U F) (FieldR28.U (FieldR28.U F)) (FieldR28.X (FieldR28.X F)) (FieldR28.U (FieldR28.X (FieldR28.X F)))
    (du (su h)) (du h) (du (sx (sx h))) p u x
  rw [twice h] at ht
  exact (du (su (su h)) u x).unique ht
theorem energy2 (h : FieldR28.Smooth F) (p : FieldR28.PDE F k) (xf : FieldR28.Periodic (FieldR28.X F))
    (pv : FieldR28.Periodic (FieldR28.U F)) (xv : FieldR28.Periodic (FieldR28.X (FieldR28.U F))) (u : ℝ) :
    sq2 (FieldR28.U F) (FieldR28.U (FieldR28.U F)) (FieldR28.U (FieldR28.U (FieldR28.U F))) u =
      2 * FieldR28.sq (FieldR28.U (FieldR28.U F)) u - 2*k*FieldR28.sq (FieldR28.U F) u +
        2*(FieldR28.weight u * FieldR28.sq (FieldR28.X (FieldR28.U F)) u) + 4*(FieldR28.weight u * FieldR28.cross (FieldR28.X F) (FieldR28.X (FieldR28.U F)) u) := by
  have hu := su h
  have H := Lemma12.combine _ _ _ _ (FieldR28.weight u) k (row (su hu) u)
    (row (sx (sx h)) u) (row hu u) (row (sx (sx hu)) u)
  unfold sq2
  simp_rw [third h p u]
  refine H.trans ?_
  have H1 := diagonal hu pv xv u
  have H2 := parts h hu xf pv u
  unfold FieldR28.cross at H1 H2
  rw [H1,H2]
  unfold FieldR28.sq FieldR28.cross
  ring
theorem positive (h : FieldR28.Smooth F) (u : ℝ) :
    0 ≤ FieldR28.weight u * FieldR28.sq (FieldR28.X F) u + FieldR28.weight u * FieldR28.sq (FieldR28.X (FieldR28.U F)) u +
       2 * (FieldR28.weight u * FieldR28.cross (FieldR28.X F) (FieldR28.X (FieldR28.U F)) u) := by
  have hs := Lemma10.integral_norm_add_sq_nonneg _ _ (row (sx h) u) (row (sx (su h)) u)
  unfold FieldR28.sq FieldR28.cross
  have hc := mul_nonneg (show 0 ≤ FieldR28.weight u from (Real.exp_pos _).le) hs
  linarith only [hc]
#print axioms third
#print axioms energy2
#print axioms positive
end HigherR28
end R28
end GoldbachBelowTwo.Hydra051.Independent
