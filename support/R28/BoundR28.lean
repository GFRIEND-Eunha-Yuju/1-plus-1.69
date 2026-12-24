import HigherR28
import DynamicsR28
import Z28U03
import Z28U14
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
namespace BoundR28
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x
variable {q : ℕ} [NeZero q] {A : Frame q true} {ι : Type} [Fintype ι] {S T : Set ℝ}
open FieldR28
open PartialR28 PartsR28
variable {F : FieldFn} {k : ℝ}
theorem derivative (h : FieldR28.Smooth F) (p : FieldR28.PDE F k) (pf : FieldR28.Periodic F) (xf : FieldR28.Periodic (FieldR28.X F))
    (pv : FieldR28.Periodic (FieldR28.U F)) (xv : FieldR28.Periodic (FieldR28.X (FieldR28.U F)))
    (B : ℝ) (hB : 0 ≤ B) (hb : ∀ y, 0 < y → FieldR28.sq F y ≤ B * Real.exp (-y)) :
    Tendsto (fun n : ℕ => FieldR28.sq (FieldR28.U F) (EdgeR27.level n)) atTop (𝓝 0) := by
  have hw (u : ℝ) : 0 ≤ FieldR28.weight u := (Real.exp_pos _).le
  have h1 := su h
  have h2 := su h1
  have h3 := su h2
  apply Lemma14.decay_bound (FieldR28.sq (FieldR28.U F)) (nonneg _) B (InteriorR28.factor |k|) hB
    (InteriorR28.fac_pos _ (abs_nonneg _))
  intro u hu
  refine DynamicsR28.estimate (ContDiff.continuous h) (ContDiff.continuous h1)
    (ContDiff.continuous h2) (ContDiff.continuous h3) (du h) (du h1) (du h2)
    k ?_ ?_ hB hb u hu
  · intro y
    exact Lemma03.h2_lower_signed (nonneg _ _) (mul_nonneg (hw y) (nonneg _ _))
      (energy h pf xf p y)
  · intro y
    exact Lemma03.lower_signed (nonneg _ _) (nonneg _ _) (mul_nonneg (hw y) (nonneg _ _))
      (mul_nonneg (hw y) (nonneg _ _)) (nonneg _ _) (HigherR28.positive h y)
      (energy h pf xf p y) (HigherR28.energy2 h p xf pv xv y)
#print axioms derivative
end BoundR28
end R28
end GoldbachBelowTwo.Hydra051.Independent
