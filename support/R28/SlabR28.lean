import BoundR28
import Z28U17
import Z28U20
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
namespace SlabR28
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x
variable {q : ℕ} [NeZero q] {A : Frame q true} {ι : Type} [Fintype ι] {S T : Set ℝ}
open FieldR28
open PartialR28 PartsR28
def Vanishes (u : ℕ → ℝ → ℂ) : Prop :=
  (∀ n, Continuous (u n)) ∧ Tendsto (fun n => ∫ x, ‖u n x‖^2 ∂CollarR26.dx) atTop (𝓝 0)
def sample (F : FieldFn) (n : ℕ) := F (EdgeR27.level n)
def Bound (F : FieldFn) :=
  ∃ B : ℝ, ∀ u, 0 < u → ∀ᵐ x ∂CollarR26.dx, ‖F u x‖ ≤ Real.exp (-u/2)*B
variable {F : FieldFn}
theorem per_x (h : FieldR28.Smooth F) (p : FieldR28.Periodic F) : FieldR28.Periodic (FieldR28.X F) :=
  fun u => Lemma20.period_dx (F u) (FieldR28.X F u) (p u) (dhor h u)
theorem per_u (h : FieldR28.Smooth F) (p : FieldR28.Periodic F) : FieldR28.Periodic (FieldR28.U F) :=
  Lemma20.period_du F (FieldR28.U F) p (du h)
theorem decay (h : FieldR28.Smooth F) (p : FieldR28.Periodic F) {k : ℝ} (w : FieldR28.PDE F k) (b : Bound F) :
    Vanishes (sample F) ∧ Vanishes (sample (FieldR28.U F)) := by
  obtain ⟨B,hb⟩ := b
  have hi (u : ℝ) (hu : 0 < u) : FieldR28.sq F u ≤ B^2 * Real.exp (-u) :=
    Lemma17.sq_bound _ (row h u) B u (hb u hu)
  refine ⟨⟨fun _ => row h _,?_⟩,⟨fun _ => row (su h) _,?_⟩⟩
  · refine Lemma14.decay_bound (FieldR28.sq F) (nonneg F) (B^2) 1 (sq_nonneg _) zero_le_one ?_
    intro u hu
    rw [one_mul]
    exact (hi u (by linarith)).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (sq_nonneg _))
  · have pu := per_u h p
    exact BoundR28.derivative h w p (per_x h p) pu (per_x (su h) pu) (B^2) (sq_nonneg _) hi
#print axioms decay
end SlabR28
end R28
end GoldbachBelowTwo.Hydra051.Independent
