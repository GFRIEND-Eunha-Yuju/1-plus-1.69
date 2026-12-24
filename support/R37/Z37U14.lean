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
namespace R37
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
namespace Lemma14
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x

/-- A common unit phase cancels in the pairing before reindexing the weighted sum. -/
theorem discrete {α β : Type} (σ : α ≃ β) (u x y : α → ℂ) (X Y w : β → ℂ)
    (h : ∀ j, ‖u j‖ = 1 ∧ x j = u j * X (σ j) ∧ y j = u j * Y (σ j)) :
    (∑' j, conj (x j) * y j * w (σ j)) = ∑' j, conj (X j) * Y j * w j := by
  refine Eq.trans ?_ (σ.tsum_eq fun j ↦ conj (X j) * Y j * w j)
  refine tsum_congr fun j ↦ ?_
  obtain ⟨hu, hx, hy⟩ := h j
  rw [hx, hy, map_mul, mul_mul_mul_comm (conj (u j)) _ (u j), Complex.conj_mul', hu]
  simp

#print axioms discrete

/-- A spectral weight can be evaluated in either enumeration of matching eigenvalues. -/
theorem discrete_eigen {α β γ : Type} (σ : α ≃ β) (u x y : α → ℂ) (X Y : β → ℂ)
    (t : α → γ) (T : β → γ) (w : γ → ℂ)
    (h : ∀ i, ‖u i‖ = 1 ∧ x i = u i * X (σ i) ∧ y i = u i * Y (σ i))
    (ht : ∀ i, t i = T (σ i)) :
    (∑' i, conj (x i) * y i * w (t i)) = ∑' j, conj (X j) * Y j * w (T j) := by
  refine Eq.trans ?_ (discrete σ u x y X Y (fun j ↦ w (T j)) h)
  exact tsum_congr fun i ↦ by rw [ht i]

#print axioms discrete_eigen

/-- The branch conditions recover the canonical spectral parameter in permuted order. -/
theorem discrete_spec {α β : Type} (σ : α ≃ β) (u x y : α → ℂ) (X Y : β → ℂ)
    (t : α → ℂ) (ev : β → ℝ) (w : ℂ → ℂ)
    (h : ∀ i, ‖u i‖ = 1 ∧ x i = u i * X (σ i) ∧ y i = u i * Y (σ i))
    (he : ∀ i, 1/4 + t i ^ 2 = (ev (σ i) : ℂ))
    (hr : ∀ i, 0 ≤ (t i).re) (hi : ∀ i, (t i).im ≤ 0) :
    (∑' i, conj (x i) * y i * w (t i)) = ∑' j, conj (X j) * Y j * w (spec (ev j)) :=
  discrete_eigen σ u x y X Y t (fun j ↦ spec (ev j)) w h
    (fun i ↦ R18.P06.branch_eq_spec (he i) (hr i) (hi i))

#print axioms discrete_spec

/-- For positive real parameters the matching eigenvalues alone fix the branch. -/
theorem discrete_positive {α β : Type} (σ : α ≃ β) (u x y : α → ℂ) (X Y : β → ℂ)
    (t : α → ℝ) (ev : β → ℝ) (w : ℂ → ℂ)
    (h : ∀ i, ‖u i‖ = 1 ∧ x i = u i * X (σ i) ∧ y i = u i * Y (σ i))
    (ht : ∀ i, 0 < t i) (he : ∀ i, 1/4 + t i ^ 2 = ev (σ i)) :
    (∑' i, conj (x i) * y i * w (t i)) = ∑' j, conj (X j) * Y j * w (spec (ev j)) := by
  refine discrete_spec σ u x y X Y (fun i ↦ (t i : ℂ)) ev w h ?_ ?_ ?_
  · intro i
    simp [← he i]
  · exact fun i ↦ (ht i).le
  · exact fun _ ↦ le_rfl

#print axioms discrete_positive

/-- The discrete part of the positive mixed-cusp trace at frequencies 1 and n. -/
theorem positive_trace {q : ℕ} [NeZero q] (C : Spatial.CuspBasis q) (n : ℕ) (f : ℝ → ℂ)
    {α : Type} (σ : α ≃ ℕ) (u x y t : α → ℂ)
    (h : ∀ i, ‖u i‖ = 1 ∧ x i = u i * Fiber.rho C 1 (σ i) 1 ∧
      y i = u i * Fiber.rho C (TwoCusps.chart q true) (σ i) n)
    (he : ∀ i, 1/4 + t i ^ 2 = (C.ev (σ i) : ℂ))
    (hr : ∀ i, 0 ≤ (t i).re) (hi : ∀ i, (t i).im ≤ 0) :
    (∑' i, conj (x i) * y i * ((Real.sqrt n : ℂ) / Complex.cosh (Real.pi * t i)) *
      Kuz.transform false f (t i)) = TwoCusps.discrete C true false 1 n f := by
  rw [← R17.Printed.row_eq]
  simpa only [R17.Printed.row, Kuz.signed, Bool.false_eq_true, ite_false, Nat.cast_one,
    one_mul, mul_assoc] using
    discrete_spec σ u x y (fun j ↦ Fiber.rho C 1 j 1)
      (fun j ↦ Fiber.rho C (TwoCusps.chart q true) j n) t C.ev
      (fun z ↦ ((Real.sqrt n : ℂ) / Complex.cosh (Real.pi * z)) * Kuz.transform false f z)
      h he hr hi

#print axioms positive_trace

end Lemma14
end R37
end GoldbachBelowTwo.Hydra051.Independent
