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
namespace R14
open R13
open R12
open R9 R10 R11
open R7 R7.Published
open R6 R6.Sources R6.Page Article4 Article5 FullTest

namespace SameM
open R11.H17 R11.Moves
variable {q : ℕ} [NeZero q] (C : Spatial.CuspBasis q)
def packet (b : Bool) (h n : ℕ) (K : ℂ → ℂ) (i : ℕ) :=
  conj (X C i h) * H17.coeff C 1 i (Kuz.signed b n) * H17.weight C K i

theorem exact_sum (b : Bool) (h n : ℕ) (f : ℝ → ℂ) :
    TwoCusps.discrete C false b h n f = ∑' i, packet C b h n (Kuz.transform b f) i := by
  rw [TwoCusps.discrete,← tsum_mul_left]
  refine tsum_congr fun i => ?_
  simp only [packet,H17.X, H17.coeff, H17.weight,H17.abs_signed,Int.natAbs_natCast,
    map_mul, Complex.conj_ofReal, Real.sqrt_mul (Nat.cast_nonneg h), Complex.ofReal_mul,
    div_eq_mul_inv,TwoCusps.chart,Bool.false_eq_true,↓reduceIte]
  ring

variable {f : ℝ → ℂ}
variable (summ : ∀ (d : Bool) (h n : ℕ) {g : ℝ → ℂ}, FoldPairs.test g →
  Summable (packet C d h n (Kuz.transform d g)))
include summ

theorem hasSum (b : Bool) (h n : ℕ) (hf : FoldPairs.test f) :
    HasSum (packet C b h n (Kuz.transform b f)) (TwoCusps.discrete C false b h n f) := by
  rw [exact_sum]
  exact (summ b h n hf).hasSum

theorem four_hasSum (b : Bool) (h n h₁ h₂ n₁ n₂ : ℕ) (hf : FoldPairs.test f) :
    HasSum (fun i ↦
      (conj (X C i h₁ + X C i h₂) * H17.coeff C 1 i (Kuz.signed b n) -
       conj (X C i h) * (H17.coeff C 1 i (Kuz.signed b n₁) + H17.coeff C 1 i (Kuz.signed b n₂))) *
        H17.weight C (Kuz.transform b f) i)
      ((TwoCusps.discrete C false b h₁ n f +
        TwoCusps.discrete C false b h₂ n f) -
       (TwoCusps.discrete C false b h n₁ f +
        TwoCusps.discrete C false b h n₂ f)) := by
  have a := (hasSum C summ b h₁ n hf).add (hasSum C summ b h₂ n hf)
  have d := (hasSum C summ b h n₁ hf).add (hasSum C summ b h n₂ hf)
  refine (a.sub d).congr_fun fun i ↦ ?_
  simp only [packet, map_add, sub_mul, add_mul, mul_add]

omit summ in
private theorem adjoint_sum {ι : Type} [Fintype ι] (A : ι → ι → ℂ)
    (x y x' y' : ι → ℂ)
    (hx : ∀ i, x' i = ∑' j, A i j * x j)
    (hy : ∀ i, y' i = ∑' j, conj (A j i) * y j) :
    (∑' i, (conj (x' i) * y i - conj (x i) * y' i)) = 0 := by
  simp only [hx, hy, tsum_fintype, Finset.sum_sub_distrib, map_sum, map_mul,
    Finset.sum_mul, Finset.mul_sum]
  apply sub_eq_zero.mpr
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring



/-- Regroup the absolutely summable difference by eigenvalue. This does not
exchange two unbounded matrix sums or require a simple spectrum. -/
theorem four_blocks (b : Bool) (h n h₁ h₂ n₁ n₂ : ℕ) (hf : FoldPairs.test f) :
    HasSum (fun a : ℝ ↦
      (∑' i : Block C a,
        (conj (X C i h₁ + X C i h₂) * H17.coeff C 1 i (Kuz.signed b n) -
        conj (X C i h) * (H17.coeff C 1 i (Kuz.signed b n₁) + H17.coeff C 1 i (Kuz.signed b n₂)))) *
      (Kuz.transform b f (spec a) / Complex.cosh (Real.pi * spec a)))
      ((TwoCusps.discrete C false b h₁ n f +
        TwoCusps.discrete C false b h₂ n f) -
       (TwoCusps.discrete C false b h n₁ f +
        TwoCusps.discrete C false b h n₂ f)) := by
  refine ((four_hasSum C summ b h n h₁ h₂ n₁ n₂ hf).tsum_fiberwise C.ev).congr_fun fun a ↦ ?_
  rw [← tsum_mul_right]
  refine tsum_congr fun i ↦ ?_
  have e : C.ev i.val = a := i.property
  simp only [H17.weight, e]

/-- Conditional transfer for any two neighbour maps. The hypotheses concern
individual coefficient vectors only, uniformly in the frequency and independent
of the test function. The two actions are adjoint on each finite eigenspace. -/
theorem four_eq_of_adjoint (b : Bool) (up down : ℕ → ℕ)
    (act : ∀ a : ℝ, ∃ A : Block C a → Block C a → ℂ,
      (∀ (i : Block C a) (m : ℕ), X C i (up m) + X C i (down m) =
        ∑' j, A i j * X C j m) ∧
      (∀ (i : Block C a) (m : ℕ),
        H17.coeff C 1 i (Kuz.signed b (up m)) + H17.coeff C 1 i (Kuz.signed b (down m)) =
          ∑' j, conj (A j i) * H17.coeff C 1 j (Kuz.signed b m)))
    (h n : ℕ) (hf : FoldPairs.test f) :
    TwoCusps.discrete C false b (up h) n f +
      TwoCusps.discrete C false b (down h) n f =
    TwoCusps.discrete C false b h (up n) f +
      TwoCusps.discrete C false b h (down n) f := by
  apply sub_eq_zero.mp
  apply (four_blocks C summ b h n (up h) (down h) (up n) (down n) hf).unique
  refine hasSum_zero.congr_fun fun a ↦ ?_
  obtain ⟨A, hx, hy⟩ := act a
  let : Fintype (Block C a) := (finite_block C a).fintype
  apply mul_eq_zero_of_left
  exact adjoint_sum A (fun i ↦ X C i h) (fun i ↦ H17.coeff C 1 i (Kuz.signed b n))
    (fun i ↦ X C i (up h) + X C i (down h))
    (fun i ↦ H17.coeff C 1 i (Kuz.signed b (up n)) + H17.coeff C 1 i (Kuz.signed b (down n)))
    (fun i ↦ hx i h) (fun i ↦ hy i n)


#print axioms exact_sum
#print axioms four_eq_of_adjoint
end SameM
end R14
end GoldbachBelowTwo.Hydra051.Independent
