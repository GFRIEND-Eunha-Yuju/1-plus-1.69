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

namespace K13

open R11.PrimeStep (Recurs)

/-- The two Hecke actions agree at primes away from the level. -/
def Good (q : ℕ) (F : ℕ → ℕ → ℂ) : Prop :=
  ∀ p h n : ℕ, p.Prime → 0 < h → 0 < n → ¬ p ∣ q →
    F (p * h) n + R11.PrimeStep.lower q p h (fun m ↦ F m n) =
      F h (p * n) + R11.PrimeStep.lower q p n (F h)

variable {q : ℕ} {F G : ℕ → ℕ → ℂ}

theorem Good.of_recurs (u : Recurs q F) : Good q F :=
  fun p h n hp hh hn _ ↦ u p h n hp hh hn

/-- Agreement on rows supported on the primes of the level determines all positive entries. -/
theorem Good.first (u : Good q F) (v : Good q G)
    (base : ∀ h : ℕ, 0 < h → (∀ p : ℕ, p.Prime → p ∣ h → p ∣ q) →
      ∀ n : ℕ, 0 < n → F h n = G h n) :
    ∀ h n : ℕ, 0 < h → 0 < n → F h n = G h n := by
  intro h
  induction h using Nat.strong_induction_on with
  | ind m ih =>
    intro n hm hn
    by_cases hs : ∀ p : ℕ, p.Prime → p ∣ m → p ∣ q
    · exact base m hm hs n hn
    push Not at hs
    obtain ⟨p, hp, ⟨d, rfl⟩, hpq⟩ := hs
    have hd : 0 < d := Nat.pos_of_ne_zero fun z ↦ by simp [z] at hm
    have hlt : d < p * d := by simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt hd
    have left : R11.PrimeStep.lower q p d (fun z ↦ F z n) =
        R11.PrimeStep.lower q p d (fun z ↦ G z n) := by
      simp only [R11.PrimeStep.lower, ite_eq_right hpq]
      split
      · next hpd =>
          exact ih (d / p) (lt_trans (Nat.div_lt_self hd hp.one_lt) hlt) n
            (Nat.div_pos (Nat.le_of_dvd hd hpd) hp.pos) hn
      · rfl
    have right : R11.PrimeStep.lower q p n (F d) = R11.PrimeStep.lower q p n (G d) := by
      simp only [R11.PrimeStep.lower, ite_eq_right hpq]
      split
      · next hpn =>
          exact ih d hlt (n / p) hd (Nat.div_pos (Nat.le_of_dvd hn hpn) hp.pos)
      · rfl
    apply add_right_cancel (b := R11.PrimeStep.lower q p d (fun z ↦ F z n))
    rw [u p d n hp hd hn hpq, left, v p d n hp hd hn hpq, right,
      ih d hlt (p * n) hd (Nat.mul_pos hp.pos hn)]

theorem Good.add (u : Good q F) (v : Good q G) : Good q (fun h n ↦ F h n + G h n) := by
  intro p h n hp hh hn hpq
  specialize u p h n hp hh hn hpq
  specialize v p h n hp hh hn hpq
  simp only [R11.PrimeStep.lower, ite_eq_right hpq] at u v ⊢
  split_ifs at * <;> linear_combination u + v

theorem Good.sub (u : Good q F) (v : Good q G) : Good q (fun h n ↦ F h n - G h n) := by
  intro p h n hp hh hn hpq
  specialize u p h n hp hh hn hpq
  specialize v p h n hp hh hn hpq
  simp only [R11.PrimeStep.lower, ite_eq_right hpq] at u v ⊢
  split_ifs at * <;> linear_combination u - v

theorem Good.smul (u : Good q F) (c : ℂ) : Good q (fun h n ↦ c * F h n) := by
  intro p h n hp hh hn hpq
  specialize u p h n hp hh hn hpq
  simp only [R11.PrimeStep.lower, ite_eq_right hpq] at u ⊢
  split_ifs at * <;> linear_combination c * u

theorem Good.zero : Good q (fun _ _ ↦ 0) := by
  intro p h n hp hh hn hpq
  simp [R11.PrimeStep.lower]

theorem Good.sum {ι : Type*} (s : Finset ι) (A : ι → ℕ → ℕ → ℂ)
    (u : ∀ i ∈ s, Good q (A i)) : Good q (fun h n ↦ ∑ i ∈ s, A i h n) := by
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (Good.zero (q := q))
  | @insert i s hi ih =>
    have vi := u i (Finset.mem_insert_self i s)
    have vs := ih (fun j hj ↦ u j (Finset.mem_insert_of_mem hj))
    simpa only [Finset.sum_insert hi] using vi.add vs

#print axioms Good.of_recurs
#print axioms Good.first
#print axioms Good.add
#print axioms Good.sub
#print axioms Good.smul
#print axioms Good.zero
#print axioms Good.sum
end K13
end R14
end GoldbachBelowTwo.Hydra051.Independent
