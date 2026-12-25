import Article169.Deficit
import Article169.U03
import Article169.U08
import Article169.U10
import Article169.U11
import Article169.U12

/-! Signed progressions with support selected by a product cutoff.
The two cutoffs may be chosen independently. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
open scoped Classical
namespace Article169.Stops
open Sift Finset Joint Moment

def terms (N b : ℕ) (d : ℕ → ℕ) :=
  U08.trie b (fun k m => d k ≤ m) (small N ordinary).toList ∅

def value (N b : ℕ) (d : ℕ → ℕ) (w : ℕ → ℝ) :=
  ∑ t ∈ terms N b d, (-1:ℝ)^t.card * ap N w (modulus t)

theorem value_eq (N b : ℕ) (d : ℕ → ℕ) (w : ℕ → ℝ) :
    value N b d w = ∑ p ∈ pool N,
      U08.sieve b (fun k m => d k ≤ m) (small N ordinary).toList (N-p) * w p := by
  unfold U08.sieve
  simp_rw [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  rw [ap,mul_sum]
  refine sum_congr rfl fun p hp => ?_
  have hl := mem_range.mp (mem_filter.mp (mem_filter.mp hp).1).1
  simp only [Q10.dvd_sub_iff_modEq hl.le]
  split <;> simp

def bound (N : ℕ) (a b : ℕ → ℕ) :=
  value N 1 a (fun p => max (combined N p) 0) -
  value N 0 b (fun p => max (-(combined N p)) 0)

theorem lower (N : ℕ) (a b : ℕ → ℕ) :
    bound N a b ≤ principal N - deficit N := by
  rw [bound,value_eq,value_eq,← split_sum,expand _ _ _ (is_prime N ordinary),
    ← sum_sub_distrib]
  refine sum_le_sum fun p hp => ?_
  have h₁ := (U08.product_bounds _ (is_prime N ordinary) a (N-p)).1
  have h₂ := (U08.product_bounds _ (is_prime N ordinary) b (N-p)).2
  refine le_trans (sub_le_sub (mul_le_mul_of_nonneg_right h₁ (le_max_right _ _))
    (mul_le_mul_of_nonneg_right h₂ (le_max_right _ _))) ?_
  rw [← mul_sub]
  exact le_of_eq (congrArg _ (by grind : max (combined N p) 0 - max (-(combined N p)) 0 =
    combined N p))

theorem pooled {N : ℕ} {a b : ℕ → ℕ} {er : ℝ} (h : (R-18*er)*H N ≤ bound N a b) :
    Pooled N er := by
  refine ⟨depth N, ?_⟩
  rw [depth_eq]
  exact h.trans (lower N a b)

end Article169.Stops
