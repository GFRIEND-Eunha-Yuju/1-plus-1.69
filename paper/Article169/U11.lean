import Article169.Joint

/-! Finite second moments over all residue classes, with signed real weights. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace Article169.U11
open Finset Sift

def classSum (s : Finset ℕ) (w : ℕ → ℝ) (d a : ℕ) : ℝ :=
  ∑ p ∈ s, if p % d = a then w p else 0

/-- Ordered congruent pairs, including the diagonal. -/
def collisions (s : Finset ℕ) (w : ℕ → ℝ) (d : ℕ) : ℝ :=
  ∑ p ∈ s, w p * ∑ q ∈ s, if q ≡ p [MOD d] then w q else 0

variable (s : Finset ℕ) (w : ℕ → ℝ) {d : ℕ}

theorem sum_classSum_mul (hd : 0 < d) (f : ℕ → ℝ) :
    ∑ a ∈ range d, classSum s w d a * f a = ∑ p ∈ s, w p * f (p % d) := by
  simp only [classSum, sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  refine sum_congr rfl fun p _ => ?_
  rw [sum_ite_eq, ite_eq_left (mem_range.mpr (Nat.mod_lt p hd))]

theorem sum_classSum (hd : 0 < d) :
    ∑ a ∈ range d, classSum s w d a = ∑ p ∈ s, w p := by
  simpa only [mul_one] using sum_classSum_mul s w hd (fun _ => 1)

theorem classSum_mod (d b : ℕ) :
    classSum s w d (b % d) = ∑ p ∈ s, if p ≡ b [MOD d] then w p else 0 := by
  unfold classSum
  refine sum_congr rfl fun p _ => ?_
  by_cases h : p ≡ b [MOD d]
  · rw [ite_eq_left h, ite_eq_left (show p % d = b % d from h)]
  · rw [ite_eq_right h, ite_eq_right (show p % d ≠ b % d from h)]

theorem sum_classSum_sq (hd : 0 < d) :
    ∑ a ∈ range d, classSum s w d a ^ 2 = collisions s w d := by
  simp only [sq]
  rw [sum_classSum_mul s w hd (classSum s w d)]
  simp only [classSum_mod, collisions]

/-- Exact variance about the full-class mean. No primality or sign restriction. -/
theorem variance_eq (hd : 0 < d) :
    ∑ a ∈ range d, (classSum s w d a - (∑ p ∈ s, w p) / d) ^ 2 =
      collisions s w d - (∑ p ∈ s, w p) ^ 2 / d := by
  have hd' : (d : ℝ) ≠ 0 := by positivity
  simp only [sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum,
    sum_classSum_sq s w hd, sum_classSum s w hd, sum_const, card_range, nsmul_eq_mul]
  field_simp
  ring

theorem ap_sq_le (N : ℕ) (hd : 0 < d) :
    (ap N w d - (∑ p ∈ pool N, w p) / d) ^ 2 ≤
      collisions (pool N) w d - (∑ p ∈ pool N, w p) ^ 2 / d := by
  rw [← variance_eq (pool N) w hd]
  rw [ap, ← classSum_mod (pool N) w d N]
  exact single_le_sum (f := fun a => (classSum (pool N) w d a -
    (∑ p ∈ pool N, w p) / d) ^ 2) (fun _ _ => sq_nonneg _) (mem_range.mpr (Nat.mod_lt N hd))

/-- A finite family of positive moduli, with no distribution hypothesis. -/
theorem sum_ap_sq_le (N : ℕ) (ds : Finset ℕ) (hds : ∀ d ∈ ds, 0 < d) :
    ∑ d ∈ ds, (ap N w d - (∑ p ∈ pool N, w p) / d) ^ 2 ≤
      ∑ d ∈ ds, (collisions (pool N) w d - (∑ p ∈ pool N, w p) ^ 2 / d) :=
  sum_le_sum fun d hd => ap_sq_le w N (hds d hd)

/-- Signed correction from the full-class mean to the sieve main term. -/
def shift (N : ℕ) (s : Finset ℕ) (w : ℕ → ℝ) (M : ℝ) : ℝ :=
  ∑ t ∈ s.powerset, (-1 : ℝ) ^ t.card *
    ((∑ p ∈ pool N, w p) / modulus t - M / Nat.totient (modulus t))

def errorBound (N : ℕ) (s : Finset ℕ) (w : ℕ → ℝ) : ℝ :=
  ∑ t ∈ s.powerset, Real.sqrt
    (collisions (pool N) w (modulus t) - (∑ p ∈ pool N, w p) ^ 2 / modulus t)

theorem remainder_sub_shift_le (N : ℕ) (M : ℝ) (hs : ∀ q ∈ s, q.Prime) :
    |remainder N s w M - shift N s w M| ≤ errorBound N s w := by
  rw [remainder, shift, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun t ht => ?_)
  have hd : 0 < modulus t :=
    prod_pos fun q hq => (hs q (mem_powerset.mp ht hq)).pos
  rw [← mul_sub, sub_sub_sub_cancel_right, abs_mul, abs_pow, abs_neg, abs_one,
    one_pow, one_mul]
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  exact ap_sq_le w N hd

/-- Sufficient finite inequality for the combined weight. The error still needs estimation. -/
theorem pooled_of_bound (N : ℕ) (er M : ℝ)
    (h : (R - 18 * er) * H N ≤ M * Q11.density (small N ordinary) +
      shift N (small N ordinary) (Joint.combined N) M -
      errorBound N (small N ordinary) (Joint.combined N)) :
    Joint.Pooled N er := by
  rw [Joint.pooled_iff N er M]
  have hb := (abs_le.mp (remainder_sub_shift_le (small N ordinary) (Joint.combined N)
    N M (is_prime N ordinary))).1
  linarith only [h, hb]

end Article169.U11
