import Article169.V05
import Article169.V06

/-! A signed density main term and a uniform endpoint bound for quadratic plans. -/

noncomputable section
namespace Article169.X05
open Finset OffDiagonal Quadratic
open scoped Classical

variable {N r : ℕ}

/-- A prime dividing N contributes only the class zero. -/
def density (N : ℕ) (u : Finset ℕ) : ℝ :=
  ∏ p ∈ u, (if p ∣ N then (1 : ℝ) else 2) / p

/-- Each prime common to the two supports occurs only once. -/
def main (N : ℕ) (v : Plan r) : ℝ :=
  ((N / r - r : ℕ) : ℝ) *
    ∑ s ∈ v.family, ∑ t ∈ v.family, v.weight s * v.weight t * density N (s ∪ t)

def endpoint (v : Plan r) : ℝ :=
  (∑ s ∈ v.family, |v.weight s| * 2 ^ s.card) ^ 2

/-- Charge one endpoint error per occupied class of the full period. -/
theorem overlap_error (N : ℕ) (hr : r.Prime) {u : Finset ℕ} (hu : u ⊆ primes r) :
    |(overlap N r u : ℝ) - ((N / r - r : ℕ) : ℝ) * density N u| ≤
      ∏ p ∈ u, if p ∣ N then (1 : ℝ) else 2 := by
  have hd : 0 < Sift.modulus u :=
    prod_pos fun p hp => (mem_filter.mp (hu hp)).2.pos
  have h := V05.hit_Ioc_error N r (t := u) hd
    (fun _ hp => dvd_prod_of_mem (fun p => p) hp) r (N / r)
  have cast : ((∏ p ∈ u, if p ∣ N then 1 else 2 : ℕ) : ℝ) =
      ∏ p ∈ u, if p ∣ N then (1 : ℝ) else 2 := by
    rw [Nat.cast_prod]
    exact prod_congr rfl fun p _ => by split <;> norm_num
  rw [V06.card_hit_of_subset N hr hu, cast, Sift.modulus, Nat.cast_prod, mul_div_assoc] at h
  rw [overlap, density, prod_div_distrib]
  exact h

/-- The error separates even for intersecting supports and signed coefficients. -/
theorem cross_error (hr : r ∈ outer N) (v : Plan r) {s t : Finset ℕ}
    (hs : s ∈ v.family) (ht : t ∈ v.family) :
    |v.weight s * v.weight t * (overlap N r (s ∪ t) : ℝ) -
      ((N / r - r : ℕ) : ℝ) * (v.weight s * v.weight t * density N (s ∪ t))| ≤
      |v.weight s| * 2 ^ s.card * (|v.weight t| * 2 ^ t.card) := by
  have hp : r.Prime := (mem_filter.mp (mem_filter.mp hr).1).2
  have h := overlap_error N hp (union_subset (v.allowed s hs) (v.allowed t ht))
  have hpow : (∏ p ∈ s ∪ t, if p ∣ N then (1 : ℝ) else 2) ≤
      (2 : ℝ) ^ s.card * 2 ^ t.card := by
    calc
      _ ≤ ∏ _ ∈ s ∪ t, (2 : ℝ) := by
        apply prod_le_prod₀ <;> intro p _ <;> split <;> norm_num
      _ = (2 : ℝ) ^ (s ∪ t).card := prod_const _
      _ ≤ _ := by
        rw [← pow_add]
        exact pow_le_pow_right₀ (by norm_num) (card_union_le s t)
  rw [mul_left_comm _ (v.weight s * v.weight t), ← mul_sub, abs_mul, abs_mul,
    mul_mul_mul_comm (|v.weight s|) (2 ^ s.card)]
  exact mul_le_mul_of_nonneg_left (h.trans hpow) (by positivity)

/-- Summing the errors over all ordered pairs gives a single square. -/
theorem form_error (hr : r ∈ outer N) (v : Plan r) :
    |form N r v.family v.weight - main N v| ≤ endpoint v := by
  rw [form, main, endpoint, sq, sum_mul_sum]
  simp only [mul_sum, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun s hs => ?_)
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun _ ht => cross_error hr v hs ht)

theorem form_le (hr : r ∈ outer N) (v : Plan r) :
    form N r v.family v.weight ≤ main N v + endpoint v :=
  sub_le_iff_le_add'.mp (le_of_abs_le (form_error hr v))

theorem row_bound (hr : r ∈ outer N) (v : Plan r) :
    ((Q16.Q N r).card : ℝ) ≤ main N v + endpoint v + 1 :=
  (Quadratic.row_bound hr v).trans (add_le_add (form_le hr v) le_rfl)

theorem total_le (N : ℕ) (v : ∀ r, Plan r) :
    Quadratic.total N v ≤ ∑ r ∈ U15.rows N, (main N (v r) + endpoint (v r)) :=
  sum_le_sum fun r hr => form_le (mem_filter.mp hr).1 (v r)

/-- The extra unit per row is absorbed as in the quadratic upper bound. -/
theorem upper (hn : threshold ≤ N) (v : ∀ r, Plan r) :
    (count N : ℝ) ≤ (∑ r ∈ U15.rows N, (main N (v r) + endpoint (v r))) + H N / 10^100 :=
  (Quadratic.upper hn v).trans (add_le_add (total_le N v) le_rfl)

theorem upper_of_price (hn : threshold ≤ N) (v : ∀ r, Plan r) {e : ℝ}
    (h : (∑ r ∈ U15.rows N, (main N (v r) + endpoint (v r))) + H N / 10^100 ≤
      (Pricing.adjusted * Real.log (500000/349999) + e) * H N) : Pricing.Upper N e :=
  (upper hn v).trans h

end Article169.X05
