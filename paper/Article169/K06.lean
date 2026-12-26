import Article169.Selberg

/-! Selberg's quadratic test at slope one on arbitrary intervals. -/

set_option autoImplicit false
open scoped Classical
namespace Article169.K06
open Finset Quadratic Y05 Y15

variable {N D : ℕ}

/-- Expand the square before counting simultaneous hits on the given set. -/
private theorem gram (N : ℕ) (I : Finset ℕ) (T : Finset (Finset ℕ)) (f : Finset ℕ → ℝ) :
    (∑ p ∈ I, test N 1 p T f ^ 2) =
      ∑ s ∈ T, ∑ t ∈ T, f s * f t * ((I.filter fun p => hit N 1 p (s ∪ t)).card : ℝ) := by
  simp only [test, sq, sum_mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  rw [← sum_boole, mul_sum]
  refine sum_congr rfl fun p _ => ?_
  have e : hit N 1 p (s ∪ t) ↔ hit N 1 p s ∧ hit N 1 p t := by
    simp only [hit, mem_union, or_imp, forall_and]
  by_cases hs : hit N 1 p s <;> by_cases ht : hit N 1 p t <;> simp [e, hs, ht]

/-- At slope one all primes are coprime to the slope, regardless of the sieve cutoff. -/
theorem hit_error (N l b : ℕ) {u : Finset ℕ} (hp : ∀ p ∈ u, Nat.Prime p) :
    |(((Ioc l b).filter fun p => hit N 1 p u).card : ℝ) -
      ((b - l : ℕ) : ℝ) * X05.density N u| ≤ (2 : ℝ) ^ u.card := by
  have hd : 0 < Sift.modulus u := prod_pos fun p h => (hp p h).pos
  have h := V05.hit_Ioc_error N 1 (t := u) hd
    (fun _ h => dvd_prod_of_mem (fun p => p) h) l b
  have h1 : ∀ p ∈ u, ¬ p ∣ 1 :=
    fun p h hd => (hp p h).ne_one (Nat.eq_one_of_dvd_one hd)
  have cast : ((∏ p ∈ u, if p ∣ N then 1 else 2 : ℕ) : ℝ) =
      ∏ p ∈ u, if p ∣ N then (1 : ℝ) else 2 := by
    rw [Nat.cast_prod]
    exact prod_congr rfl fun p _ => by split <;> norm_num
  rw [V06.card_hit N hp h1, cast, Sift.modulus, Nat.cast_prod, mul_div_assoc] at h
  rw [X05.density, prod_div_distrib]
  refine h.trans ?_
  rw [← prod_const]
  apply prod_le_prod₀ <;> intro p _ <;> split <;> norm_num

/-- The density sum is independent of the interval length, including at zero length. -/
theorem exact_density (he : Even N) (hD : 1 ≤ D) (z : ℕ) :
    (∑ s ∈ family z D, ∑ t ∈ family z D,
      Selberg.weight N z D s * Selberg.weight N z D t * X05.density N (s ∪ t)) =
      1 / Selberg.G N z D := by
  have hg := Selberg.G_pos he hD z
  have hx (u : Finset ℕ) (hu : u ∈ family z D) :
      (∑ s ∈ family z D, if u ⊆ s then Selberg.weight N z D s * rho (a N) s else 0) =
        (-1 : ℝ) ^ u.card * g (a N) u / Selberg.G N z D := by
    refine Eq.trans ?_ (Y06.invert (g (a N)) (downward z D) hu)
    refine sum_congr rfl fun s hs => ?_
    have hp : 0 < rho (a N) s := prod_pos fun p h => (a_bounds he z D s hs p h).1
    rw [Selberg.weight, div_mul_cancel₀ _ hp.ne']
  change (∑ s ∈ family z D, ∑ t ∈ family z D,
    Selberg.weight N z D s * Selberg.weight N z D t * rho (a N) (s ∪ t)) = _
  rw [diagonal _ _ _ (downward z D) (a_bounds he z D)]
  calc
    _ = ∑ u ∈ family z D, g (a N) u / Selberg.G N z D ^ 2 := by
      refine sum_congr rfl fun u hu => ?_
      rw [hx u hu, div_pow, mul_pow, ← pow_mul, Nat.mul_comm, pow_mul]
      have hp := g_pos (a_bounds he z D u hu)
      norm_num
      field_simp
    _ = _ := by
      rw [← sum_div]
      change Selberg.G N z D / Selberg.G N z D ^ 2 = _
      field_simp

/-- The endpoint cost on any interval is bounded by the squared weighted norm. -/
theorem test_Ioc_error (he : Even N) (hD : 1 ≤ D) (z l b : ℕ) :
    |(∑ p ∈ Ioc l b, test N 1 p (family z D) (Selberg.weight N z D) ^ 2) -
      ((b - l : ℕ) : ℝ) / Selberg.G N z D| ≤ Selberg.norm N D z ^ 2 := by
  rw [gram, ← mul_one_div, ← exact_density he hD z, Selberg.norm, sq, sum_mul_sum]
  simp only [mul_sum, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun s hs => ?_)
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun t ht => ?_)
  have hu : s ∪ t ⊆ primes z := union_subset (allowed hs) (allowed ht)
  have h := hit_error N l b (u := s ∪ t) (fun _ hp => (mem_filter.mp (hu hp)).2)
  have hpow : (2 : ℝ) ^ (s ∪ t).card ≤ 2 ^ s.card * 2 ^ t.card := by
    rw [← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (card_union_le s t)
  rw [mul_left_comm _ (Selberg.weight N z D s * Selberg.weight N z D t),
    ← mul_sub, abs_mul, abs_mul, mul_mul_mul_comm (|Selberg.weight N z D s|) (2 ^ s.card)]
  exact mul_le_mul_of_nonneg_left (h.trans hpow) (by positivity)

/-- The slope-one test on the full interval with arbitrary sieve cutoff. -/
theorem test_le (he : Even N) (hD : 1 ≤ D) (z : ℕ) :
    (∑ p ∈ Ioc 0 N, Quadratic.test N 1 p (Y15.family z D) (Selberg.weight N z D) ^ 2) ≤
      (N : ℝ) / Selberg.G N z D + Selberg.norm N D z ^ 2 := by
  simpa only [Nat.sub_zero] using
    sub_le_iff_le_add'.mp (le_of_abs_le (test_Ioc_error he hD z 0 N))

end Article169.K06
