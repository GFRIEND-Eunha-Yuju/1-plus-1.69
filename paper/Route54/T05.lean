import Route53.Ideal53
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open scoped Classical
namespace Article169.T05
open Finset Sift Core53 Kernel53 Mertens52 GoldbachBelowTwo.Sieve
  GoldbachBelowTwo.Sieve.Linear GoldbachBelowTwo.Lower170
  GoldbachBelowTwo.Lower170.Decomp GoldbachBelowTwo.Lower170.Wire

attribute [local irreducible] Mertens52.start

variable {N q d : ℕ} {c D : ℝ} {up : Bool} {P : Finset ℕ}

theorem upper_abs (hp : ∀ p ∈ P, p.Prime) (w q : ℕ) (D : ℝ) :
    |lamPreUpperGen w P D q| ≤ 1 :=
  riLam_abs_le_one (primeSplit_filter hp w) q

theorem lower_abs (hp : ∀ p ∈ P, p.Prime) (w q : ℕ) (z D : ℝ) :
    |lamPreLowerGen w z P D q| ≤ 1 := by
  unfold lamPreLowerGen
  split
  · exact riLam_abs_le_one (primeSplit_filter hp w) q
  · simp

theorem coeff_abs (up : Bool) (N : ℕ) (c D : ℝ) (q : ℕ) :
    |coeff up N c D q| ≤ 1 := by
  unfold coeff
  split
  · exact upper_abs (is_prime N c) _ _ _
  · exact lower_abs (is_prime N c) _ _ _ _

theorem coeff_support (hq : coeff up N c D q ≠ 0) :
    q ∈ (modulus (small N c)).divisors ∧ Squarefree q ∧ 0 < q ∧ Nat.Coprime q N := by
  have hp := is_prime N c
  have hm : q ∈ (modulus (small N c)).divisors := by
    unfold coeff lamPreUpperGen lamPreLowerGen at hq
    split_ifs at hq
    · exact riLam_split_mem_divisors hp (filter_union_split start) hq
    · exact riLam_split_mem_divisors hp (filter_union_split start) hq
    · exact (hq rfl).elim
  have hs := Nat.squarefree_prod_primeFactors (modulus (small N c))
  rw [show (modulus (small N c)).primeFactors = small N c from Nat.primeFactors_prod hp] at hs
  have hd := (Nat.mem_divisors.mp hm).1
  have hc : Nat.Coprime N (modulus (small N c)) :=
    Nat.coprime_prod_right_iff.mpr fun p h =>
      ((hp p h).coprime_iff_not_dvd.mpr (mem_filter.mp h).2.2).symm
  exact ⟨hm, hs.squarefree_of_dvd hd, Nat.pos_of_mem_divisors hm,
    (Nat.Coprime.of_dvd_right hd hc).symm⟩

def cap (N : ℕ) (c D : ℝ) : ℝ :=
  (∏ p ∈ (small N c).filter (· < start), (p : ℝ)) * level N c D

theorem coeff_level (hn : threshold ≤ N) (hc : 0 < c) (hq : coeff up N c D q ≠ 0) :
    (q : ℝ) < cap N c D := by
  have hm := (coeff_support hq).1
  have hs := primeSplit_filter (is_prime N c) start
  have hu := filter_union_split (P := small N c) start
  have hz : z N c ≤ level N c D := le_max_left _ _
  have hl := ((S10.z_gt_one_iff hn).mpr hc).trans_le hz
  unfold coeff lamPreUpperGen lamPreLowerGen at hq
  split_ifs at hq
  · exact (upperWeights_riLam_split hs hu hl).level q hm hq
  · exact (lowerWeights_riLam_split hs hu hl
      (fun _ h => (S10.small_lt_z hn (mem_filter.mp h).1).trans_le hz)).level q hm hq
  · exact (hq rfl).elim

/-- The term at one cancels for every input. -/
def active (up : Bool) (N : ℕ) (c D : ℝ) :=
  (modulus (small N c)).divisors.filter fun q => coeff up N c D q ≠ 0 ∧ q ≠ 1

theorem tail_le (up : Bool) (N d : ℕ) (c D : ℝ) (x : Data) :
    |Kernel53.tail (small N c) d (coeff up N c D) x| ≤
      (∑ q ∈ active up N c D, |x (Nat.lcm d q)|) +
        (∑ q ∈ active up N c D, 1 / (q.totient : ℝ)) * |x d| := by
  unfold Kernel53.tail
  rw [sum_mul, ← sum_add_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans (le_of_eq (sum_subset
    (show active up N c D ⊆ (modulus (small N c)).divisors from filter_subset _ _) ?_).symm) ?_
  · intro q hq hmiss
    by_cases he : coeff up N c D q = 0
    · simp [he]
    · have h1 : q = 1 := by
        by_contra hne
        exact hmiss (mem_filter.mpr ⟨hq, he, hne⟩)
      subst q
      simp [S09.gMul_gShift squarefree_one]
  · refine sum_le_sum fun q hq => ?_
    have hs := (coeff_support (mem_filter.mp hq).2.1).2.1
    rw [abs_mul, S09.gMul_gShift hs]
    refine (mul_le_of_le_one_left (abs_nonneg _) (coeff_abs _ _ _ _ _)).trans ?_
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 / (q.totient : ℝ))]

theorem tail_lcm_le (hd : 0 < d) (hs : Ideal53.separated N d c)
    (up : Bool) (D : ℝ) (x : Data) :
    |Kernel53.tail (small N c) d (coeff up N c D) x| ≤
      (∑ m ∈ (active up N c D).image (Nat.lcm d), |x m|) +
        (∑ q ∈ active up N c D, 1 / (q.totient : ℝ)) * |x d| := by
  have hc : Nat.Coprime d (modulus (small N c)) := Nat.coprime_prod_right_iff.mpr hs
  have he (q) (hq : q ∈ active up N c D) : Nat.lcm d q = d * q :=
    (Nat.Coprime.of_dvd_right (Nat.mem_divisors.mp (mem_filter.mp hq).1).1 hc).lcm_eq_mul
  rw [sum_image]
  · exact tail_le _ _ _ _ _ _
  · intro a ha b hb h
    rw [he a ha, he b hb] at h
    exact Nat.eq_of_mul_eq_mul_left hd h

theorem lcm_lt (hn : threshold ≤ N) (hc : 0 < c) (hd : 0 < d)
    (hq : q ∈ active up N c D) :
    (Nat.lcm d q : ℝ) < (d : ℝ) * cap N c D := by
  have hw := (mem_filter.mp hq).2.1
  have hm := Nat.lcm_le_mul hd (coeff_support hw).2.2.1
  exact lt_of_le_of_lt (by exact_mod_cast hm : (Nat.lcm d q : ℝ) ≤ (d : ℝ) * q)
    (mul_lt_mul_of_pos_left (coeff_level hn hc hw) (by exact_mod_cast hd))

/-- The test on observed data compared with the reciprocal-totient model. -/
theorem test_error (hd : 0 < d) (hs : Ideal53.separated N d c)
    (up : Bool) (D X : ℝ) (x : Data) :
    |test up N d c D x - Ideal53.price up N d c D X| ≤
      (∑ m ∈ (active up N c D).image (Nat.lcm d), |x m - X / m.totient|) +
        (|Q11.density (small N c) * Kernel53.factor up N c D| +
          ∑ q ∈ active up N c D, 1 / (q.totient : ℝ)) * |x d - X / d.totient| := by
  rw [← Ideal53.value hs, ← test_sub, test]
  refine (abs_add_le _ _).trans ((add_le_add le_rfl
    (tail_lcm_le hd hs up D (x - Ideal53.ideal X))).trans ?_)
  rw [abs_mul]
  simp only [Pi.sub_apply, Ideal53.ideal]
  exact le_of_eq (by ring)

end Article169.T05
