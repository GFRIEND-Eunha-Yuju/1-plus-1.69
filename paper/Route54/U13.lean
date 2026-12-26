import Route54.T13
import Route54.T11

/-! The first band has its least signed value at exactly two distinct hits.
Completing the square on the integers keeps the ledger rounding error explicit. -/

noncomputable section
set_option autoImplicit false
open scoped Classical
namespace Article169.Ux13
open Finset Tables Sift Book52 V20 T13

variable {N : ℕ}

/-- Squared deviations from two among complements lost at the switch. -/
def spread (N : ℕ) : ℝ :=
  ∑ p ∈ survivors N, if hits N p = 0 then 0 else ((hits N p : ℝ) - 2)^2

def gain (n : ℕ) : ℝ :=
  if n = 0 then 0 else
    3.1698112 * ((n:ℝ) - 2)^2 + 0.0000001 * ((n:ℝ) - 2) * ((n:ℝ) - 3)

private theorem choose_two (n : ℕ) :
    (n.choose 2 : ℝ) = (n:ℝ) * (n - 1 : ℝ) / 2 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right, Nat.cast_add, ih, Nat.cast_succ]
    ring

theorem score_eq (n : ℕ) :
    -9.509434 * (n:ℝ) + 6.3396226 * (n.choose 2 : ℝ) =
      gain n - 12.6792454 * (if n = 0 then 0 else 1) := by
  rw [choose_two, gain]
  split
  · subst n
    norm_num
  · ring

/-- The coefficient is attained at three hits. The residual vanishes at two. -/
theorem gain_lower (n : ℕ) :
    3.1698112 * (if n = 0 then 0 else ((n:ℝ) - 2)^2) ≤ gain n := by
  unfold gain
  split
  · simp
  · rw [mul_assoc 0.0000001]
    apply le_add_of_nonneg_right
    apply mul_nonneg (by norm_num)
    rcases le_or_gt n 2 with h|h
    · have hn : (n:ℝ) ≤ 2 := by exact_mod_cast h
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    · have hn : (3:ℝ) ≤ n := by exact_mod_cast (show 3 ≤ n by omega)
      exact mul_nonneg (by linarith) (by linarith)

theorem sharp : gain 2 = 0 ∧ gain 3 = 3.1698112 := by norm_num [gain]

theorem spread_nonneg (N : ℕ) : 0 ≤ spread N := by
  refine sum_nonneg fun p _ => ?_
  split <;> positivity

/-- The event loss is charged only once, irrespective of multiplicity. -/
theorem block_eq (N : ℕ) :
    block N = 12.6792454 * sift N shifted - 0.0000001 * sift N ordinary +
      ∑ p ∈ survivors N, gain (hits N p) := by
  have e : sift N ordinary - sift N shifted =
      ∑ p ∈ survivors N, if hits N p = 0 then (0:ℝ) else 1 := by
    rw [sift, sift, J13a.loss_card, ← sum_boole]
    refine sum_congr rfl fun p _ => ?_
    by_cases h : 0 ∈ marks N (N-p)
    · simp [hits, h, (List.count_pos_iff.mpr h).ne']
    · simp [hits, h, List.count_eq_zero.mpr h]
  have h := sum_congr (s₁ := survivors N) rfl fun p _ => score_eq (hits N p)
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_sub_distrib, ← mul_sum, ← e] at h
  rw [block, selected_total, firstMoment, secondMoment, h]
  ring

theorem block_lower (N : ℕ) :
    12.6792454 * sift N shifted - 0.0000001 * sift N ordinary +
      3.1698112 * spread N ≤ block N := by
  rw [block_eq, spread, mul_sum]
  exact add_le_add le_rfl (sum_le_sum fun p _ => gain_lower (hits N p))

/-- Both roots together with the exact singleton and diagonal. -/
def roots (N : ℕ) := block N + 5.3207547 * sift N shifted

def remainder (N : ℕ) := Book52.total (obs N) other / 10^7

/-- The only negative correction is one ten-millionth per lost complement. -/
theorem roots_eq (N : ℕ) :
    roots N = 18 * sift N shifted - 0.0000001 * (sift N ordinary - sift N shifted) +
      ∑ p ∈ survivors N, gain (hits N p) := by
  rw [roots, block_eq]
  ring

theorem signed_lower (N : ℕ) :
    18.0000001 * sift N shifted - 0.0000001 * sift N ordinary +
      3.1698112 * spread N + remainder N ≤
      sumAP N (small N ordinary) (Joint.combined N) := by
  rw [ledger_eq, remainder]
  linarith only [block_lower N]

private theorem ordinary_upper (hn : threshold ≤ N) (he : Even N) :
    sift N ordinary ≤ 97.662 * H N := by
  rw [sift, J11a.rough_eq hn]
  exact Concentration.survivors hn he

/-- No estimate for the first moment is needed. -/
theorem block_of_shifted (hn : threshold ≤ N) (he : Even N)
    (hs : 9.6 * H N ≤ sift N shifted) :
    121.7207460738 * H N + 3.1698112 * spread N ≤ block N := by
  linarith only [block_lower N, ordinary_upper hn he, hs]

theorem roots_of_shifted (hn : threshold ≤ N) (he : Even N)
    (hs : 9.6 * H N ≤ sift N shifted) :
    172.7999911938 * H N + 3.1698112 * spread N ≤ roots N := by
  rw [roots]
  linarith only [block_of_shifted hn he hs, hs]

theorem signed_of_shifted (hn : threshold ≤ N) (he : Even N)
    (hs : 9.6 * H N ≤ sift N shifted) :
    172.7999911938 * H N + 3.1698112 * spread N + remainder N ≤
      sumAP N (small N ordinary) (Joint.combined N) := by
  rw [ledger_eq]
  exact add_le_add (roots_of_shifted hn he hs) le_rfl

/-- The remaining 187 rows may spend the square gain as well. -/
theorem pooled_of_other (hn : threshold ≤ N) (he : Even N) {e : ℝ}
    (hs : 9.6 * H N ≤ sift N shifted)
    (hr : -(78.4535919239 + 18 * e) * H N ≤ remainder N + 3.1698112 * spread N) :
    Joint.Pooled N e := by
  refine ⟨(small N ordinary).card, ?_⟩
  rw [Joint.full_lower]
  refine le_trans ?_ (signed_of_shifted hn he hs)
  have h : R ≤ 94.3463992699 := by norm_num [R]
  linarith only [hr, mul_le_mul_of_nonneg_right h (P13.hpos (above hn)).le]


/-- Cauchy on the lost complements only. The first moment is an observable,
and no a priori upper bound on it is used. -/
theorem spread_cauchy (N : ℕ) :
    (firstMoment N - 2 * (sift N ordinary - sift N shifted))^2 ≤
      (sift N ordinary - sift N shifted) * spread N := by
  let s := (survivors N).filter fun p => 0 ∈ marks N (N-p)
  have hcard : sift N ordinary - sift N shifted = (s.card:ℝ) := J13a.loss_card N
  have hsum : firstMoment N = ∑ p ∈ s, (hits N p : ℝ) := by
    unfold s
    rw [firstMoment, sum_filter]
    refine sum_congr rfl fun p _ => ?_
    split
    · rfl
    · rename_i h
      simp [hits, List.count_eq_zero.mpr h]
  have hsq : spread N = ∑ p ∈ s, ((hits N p : ℝ) - 2)^2 := by
    unfold s
    rw [spread, sum_filter]
    refine sum_congr rfl fun p _ => ?_
    by_cases h : 0 ∈ marks N (N-p)
    · simp [hits, h, (List.count_pos_iff.mpr h).ne']
    · simp [hits, h, List.count_eq_zero.mpr h]
  have hc := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ))
    (fun p => (hits N p : ℝ) - 2)
  rw [hcard, hsum, hsq]
  simpa only [one_mul, one_pow, sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one,
    mul_comm (s.card:ℝ) (2:ℝ)] using hc

theorem spread_bound (N : ℕ) :
    (firstMoment N - 2 * (sift N ordinary - sift N shifted))^2 /
      (sift N ordinary - sift N shifted) ≤ spread N := by
  by_cases h : sift N ordinary - sift N shifted = 0
  · rw [h, div_zero]
    exact spread_nonneg N
  have hn : 0 ≤ sift N ordinary - sift N shifted := by
    rw [sift, sift, J13a.loss_card]
    positivity
  exact (div_le_iff₀' (lt_of_le_of_ne hn (Ne.symm h))).mpr (spread_cauchy N)

/-- A complementary affine estimate, sharp at one and two hits, which
can use a lower bound on the ordinary count without a first moment estimate. -/
theorem diagonal_lower (N : ℕ) :
    3.1698113 * sift N ordinary + 14.8301887 * sift N shifted -
      3.1698114 * secondMoment N ≤ roots N := by
  rw [roots, block, selected_total]
  linarith only [moment_refined N]

open Filter

/-- Use the stronger of the two estimates at the observed diagonal count. -/
theorem eventual_max : ∀ᶠ N : ℕ in atTop, Even N → 9.6 * H N ≤ sift N shifted →
    max (172.7999911938 * H N + 3.1698112 * spread N)
      (175.000958476155 * H N - 3.1698114 * secondMoment N) + remainder N ≤
        sumAP N (small N ordinary) (Joint.combined N) := by
  filter_upwards [T11.rough_eventually, eventually_ge_atTop threshold] with N ho hn he hs
  have h : 10.29435 * H N < sift N ordinary := ho he
  rw [ledger_eq]
  refine add_le_add (show _ ≤ roots N from max_le (roots_of_shifted hn he hs) ?_) le_rfl
  linarith only [diagonal_lower N, h, hs]

end Article169.Ux13
