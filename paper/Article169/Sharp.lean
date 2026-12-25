import Article169.Principal

/-! Improve the squarefree factor using the small odd primes. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open scoped Classical
namespace Article169.Moment
open Sift Finset Real

private def front : List ℕ :=
  [3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101]
def c (n : ℕ) : ℝ := 1 - 1/(n:ℝ)^2

theorem front_bound (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime ∧ 2 < p ∧ p ≤ 101) :
    81195/100000 < ∏ p ∈ s, c p := by
  have e : (range 102).filter (fun n => 2 < n ∧ n.Prime) = front.toFinset := by
    decide +kernel
  have b : (81195:ℝ)/100000 < ∏ p ∈ front.toFinset, c p := by
    rw [List.prod_toFinset c (show front.Nodup by decide)]
    norm_num [front, List.prod_cons,c]
  rw [← e] at b
  refine b.trans_le (prod_le_prod_of_subset_of_le_one₀ ?_ ?_ ?_)
  · intro p hp
    obtain ⟨h1,h2,h3⟩ := hs p hp
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),h2,h1⟩
  · intro p hp
    exact sub_nonneg.mpr (div_le_self zero_le_one
      (one_le_pow₀ (by exact_mod_cast (mem_filter.mp hp).2.2.one_le)))
  · intro p _ _
    exact sub_le_self _ (by positivity)

theorem correction_lower (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime ∧ 2 < p) :
    8039/10000 ≤ mass s * ∏ p ∈ s, (1 - 1/(p:ℝ)) := by
  rw [mass,← prod_mul_distrib]
  have eq : (∏ p ∈ s, (1 + 1/(p:ℝ))*(1 - 1/(p:ℝ))) = ∏ p ∈ s, c p := by
    refine prod_congr rfl (fun p _ => ?_)
    unfold c
    ring
  rw [eq,← prod_filter_mul_prod_filter_not s (fun p => p ≤ 101)]
  have b := front_bound (s.filter fun p => p ≤ 101) fun p h =>
    ⟨(hs p (mem_filter.mp h).1).1,(hs p (mem_filter.mp h).1).2,(mem_filter.mp h).2⟩
  have t := P11.telescoping (s.filter fun p => ¬ p ≤ 101)
    (fun p h => Nat.lt_of_not_ge (mem_filter.mp h).2)
  refine le_trans (by norm_num : (8039:ℝ)/10000 ≤ (81195/100000)*(100/101))
    (mul_le_mul b.le (t.trans ?_) (by norm_num) (by linarith))
  apply prod_le_prod₀
  · intro p h
    have hp : (2:ℝ) < p := by exact_mod_cast (hs p (mem_filter.mp h).1).2
    exact sub_nonneg.mpr (div_le_self zero_le_one (one_le_pow₀ (by linarith)))
  · intro p h
    have hp : (2:ℝ) < p := by exact_mod_cast (hs p (mem_filter.mp h).1).2
    have hp0 : (0:ℝ) < p-1 := by linarith
    exact sub_le_sub_left (div_le_div_of_nonneg_left zero_le_one (by positivity)
      (pow_le_pow_left₀ hp0.le (by linarith) 2)) _

theorem normalize_sharp {N : ℕ} (he : Even N) :
    (8039:ℝ)/10000 * CN N ≤ mass (whole N) * Q11.density (small N ordinary) := by
  have h := spec he
  have h2 : ∀ p ∈ whole N, 2 < p := fun p hp => (h p hp).2
  have hc := finite_ge_c2 _ h
  have hc0 := P13.c2
  have hm : 0 ≤ mass (whole N) := by unfold mass; positivity
  have hp : 0 ≤ ∏ p ∈ whole N, (1 - 1/(p:ℝ)) :=
    prod_nonneg (fun p hv => sub_nonneg.mpr (div_le_self zero_le_one
      (by exact_mod_cast (h p hv).1.one_le)))
  rw [corrected,U02.density_factorization _ h2,CN,← mul_assoc,← mul_assoc]
  apply mul_le_mul_of_nonneg_right
  · rw [mul_left_comm, mul_comm _ C2]
    exact mul_le_mul hc (correction_lower _ h) (by norm_num) (by linarith)
  · refine prod_nonneg fun p hv => ?_
    have h3 : (2:ℝ) < p := by exact_mod_cast (mem_filter.mp hv).2
    exact div_nonneg (by linarith) (by linarith)

theorem sharp_density {N : ℕ} (hn : threshold ≤ N) (he : Even N) :
    (9236:ℝ)/1000 * CN N / log N ≤ Q11.density (small N ordinary) := by
  have hl : 0 < log N := by linarith only [Sector.at_tower hn]
  have hd := positive_density he ordinary
  rw [div_le_iff₀ hl]
  have h : (9236:ℝ)/1000 * ((100/1149:ℝ)*log N + 6) ≤ (8039:ℝ)/10000 * log N := by
    linarith only [Sector.at_tower hn]
  have h₁ := normalize_sharp he
  have h₂ := mul_le_mul_of_nonneg_right (mass_bound hn he) hd.le
  have h₃ := mul_le_mul_of_nonneg_right h hd.le
  linarith only [h₁,h₂,h₃]

theorem main_bound {N : ℕ} (hn : threshold ≤ N) (he : Even N) :
    (11523:ℝ)/100 * H N < principal N := by
  have hl : 0 < log N := by linarith only [Sector.at_tower hn]
  have hp := P13.hpos (above hn)
  have hd := positive_density he ordinary
  obtain ⟨hz,hpool⟩ := U05.pool_lower_log_two hn
  have h₁ := mul_le_mul_of_nonneg_left (sharp_density hn he) hz.le
  have h₂ := mul_lt_mul_of_pos_right hpool hd
  have h₃ := mul_lt_mul_of_pos_right Real.log_two_gt_d9 hp
  have hid : log 2 * N / log N * (9236/1000 * CN N / log N) =
      9236/1000 * (log 2 * H N) := by unfold H; ring
  unfold principal
  linarith only [h₁,h₂,h₃,hid,hp]

end Article169.Moment
