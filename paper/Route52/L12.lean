import Article169

/-! A lower estimate for the eligible late tariff, with no parity restriction. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
open scoped Classical
namespace Article169.L12
open Finset Real Tables Thin Z13
variable {N p : ℕ} {b : ℝ}

/-- The prime interval with strict upper cutoff and inclusive lower cutoff. -/
def primeBand (N : ℕ) (b : ℝ) := primes (Cut.z N b) \ primes (Cut.low N)

private theorem prefix_sub (hn : threshold ≤ N) (hu : b ≤ 0.2945) :
    primeBand N b ⊆ latePrimes N := by
  have hN : 1 ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by have := above hn; omega)
  have hz : Cut.z N b ≤ highStart N :=
    Nat.ceil_mono (rpow_le_rpow_of_exponent_le hN hu)
  intro q hq
  obtain ⟨h,hl⟩ := mem_sdiff.mp hq
  obtain ⟨hm,hp⟩ := mem_filter.mp h
  exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_range.mpr ((mem_range.mp hm).trans_le hz),hp⟩,hl⟩

private theorem large (hn : threshold ≤ N) (hp : p ∈ latePrimes N) :
    log N ≤ p ∧ (10 : ℝ)^14 ≤ log p := by
  have hlo := (F18.mem_late.mp hp).2.1
  have hN : (1 : ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have h := (le_div_iff₀ (log_pos hN)).mp (I17.late_range hn hp).1
  have hm := Moment.large hn
  rw [mul_comm, ← rpow_def_of_pos (zero_lt_one.trans hN)] at hm
  refine ⟨hm.trans (Nat.ceil_le.mp hlo), ?_⟩
  unfold Sift.ordinary at h
  linarith only [h, Sector.at_tower hn]

/-- Divisors of N removed from any late interval have negligible mass. -/
theorem excluded_le (hn : threshold ≤ N) {s : Finset ℕ} (hs : s ⊆ latePrimes N) :
    (∑ p ∈ s \ F11.eligible N s, a p) ≤ 1/10^13 := by
  let u := s \ F11.eligible N s
  have hlate : ∀ p ∈ u, p ∈ latePrimes N := fun p hp => hs (mem_sdiff.mp hp).1
  have hdiv : u ⊆ N.primeFactors := by
    intro p hp
    obtain ⟨hm,he⟩ := mem_sdiff.mp hp
    have hd : p ∣ N := by_contra fun h => he (mem_filter.mpr ⟨hm,h⟩)
    exact Nat.mem_primeFactors.mpr
      ⟨(F18.mem_late.mp (hs hm)).1,hd,by have := above hn; omega⟩
  have ht := Moment.tail hn u hdiv fun p hp => (large hn (hlate p hp)).1
  rw [le_div_iff₀ (by norm_num), sum_mul]
  refine le_trans (sum_le_sum ?_) ht
  intro p hp
  obtain ⟨hp₁,hp₂⟩ := large hn (hlate p hp)
  have hp₃ : 3 ≤ (p : ℝ) := by linarith only [hp₁, Sector.at_tower hn]
  rw [a, div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by linarith only [hp₃]) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hp₂ (show 0 ≤ (p:ℝ)-1 by linarith only [hp₃]),hp₃]

/-- The product estimate uses the last integer strictly below each real endpoint. -/
private theorem comparison (hn : threshold ≤ N) (hb : Sift.ordinary ≤ b) :
    Q11.density (primeBand N b) * b ≤ Sift.ordinary + 1/10^14 := by
  let l := Cut.low N - 1
  let u := Cut.z N b - 1
  have hN : (1 : ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have hz : 3 ≤ Cut.low N := R51.three_le_z hn (by norm_num [Sift.ordinary])
  have hl : 2 ≤ l := by unfold l; omega
  have hle : Cut.low N ≤ Cut.z N b :=
    Nat.ceil_mono (rpow_le_rpow_of_exponent_le hN.le hb)
  have hlu : l ≤ u := Nat.sub_le_sub_right hle 1
  have hu : 2 ≤ u := hl.trans hlu
  have hlo : log l ≤ Sift.ordinary * log N := by
    rw [← log_rpow (zero_lt_one.trans hN)]
    exact log_le_log (by exact_mod_cast (show 0 < l by omega))
      (Nat.lt_ceil.mp (show l < Cut.low N by unfold l; omega)).le
  have hhi : b * (log N - 100) ≤ log u := by
    have hm := log_le_log
      (by exact_mod_cast (show 0 < Cut.z N b by omega) : (0 : ℝ) < Cut.z N b)
      (show (Cut.z N b : ℝ) ≤ 2*u by
        exact_mod_cast (show Cut.z N b ≤ 2*u by unfold u; omega))
    rw [log_mul (by norm_num) (by exact_mod_cast (show u ≠ 0 by omega))] at hm
    have hb' : 0.01 ≤ b := le_trans (by norm_num [Sift.ordinary]) hb
    linarith only [hm, (R51.log_z hn hb').1, log_two_lt_d9, hb']
  have hv := mul_le_mul_of_nonneg_left hhi (Window.V_nonneg l u)
  rw [primeBand, show primes (Cut.z N b) = u.primesLE from Nat.primesBelow_eq_primesLE_sub_one _,
    show primes (Cut.low N) = l.primesLE from Nat.primesBelow_eq_primesLE_sub_one _]
  change Window.V l u * b ≤ _
  have ht := Sector.at_tower hn
  apply le_of_mul_le_mul_right _ (show 0 < log N - 100 by linarith only [ht])
  unfold Sift.ordinary at hlo ⊢
  linarith only [hv,(Window.comparison hl hlu).2,hlo,ht]

private theorem factor (hn : threshold ≤ N) (hp : p ∈ latePrimes N) :
    0 < 1 - a p ∧ -log (1 - a p) ≤ (1 + 1/10^13) * a p := by
  have h : (10 : ℝ)^16 ≤ p := (Sector.at_tower hn).trans (large hn hp).1
  have h₁ : 0 < (p : ℝ) - 1 := by linarith only [h]
  have ha : 0 ≤ a p := div_nonneg zero_le_one h₁.le
  have hb : a p ≤ 1/10^14 :=
    div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith only [h])
  have hc : 0 < 1 - a p := by linarith only [hb]
  have he := log_le_sub_one_of_pos (inv_pos.mpr hc)
  rw [log_inv] at he
  refine ⟨hc,he.trans ?_⟩
  rw [sub_le_iff_le_add, inv_le_iff_one_le_mul₀ hc]
  linarith only [mul_le_mul_of_nonneg_right hb ha, ha]

/-- A lower Mertens estimate uniform over all eligible prefixes of the late interval. -/
theorem prefix_lower (hn : threshold ≤ N) (hb : Sift.ordinary ≤ b) (hu : b ≤ 0.2945) :
    log (b / Sift.ordinary) - 1/10^11 ≤ ∑ p ∈ F11.eligible N (primeBand N b), a p := by
  have hs := prefix_sub hn hu
  have hpos : 0 < Q11.density (primeBand N b) :=
    prod_pos fun _ hp => (factor hn (hs hp)).1
  have hsmall : -log (Q11.density (primeBand N b)) ≤
      (1 + 1/10^13) * ∑ p ∈ primeBand N b, a p := by
    change -log (∏ p ∈ primeBand N b, (1 - a p)) ≤ _
    rw [log_prod (fun p hp => (factor hn (hs hp)).1.ne'), ← sum_neg_distrib, mul_sum]
    exact sum_le_sum fun _ hp => (factor hn (hs hp)).2
  have ho : 0 < Sift.ordinary := by norm_num [Sift.ordinary]
  have hb' := ho.trans_le hb
  have hlog : log (Q11.density (primeBand N b)) + log (b / Sift.ordinary) ≤ 1/10^12 := by
    rw [← log_mul hpos.ne' (by positivity), ← mul_div_assoc]
    refine (log_le_sub_one_of_pos (by positivity)).trans ?_
    rw [sub_le_iff_le_add, div_le_iff₀ ho]
    exact (comparison hn hb).trans (by norm_num [Sift.ordinary])
  have hm : (∑ p ∈ primeBand N b, a p) < 1.21901 := by
    refine lt_of_le_of_lt (sum_le_sum_of_subset_of_nonneg hs ?_) (G10.late_mass_lt hn)
    intro p hp _
    exact div_nonneg zero_le_one
      (sub_nonneg.mpr (by exact_mod_cast (F18.mem_late.mp hp).1.one_le))
  have he := excluded_le hn hs
  rw [sum_sdiff_eq_sub (show F11.eligible N (primeBand N b) ⊆ primeBand N b from filter_subset _ _)] at he
  linarith only [hsmall,hlog,hm,he]

/-- Certify a numerical lower bound by truncating the positive series for
log ((1+x)/(1-x)), where x is the relative difference of the two exponents. -/
private theorem certificate (hn : threshold ≤ N) (b : ℝ) (n : ℕ) {C : ℝ}
    (hb : Sift.ordinary ≤ b) (hu : b ≤ 0.2945)
    (hc : C + 1/10^11 ≤ 2 * ∑ j ∈ range n,
      ((b - Sift.ordinary) / (b + Sift.ordinary))^(2*j+1) / (2*(j:ℝ)+1)) :
    C ≤ ∑ p ∈ F11.eligible N (primeBand N b), a p := by
  have ho : 0 < Sift.ordinary := by norm_num [Sift.ordinary]
  have hp := ho.trans_le hb
  have hx := div_nonneg (sub_nonneg.mpr hb) (show 0 ≤ b + Sift.ordinary by positivity)
  have hy : (b - Sift.ordinary) / (b + Sift.ordinary) < 1 :=
    (div_lt_one (by positivity)).mpr (by linarith only [ho])
  have hs := sum_range_le_log_div hx hy n
  have hid : (1 + (b - Sift.ordinary) / (b + Sift.ordinary)) /
      (1 - (b - Sift.ordinary) / (b + Sift.ordinary)) = b / Sift.ordinary := by
    rw [div_eq_iff (sub_pos.mpr hy).ne']
    field_simp
    ring
  rw [hid] at hs
  linarith only [hc,hs,prefix_lower hn hb hu]

/-- The reciprocal sum over the full eligible interval. -/
theorem late_lower (hn : threshold ≤ N) :
    1.2190008159 ≤ ∑ p ∈ G19.late N, a p := by
  apply certificate hn 0.2945 19
  all_goals norm_num [Sift.ordinary, sum_range_succ]

private def below (N i : ℕ) :=
  ∑ p ∈ G19.late N, (if level N p < i then (1:ℝ) else 0) * a p

/-- The strict cutoff excludes the edge itself, even at a rounded endpoint. -/
private theorem below_lower (hn : threshold ≤ N) (i : ℕ) (hi : i < 24) (b : ℚ)
    (hedge : b ≤ edges.getD (i+1) 0) (hu : (b:ℝ) ≤ 0.2945) :
    (∑ p ∈ F11.eligible N (primeBand N b), a p) ≤ below N (i+1) := by
  simp only [below,ite_mul,one_mul,zero_mul,← sum_filter]
  apply sum_le_sum_of_subset_of_nonneg
  · intro p hp
    obtain ⟨hm,hd⟩ := mem_filter.mp hp
    have hl := prefix_sub hn hu hm
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨hl,hd⟩,?_⟩
    have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
    have h₀ := zero_lt_one.trans hN
    have hpr := (F18.mem_late.mp hl).1
    have hcut : (p:ℝ) < (N:ℝ)^(b:ℝ) :=
      Nat.lt_ceil.mp (mem_range.mp (mem_filter.mp (mem_sdiff.mp hm).1).1)
    have hlog := log_lt_log (by exact_mod_cast hpr.pos : (0:ℝ) < p) hcut
    rw [log_rpow h₀, ← div_lt_iff₀ (log_pos hN)] at hlog
    by_contra! h
    exact hlog.not_ge (((Rat.cast_le (K := ℝ)).mpr hedge).trans (Top.edge_le hi h))
  · intro p hp _
    have hl : p ∈ latePrimes N := (mem_filter.mp (mem_filter.mp hp).1).1
    exact div_nonneg zero_le_one
      (sub_nonneg.mpr (by exact_mod_cast (F18.mem_late.mp hl).1.one_le))

private theorem steps (i : ℕ) (hi : i < 16) :
    max 9 (V20.debit i) = 9 +
      0.7924529 * (if i < 1 then 1 else 0) +
      0.7924528 * (if i < 2 then 1 else 0) +
      1.0754717 * (if i < 3 then 1 else 0) +
      0.3962264 * (if i < 4 then 1 else 0) +
      0.7924528 * (if i < 5 then 1 else 0) +
      0.7924529 * (if i < 6 then 1 else 0) +
      0.490566 * (if i < 7 then 1 else 0) +
      0.4150943 * (if i < 8 then 1 else 0) +
      0.2830189 * (if i < 10 then 1 else 0) := by
  interval_cases i <;> norm_num [V20.debit, V20.debits, List.getD]

/-- Apply the tariff jumps only to primes still eligible after removing divisors. -/
private theorem tariff_eq (hn : threshold ≤ N) :
    (∑ q ∈ G19.late N, Band.tariff N q * a q) =
      9 * (∑ q ∈ G19.late N, a q) +
      0.7924529 * below N 1 + 0.7924528 * below N 2 + 1.0754717 * below N 3 +
      0.3962264 * below N 4 + 0.7924528 * below N 5 + 0.7924529 * below N 6 +
      0.490566 * below N 7 + 0.4150943 * below N 8 + 0.2830189 * below N 10 := by
  simp only [below, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun q hq => ?_
  obtain ⟨hp, hlo, hhi⟩ := F18.mem_late.mp (mem_filter.mp hq).1
  rw [Band.tariff, ite_eq_right hlo.not_gt, steps _ ((F18.low_iff (above hn) hp).mpr hhi)]
  ring

/-- The eligible tariff has a uniform lower bound at the tower threshold. -/
theorem tariff_lower (hn : threshold ≤ N) :
    13.930734075 < ∑ q ∈ G19.late N, Band.tariff N q * Z13.a q := by
  have h1 : 0.187682163 ≤ below N 1 := by
    refine le_trans ?_ (below_lower hn 0 (by decide) (21/200) (by decide +kernel) (by norm_num))
    apply certificate hn _ 5
    all_goals norm_num [Sift.ordinary, sum_range_succ]
  have h2 : 0.3170381842 ≤ below N 2 := by
    refine le_trans ?_ (below_lower hn 1 (by decide) (239/2000) (by decide +kernel) (by norm_num))
    apply certificate hn _ 6
    all_goals norm_num [Sift.ordinary, sum_range_succ]
  have h3 : 0.4352860119 ≤ below N 3 := by
    refine le_trans ?_ (below_lower hn 2 (by decide) (269/2000) (by decide +kernel) (by norm_num))
    apply certificate hn _ 8
    all_goals norm_num [Sift.ordinary, sum_range_succ]
  have h4 : 0.4948166614 ≤ below N 4 := by
    refine le_trans ?_ (below_lower hn 3 (by decide) (571/4000) (by decide +kernel) (by norm_num))
    apply certificate hn _ 8
    all_goals norm_num [Sift.ordinary, sum_range_succ]
  have h5 : 0.5559562428 ≤ below N 5 := by
    refine le_trans ?_ (below_lower hn 4 (by decide) (607/4000) (by decide +kernel) (by norm_num))
    apply certificate hn _ 9
    all_goals norm_num [Sift.ordinary, sum_range_succ]
  have h6 : 0.6502174976 ≤ below N 6 := by
    refine le_trans ?_ (below_lower hn 5 (by decide) (667/4000) (by decide +kernel) (by norm_num))
    apply certificate hn _ 10
    all_goals norm_num [Sift.ordinary, sum_range_succ]
  have h7 : 0.7472979509 ≤ below N 7 := by
    refine le_trans ?_ (below_lower hn 6 (by decide) (147/800) (by decide +kernel) (by norm_num))
    apply certificate hn _ 11
    all_goals norm_num [Sift.ordinary, sum_range_succ]
  have h8 : 0.8083226527 ≤ below N 8 := by
    refine le_trans ?_ (below_lower hn 7 (by decide) (25/128) (by decide +kernel) (by norm_num))
    apply certificate hn _ 12
    all_goals norm_num [Sift.ordinary, sum_range_succ]
  have h10 : 0.8395111942 ≤ below N 10 := by
    refine le_trans ?_ (below_lower hn 9 (by decide) (403/2000) (by decide +kernel) (by norm_num))
    apply certificate hn _ 12
    all_goals norm_num [Sift.ordinary, sum_range_succ]
  rw [tariff_eq hn]
  linarith only [late_lower hn,h1,h2,h3,h4,h5,h6,h7,h8,h10]

/-- Upper bound on the coefficient remaining after the late tariff. -/
theorem coefficient_upper (hn : threshold ≤ N) :
    G19.coefficient N (Band.tariff N) < 4.069265925 := by
  rw [G19.coefficient]
  linarith only [tariff_lower hn]

end Article169.L12
