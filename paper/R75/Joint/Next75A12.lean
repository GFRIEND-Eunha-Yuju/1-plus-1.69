import Side75A12

/-! Published pointwise estimates as explicit hypotheses. The range checks and the
transfer to the sieve are proved here. All analytic inputs are explicit parameters.

Bennett, Martin, O'Bryant and Rechnitzer, Illinois J. Math. 62 (2018), Cor. 6.17,
with A = 3. Bordignon, NYJM 27 (2021), Thm. 1.3, Table 1, (1,3,5.6).
Both are used only at individual endpoints and for the residue N. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 4200000
open scoped Classical
namespace Article169.Next75A12
open Finset Real Wider51 Side75A12 Charge55
open private Article169.Side75A12.late_log Article169.Side75A12.terminal_le
  from Side75A12
variable {N m q : ℕ}

def radius (N : ℕ) : ℝ :=
  max 100000 ((log N / (0.721 * log (log N) ^ 3)) ^ 2)

-- A named interface, restricted to the small moduli actually needed below.
def SmallInput (N m : ℕ) : Prop :=
  ∀ q ∈ slice N, q ≤ 100000 → (q:ℝ) ≤ log m → 5.6 ≤ log (log m) →
    Prefix54.err N m q ≤ 0.3 * m / ((q.totient:ℝ) * log m ^ 3)

def BMOR (N m : ℕ) : Prop :=
  ∀ q ∈ slice N, 100000 ≤ q → exp (0.09 * √(q:ℝ) * log q ^ 3) ≤ m →
    Prefix54.err N m q ≤ (m:ℝ) / (160 * log m ^ 3)

private theorem scales (hn : threshold ≤ N) :
    10^16 ≤ log N ∧ 100 ≤ log (log N) := by
  refine ⟨Sector.at_tower hn, ?_⟩
  have h := log_le_log (by norm_num) (K15.huge hn)
  rw [log_pow, Nat.cast_ofNat] at h
  have h2 := log_le_log (by norm_num : (0:ℝ) < 2) (by norm_num : (2:ℝ) ≤ 10)
  linarith only [h,h2,Real.log_two_gt_d9]

private theorem denominator (hn : threshold ≤ N) :
    10000 ≤ 0.721 * log (log N)^3 := by
  linarith only [pow_le_pow_left₀ (by norm_num) (scales hn).2 3]

theorem radius_le (hn : threshold ≤ N) : radius N ≤ 0.00000001 * log N ^ 2 := by
  have hl := (scales hn).1
  have hd := denominator hn
  unfold radius
  apply max_le
  · linarith only [pow_le_pow_left₀ (by norm_num) hl 2]
  · refine (pow_le_pow_left₀ (by positivity)
      (div_le_div_of_nonneg_left (by positivity) (by norm_num) hd) 2).trans_eq ?_
    ring

/-- Every late sample in the stated range meets the exponential start of Cor. 6.17. -/
theorem bmor_start (hn : threshold ≤ N) (hm : start N ≤ (m:ℝ))
    (hq : 100000 < q) (hr : (q:ℝ) ≤ radius N) :
    exp (0.09 * √(q:ℝ) * log q ^ 3) ≤ m := by
  have hl : 0 < log N := by linarith only [(scales hn).1]
  have hd : 0 < 0.721 * log (log N)^3 := by linarith only [denominator hn]
  have hq' : (100000:ℝ) < q := by exact_mod_cast hq
  have hqp : (0:ℝ) < q := by linarith only [hq']
  have h0 := log_nonneg (by linarith only [hq'] : (1:ℝ) ≤ q)
  have h1 : log q ≤ 2 * log (log N) := by
    have h := log_le_log hqp (hr.trans ((radius_le hn).trans
      (show 0.00000001 * log N ^ 2 ≤ log N ^ 2 by linarith only [sq_nonneg (log N)])))
    rw [log_pow,Nat.cast_ofNat] at h
    exact h
  unfold radius at hr
  have h2 := (le_max_iff.mp hr).resolve_left (not_le.mpr hq')
  have h3 := (le_div_iff₀ hd).mp ((sqrt_le_sqrt h2).trans_eq
    (Real.sqrt_sq (by positivity)))
  have hp : (0:ℝ) < m := lt_of_lt_of_le (by
    have hN : 0 < (N:ℝ) := by exact_mod_cast zero_lt_one.trans (above hn)
    unfold start
    positivity) hm
  rw [← log_le_log_iff (exp_pos _) hp, log_exp]
  linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 h1 3) (sqrt_nonneg (q:ℝ)),
    h3, Article169.Side75A12.late_log hn hm, hl]

/-- Even the least demanding A=1 in Cor. 6.17 cannot reach q ≥ (log N)². -/
theorem bmor_obstruction (hn : threshold ≤ N) (hq : log N ^ 2 ≤ (q:ℝ)) :
    (N:ℝ) < exp (0.03 * √(q:ℝ) * log q ^ 3) := by
  have hl : 0 < log N := by linarith only [(scales hn).1]
  have hN : (0:ℝ) < N := by exact_mod_cast zero_lt_one.trans (above hn)
  have hs := sqrt_le_sqrt hq
  rw [Real.sqrt_sq hl.le] at hs
  have h := log_le_log (by positivity) hq
  rw [log_pow,Nat.cast_ofNat] at h
  have h1 : 200 ≤ log q := by linarith only [h,(scales hn).2]
  rw [← log_lt_log_iff hN (exp_pos _), log_exp]
  linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) h1 3)
    (sqrt_nonneg (q:ℝ)),hs,hl]

def low (N : ℕ) := (slice N).filter fun q : ℕ ↦ (q:ℝ) ≤ radius N
def high (N : ℕ) := (slice N).filter fun q : ℕ ↦ ¬ (q:ℝ) ≤ radius N

theorem low_point (hn : threshold ≤ N) (hm : start N ≤ (m:ℝ)) (hm' : m ≤ N-2)
    (hS : SmallInput N m) (hB : BMOR N m) (hq : q ∈ low N) :
    Prefix54.err N m q ≤ 0.31 * N / log N ^ 3 := by
  obtain ⟨hs,hr⟩ := mem_filter.mp hq
  have hl := Article169.Side75A12.late_log hn hm
  have hp : 0 < log N := by linarith only [(scales hn).1]
  have hml : 10^10 ≤ log m := by linarith only [hl,(scales hn).1]
  have hmp : 0 < log m := by linarith only [hml]
  have hb : Prefix54.err N m q ≤ 0.3 * m / log m ^ 3 := by
    by_cases h : q ≤ 100000
    · have hy := log_le_log (by norm_num) hml
      rw [log_pow, Nat.cast_ofNat] at hy
      have h2 := log_le_log (by norm_num : (0:ℝ) < 2) (by norm_num : (2:ℝ) ≤ 10)
      have hv : 5.6 ≤ log (log m) := by linarith only [hy,h2,log_two_gt_d9]
      have ht : (1:ℝ) ≤ q.totient := by
        exact_mod_cast (Nat.totient_pos.mpr (mem_Icc.mp (mem_filter.mp hs).1).1)
      refine (hS q hs h ((show (q:ℝ) ≤ 100000 by exact_mod_cast h).trans
        (by linarith only [hml])) hv).trans ?_
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (le_mul_of_one_le_left (by positivity) ht)
    · have hh := lt_of_not_ge h
      refine (hB q hs hh.le (bmor_start hn hm hh hr)).trans ?_
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith only [mul_nonneg (Nat.cast_nonneg m : (0:ℝ) ≤ m) (pow_pos hmp 3).le]
  refine hb.trans ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hmn : (m:ℝ) ≤ N := Nat.cast_le.mpr (hm'.trans (Nat.sub_le _ _))
  linarith only [mul_le_mul_of_nonneg_right hmn (pow_pos hp 3).le,
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hl 3) (Nat.cast_nonneg N),
    mul_nonneg (Nat.cast_nonneg N : (0:ℝ) ≤ N) (pow_pos hp 3).le]

theorem low_cost (hn : threshold ≤ N) (hm : start N ≤ (m:ℝ)) (hm' : m ≤ N-2)
    (hS : SmallInput N m) (hB : BMOR N m) :
    ∑ q ∈ low N, Prefix54.err N m q ≤ 0.0000000031 * N / log N := by
  have hp : 0 < log N := by linarith only [(scales hn).1]
  have sub : low N ⊆ Icc 1 ⌊radius N⌋₊ := fun q hq ↦
    mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp (mem_filter.mp hq).1).1).1,
      Nat.le_floor (mem_filter.mp hq).2⟩
  have hcard := card_le_card sub
  rw [Nat.card_Icc, Nat.add_sub_cancel] at hcard
  have h0 : 0 ≤ radius N := le_trans (by norm_num : (0:ℝ) ≤ 100000) (le_max_left _ _)
  have hc := (Nat.cast_le.mpr hcard : ((low N).card:ℝ) ≤ ⌊radius N⌋₊).trans
    ((Nat.floor_le h0).trans (radius_le hn))
  refine (sum_le_sum (s := low N) fun _ hq ↦ low_point hn hm hm' hS hB hq).trans ?_
  rw [sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ 0.31 * N / log N ^ 3)).trans_eq ?_
  field_simp
  ring

/-- The reciprocal cost is halved since q is odd and q ↦ q/2 is injective. -/
private theorem odd_sum (hn : threshold ≤ N) (he : Even N)
    (s : Finset ℕ) (subS : s ⊆ slice N) (hne : 1 ∉ s) :
    ∑ q ∈ s, (q:ℝ)⁻¹ ≤ 0.249950001 * log N := by
  let f (q : ℕ) := q / 2
  have facts {q : ℕ} (hq : q ∈ s) : 2 ≤ q ∧ Odd q ∧ q ≤ capN N := by
    obtain ⟨hi,hc⟩ := mem_filter.mp (subS hq)
    have hl := (mem_Icc.mp hi).1
    have hg : q ≠ 1 := fun h ↦ hne (h ▸ hq)
    refine ⟨by omega, Nat.not_even_iff_odd.mp fun h ↦ ?_, (mem_Icc.mp hi).2⟩
    have hh := Nat.dvd_gcd (even_iff_two_dvd.mp h) (even_iff_two_dvd.mp he)
    rw [hc.gcd_eq_one] at hh
    norm_num at hh
  have inj : Set.InjOn f ↑(s) := by
    intro a ha b hb h
    obtain ⟨i,hi⟩ := (facts ha).2.1
    obtain ⟨j,hj⟩ := (facts hb).2.1
    unfold f at h
    omega
  have sub : (s).image f ⊆ Icc 1 (capN N) := by
    intro x hx
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hx
    obtain ⟨h,_,h'⟩ := facts hq
    exact mem_Icc.mpr ⟨by unfold f; omega, (Nat.div_le_self _ _).trans h'⟩
  have ha := (sum_le_sum_of_subset_of_nonneg sub (f := fun q : ℕ ↦ (q:ℝ)⁻¹)
    (fun _ _ _ ↦ by positivity)).trans (Y09.harmonic_bound (capN N))
  rw [sum_image inj] at ha
  have hb : 2 * (∑ q ∈ s, (q:ℝ)⁻¹) ≤ 1 + log (capN N) := by
    rw [mul_sum]
    refine le_trans (sum_le_sum fun q hq ↦ ?_) ha
    have h := (facts hq).1
    have hf : (0:ℝ) < f q := by exact_mod_cast (by unfold f; omega : 0 < f q)
    have hq' : (0:ℝ) < q := by exact_mod_cast (by omega : 0 < q)
    rw [← div_eq_mul_inv, ← one_div, div_le_div_iff₀ hq' hf, one_mul]
    exact_mod_cast (Nat.mul_div_le q 2)
  have hN : (1:ℝ) ≤ N := by exact_mod_cast (show 1 < N from above hn).le
  have hc : 1 ≤ capN N := Nat.le_floor (by rw [Nat.cast_one]; exact one_le_rpow hN (by norm_num))
  have hh := log_le_log (Nat.cast_pos.mpr (show 0 < capN N from hc))
    (Nat.floor_le (by positivity : 0 ≤ (N:ℝ)^(0.4999:ℝ)))
  rw [log_rpow (zero_lt_one.trans_le hN)] at hh
  linarith only [hb,hh,(scales hn).1]

theorem odd_cost (hn : threshold ≤ N) (he : Even N) :
    ∑ q ∈ high N, (q:ℝ)⁻¹ ≤ 0.249950001 * log N := by
  refine odd_sum hn he _ (filter_subset _ _) fun h ↦ (mem_filter.mp h).2 ?_
  exact le_trans (by norm_num : ((1:ℕ):ℝ) ≤ 100000) (le_max_left _ _)

theorem full_odd_cost (hn : threshold ≤ N) (he : Even N) :
    ∑ q ∈ slice N, (q:ℝ)⁻¹ ≤ 0.249950002 * log N := by
  by_cases h : 1 ∈ slice N
  · have hm := odd_sum hn he ((slice N).erase 1) (erase_subset _ _) (notMem_erase _ _)
    rw [← add_sum_erase _ _ h, Nat.cast_one, inv_one]
    linarith only [hm,(scales hn).1]
  · linarith only [odd_sum hn he (slice N) (Subset.refl _) h,(scales hn).1]

def target (N m : ℕ) : ℝ := if m = N-2 then 0.001617 * N / log N else allowance N
def needed (N m : ℕ) : Prop :=
  m ≤ N-2 ∧ start N ≤ (m:ℝ) ∧ (m = N-2 ∨ step N ∣ m)

theorem floor_target (hn : threshold ≤ N) (m : ℕ) :
    0.001617 * N / log N ≤ target N m := by
  unfold target
  split
  · exact le_rfl
  · exact Article169.Side75A12.terminal_le hn

/-- The normalized right hand side is about N/(q log² N) at the last point
and N/(q log N log(1+log N)) at interior sample points. -/
def TailInput (N m : ℕ) : Prop :=
  ∀ q ∈ high N, Prefix54.err N m q ≤ (4.00079 * target N m / log N) * (q:ℝ)⁻¹

theorem high_cost (hn : threshold ≤ N) (he : Even N) (h : TailInput N m) :
    ∑ q ∈ high N, Prefix54.err N m q ≤ 0.999998 * target N m := by
  have hl : 0 < log N := by linarith only [(scales hn).1]
  have ht : 0 ≤ target N m := le_trans (by positivity) (floor_target hn m)
  refine (sum_le_sum (s := high N) h).trans ?_
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left (odd_cost hn he)
    (by positivity : 0 ≤ 4.00079 * target N m / log N)).trans ?_
  field_simp
  linarith only [ht]

theorem combine (hn : threshold ≤ N) (hm : needed N m)
    (hS : SmallInput N m) (hB : BMOR N m)
    (h : ∑ q ∈ high N, Prefix54.err N m q ≤ 0.999998 * target N m) :
    discrepancy N m ≤ target N m := by
  have hl : 0 < log N := by linarith only [(scales hn).1]
  have hlc := low_cost hn hm.2.1 hm.1 hS hB
  have hb : 0.0000000031 * N / log N ≤ 0.000002 * target N m := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (floor_target hn m) (by norm_num))
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith only [Nat.cast_nonneg (α := ℝ) N]) hl.le
  have eq : discrepancy N m = (∑ q ∈ low N, Prefix54.err N m q) +
      ∑ q ∈ high N, Prefix54.err N m q :=
    (sum_filter_add_sum_filter_not (slice N) (fun q : ℕ ↦ (q:ℝ) ≤ radius N)
      (Prefix54.err N m)).symm
  linarith only [hlc,hb,h,eq]

theorem sampled (hn : threshold ≤ N)
    (h : ∀ m, needed N m → discrepancy N m ≤ target N m) : Sampled N := by
  have ha (m : ℕ) (hm : m ≤ N-2) (hg : m = N-2 ∨ step N ∣ m) :
      discrepancy N m ≤ target N m := by
    by_cases hy : start N ≤ (m:ℝ)
    · exact h m ⟨hm,hy,hg⟩
    refine (early hn hm (le_of_not_ge hy)).trans (le_trans ?_ (floor_target hn m))
    have hl : 10000 ≤ log N := by linarith only [(scales hn).1]
    have hp : 0 < log N := by linarith only [hl]
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) hp, mul_comm 2, mul_assoc,
      mul_comm (0.001617:ℝ), mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg N)
    have hs : 10000 ≤ (1 + log N)^2 := by
      linarith only [pow_le_pow_left₀ (by norm_num) (show 100 ≤ 1 + log N by linarith) 2]
    linarith only [mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ 1 + log N), hp]
  constructor
  · simpa only [target, ite_eq_left] using ha (N-2) le_rfl (Or.inl rfl)
  · intro m _ hm hd
    simpa only [target, ite_eq_right hm.ne] using ha m hm.le (Or.inr hd)

theorem per_modulus (hn : threshold ≤ N) (he : Even N)
    (hS : ∀ m, needed N m → SmallInput N m)
    (hB : ∀ m, needed N m → BMOR N m)
    (h : ∀ m, needed N m → TailInput N m) :
    totalErr N ≤ 0.002769 * H N :=
  sampled_error hn (sampled hn fun m hm ↦
    combine hn hm (hS m hm) (hB m hm) (high_cost hn he (h m hm)))

/-- Endpoint coefficient in the q⁻¹ profile, including the odd-modulus saving. -/
def C : ℝ := 0.00646927743

def PerPower (N : ℕ) (K A : ℝ) : Prop :=
  ∀ m, needed N m → ∀ q ∈ high N,
    Prefix54.err N m q ≤ (K / log N ^ A) * N * (q:ℝ)⁻¹

/-- Exact threshold for comparison to C/log² N, before imposing the sieve start. -/
def cutoff (K A : ℝ) := exp (exp (log (K / C) / (A - 2)))

theorem ratio_iff {x K A : ℝ} (hx : 1 < x) (hk : 0 < K) :
    K / log x ^ A ≤ C / log x ^ 2 ↔
      log (K / C) ≤ (A-2) * log (log x) := by
  have hp := log_pos hx
  have hc : 0 < C := by norm_num [C]
  rw [← log_le_log_iff (by positivity) (by positivity),
    log_div hk.ne' (by positivity), log_div hc.ne' (by positivity),
    log_div hk.ne' hc.ne', log_rpow hp, log_pow, Nat.cast_ofNat]
  constructor <;> intro h <;> linarith only [h]

theorem cutoff_iff {x K A : ℝ} (hx : 1 < x) (hk : 0 < K) (ha : 2 < A) :
    K / log x ^ A ≤ C / log x ^ 2 ↔ cutoff K A ≤ x := by
  rw [ratio_iff hx hk, cutoff, ← le_log_iff_exp_le (zero_lt_one.trans hx),
    ← le_log_iff_exp_le (log_pos hx), div_le_iff₀ (sub_pos.mpr ha), mul_comm (log (log x))]

theorem exponent_two_iff {x K : ℝ} (hx : 1 < x) :
    K / log x ^ (2:ℝ) ≤ C / log x ^ 2 ↔ K ≤ C := by
  rw [rpow_two, div_le_div_iff_of_pos_right (pow_pos (log_pos hx) 2)]

/-- At fixed K, the precise exponent needed for the uniform comparison from T on. -/
theorem uniform_iff {K A : ℝ} (hk : 0 < K) (ha : 2 ≤ A) :
    (∀ n : ℕ, threshold ≤ n → K / log n ^ A ≤ C / log n ^ 2) ↔
      2 + log (K / C) / log (log threshold) ≤ A := by
  have ht : (1:ℝ) < threshold := by exact_mod_cast (show 1 < threshold from above le_rfl)
  have ht' := log_pos ht
  have hp : 0 < log (log threshold) := by linarith only [(scales le_rfl).2]
  rw [← le_sub_iff_add_le', div_le_iff₀ hp]
  constructor
  · intro h
    exact (ratio_iff ht hk).mp (h threshold le_rfl)
  intro h n hn
  have hh : (threshold:ℝ) ≤ n := Nat.cast_le.mpr hn
  apply (ratio_iff (ht.trans_le hh) hk).mpr
  exact h.trans (mul_le_mul_of_nonneg_left
    (log_le_log ht' (log_le_log (zero_lt_one.trans ht) hh)) (sub_nonneg.mpr ha))

theorem of_power (hn : threshold ≤ N) (he : Even N)
    (hS : ∀ m, needed N m → SmallInput N m)
    (hB : ∀ m, needed N m → BMOR N m)
    {K A : ℝ} (hc : K / log N ^ A ≤ C / log N ^ 2) (h : PerPower N K A) :
    totalErr N ≤ 0.002769 * H N := by
  refine per_modulus hn he hS hB fun m hm q hq ↦ (h m hm q hq).trans ?_
  have hl : 0 < log N := by linarith only [(scales hn).1]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  refine (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg N)).trans ?_
  calc
    _ = 4.00079 * (0.001617 * N / log N) / log N := by unfold C; ring
    _ ≤ _ := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (floor_target hn m) (by norm_num)) hl.le

theorem from_cutoff (hn : threshold ≤ N) (he : Even N)
    (hS : ∀ m, needed N m → SmallInput N m)
    (hB : ∀ m, needed N m → BMOR N m)
    {K A : ℝ} (hk : 0 < K) (ha : 2 < A) (hx : cutoff K A ≤ N)
    (h : PerPower N K A) : totalErr N ≤ 0.002769 * H N :=
  of_power hn he hS hB ((cutoff_iff
    (by exact_mod_cast (show 1 < N from above hn) : (1:ℝ) < N) hk ha).mpr hx) h

/-- The cap here is the actual floored level. This checks a failure of range,
without assuming that this particular integer is coprime to N. -/
theorem cap_obstruction (hn : threshold ≤ N) :
    (N:ℝ) < exp (0.03 * √(capN N:ℝ) * log (capN N) ^ 3) := by
  have hl := (scales hn).1
  have hp : 0 < log N := by linarith only [hl]
  have hN : (0:ℝ) < N := by exact_mod_cast zero_lt_one.trans (above hn)
  have h : 2 * log N ^ 2 ≤ (N:ℝ) ^ (0.4999:ℝ) := by
    apply (log_le_log_iff (by positivity) (by positivity)).mp
    rw [log_mul (by norm_num) (by positivity),log_pow,Nat.cast_ofNat,log_rpow hN]
    have hj := log_le_log hp (show log N ≤ 1 + log N by linarith)
    linarith only [hj,hl,Sector.log_cut hl,Real.log_two_lt_d9]
  apply bmor_obstruction hn
  unfold capN
  linarith only [h,Nat.lt_floor_add_one ((N:ℝ)^(0.4999:ℝ)),
    pow_le_pow_left₀ (by norm_num) hl 2]

open private Article169.R64A17.log_log_t from R64A17

/-- The surplus over exponent 2 can be arbitrarily small as the base threshold
increases. This is a concrete sufficient surplus at the unchanged printed threshold. -/
theorem tower_ratio (hn : threshold ≤ N) :
    1 / log N ^ (2 + 1 / 10^200 : ℝ) ≤ C / log N ^ 2 := by
  have lower (t : ℕ) (ht : 240 ≤ t) : 10^240 ≤ E 5 t := by
    have h : E 1 t ≤ E 5 t :=
      (P20.steps t (by omega)).monotone (by decide : 1 ≤ 5)
    rw [E_one] at h
    exact le_trans (Nat.pow_le_pow_right (by decide) ht) h
  have h5 := lower 14000 (by decide)
  have ht : 1 ≤ log 10 := (Real.le_log_iff_exp_le (by norm_num)).mpr
    (Real.exp_one_lt_three.le.trans (by norm_num))
  have hj : 10^240 ≤ log (log threshold) := by
    rw [Article169.R64A17.log_log_t]
    exact (show (10:ℝ)^240 ≤ E 5 14000 by exact_mod_cast h5).trans
      ((le_mul_of_one_le_right (Nat.cast_nonneg _) ht).trans
        (le_add_of_nonneg_right (log_nonneg ht)))
  refine (uniform_iff (K := 1) (A := 2 + 1/10^200) one_pos (by norm_num)).mpr ?_ N hn
  have hp : 0 < log (log threshold) := by linarith only [hj]
  rw [add_le_add_iff_left, div_le_iff₀ hp]
  have hc : 0 < C := by norm_num [C]
  refine (log_le_sub_one_of_pos (by positivity : 0 < 1 / C)).trans ?_
  unfold C
  linarith only [hj]

theorem near_two (hn : threshold ≤ N) (he : Even N)
    (hS : ∀ m, needed N m → SmallInput N m)
    (hB : ∀ m, needed N m → BMOR N m)
    (h : PerPower N 1 (2 + 1/10^200)) :
    totalErr N ≤ 0.002769 * H N :=
  of_power hn he hS hB (tower_ratio hn) h

/-- A standalone sufficient profile with no literature inputs at all. -/
theorem all_moduli (hn : threshold ≤ N) (he : Even N)
    (h : ∀ m, needed N m → ∀ q ∈ slice N, Prefix54.err N m q ≤
      (4.00079 * target N m / log N) * (q:ℝ)⁻¹) :
    totalErr N ≤ 0.002769 * H N := by
  refine sampled_error hn (sampled hn fun m hm ↦ ?_)
  have hl : 0 < log N := by linarith only [(scales hn).1]
  have ht : 0 ≤ target N m := le_trans (by positivity) (floor_target hn m)
  refine (sum_le_sum (s := slice N) (h m hm)).trans ?_
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left (full_odd_cost hn he)
    (by positivity : 0 ≤ 4.00079 * target N m / log N)).trans ?_
  field_simp
  linarith only [ht]

#print axioms all_moduli
#print axioms bmor_start
#print axioms cap_obstruction
#print axioms low_cost
#print axioms odd_cost
#print axioms per_modulus
#print axioms cutoff_iff
#print axioms exponent_two_iff
#print axioms uniform_iff
#print axioms from_cutoff
#print axioms near_two
end Article169.Next75A12
