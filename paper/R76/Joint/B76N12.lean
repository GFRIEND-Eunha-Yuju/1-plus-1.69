import A76N12
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 4500000
open scoped Classical
namespace Article169.B76N12
open Finset Real Wider51 Abel54 Pool54 F20 Charge55 Side75A12 Sift
open private Article169.Side75A12.cube Article169.Side75A12.late_log
  Article169.Side75A12.cap_le_start from Side75A12
variable {N q m : ℕ}

private def cells (N m q d a : ℕ) :=
  (Ioc 0 m).filter fun p ↦ p ≡ N [MOD q] ∧ p ≡ a [MOD d]

private theorem cell_count {d : ℕ} (hq : 0 < q) (hd : 0 < d) (hc : q.Coprime d)
    (N m a : ℕ) :
    ((cells N m q d a).card:ℝ) ≤ (m:ℝ) / (q*d : ℝ) + 1 := by
  obtain ⟨k,hk,hk'⟩ := Nat.chineseRemainder hc N a
  have h := (abs_lt.mp (V05.modEq_Ioc_error (Nat.mul_pos hq hd) 0 m k)).2
  rw [Nat.sub_zero,Nat.cast_mul,sub_lt_iff_lt_add,add_comm] at h
  refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) h.le
  intro p hp
  obtain ⟨hi,h1,h2⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨hi,(Nat.modEq_and_modEq_iff_modEq_mul hc).mp
    ⟨h1.trans hk.symm,h2.trans hk'.symm⟩⟩

def scale (q : ℕ) : ℝ := 1/3 + if 3 ∣ q then 1/6 else 0

theorem wheel (he : Even N) (hq : q ∈ slice N) (m : ℕ) :
    poolLog N m q ≤ (scale q * m * (q:ℝ)⁻¹ + 3) * log N := by
  let s := ((pool N).filter (fun p ↦ p ≤ m)).filter (fun p ↦ p ≡ N [MOD q])
  obtain ⟨hi,hc⟩ := mem_filter.mp hq
  have h1 : 0 < q := (mem_Icc.mp hi).1
  have h2 : q.Coprime 2 := Nat.Coprime.of_dvd_right (even_iff_two_dvd.mp he) hc
  have data {p : ℕ} (hp : p ∈ s) :
      p ∈ Ioc 0 m ∧ p ≡ N [MOD q] ∧ p.Prime ∧ Odd p ∧ p < N := by
    obtain ⟨hs,ha⟩ := mem_filter.mp hp
    obtain ⟨ht,hb⟩ := mem_filter.mp hs
    obtain ⟨hu,_,hd⟩ := mem_filter.mp ht
    obtain ⟨hv,pr⟩ := mem_filter.mp hu
    exact ⟨mem_Ioc.mpr ⟨pr.pos,hb⟩,ha,pr,
      pr.odd_of_ne_two (fun h ↦ hd (h ▸ even_iff_two_dvd.mp he)),mem_range.mp hv⟩
  rw [poolLog, ← sum_filter]
  refine le_trans (b := ∑ _ ∈ s, log N) (sum_le_sum fun p hp ↦
    log_le_log (Nat.cast_pos.mpr (data hp).2.2.1.pos)
      (Nat.cast_le.mpr (data hp).2.2.2.2.le)) ?_
  rw [sum_const,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (log_natCast_nonneg N)
  by_cases h3 : 3 ∣ q
  · have hs : s ⊆ cells N m q 2 1 := by
      intro p hp
      obtain ⟨hi',ha,_,hb,_⟩ := data hp
      exact mem_filter.mpr ⟨hi',ha,show p % 2 = 1 from Nat.odd_iff.mp hb⟩
    refine (Nat.cast_le.mpr (card_le_card hs)).trans
      ((cell_count h1 (by decide) h2 N m 1).trans ?_)
    simp only [scale,ite_eq_left h3,Nat.cast_ofNat,div_eq_mul_inv,mul_inv_rev]
    linarith
  · have h6 : q.Coprime 6 := h2.mul_right
      ((Nat.prime_three.coprime_iff_not_dvd.mpr h3).symm)
    let a := cells N m q 6 1
    let b := cells N m q 6 5
    have hs : s ⊆ insert 3 (a ∪ b) := by
      intro p hp
      obtain ⟨hi',ha,pr,hb,_⟩ := data hp
      by_cases heq : p = 3
      · exact mem_insert.mpr (Or.inl heq)
      have hnd : ¬ 3 ∣ p := fun hh ↦ heq ((Nat.prime_dvd_prime_iff_eq
        Nat.prime_three pr).mp hh).symm
      rw [Nat.odd_iff] at hb
      refine mem_insert.mpr (Or.inr (mem_union.mpr ?_))
      rcases (show p % 6 = 1 ∨ p % 6 = 5 by omega) with h | h
      · exact Or.inl (mem_filter.mpr ⟨hi',ha,h⟩)
      · exact Or.inr (mem_filter.mpr ⟨hi',ha,h⟩)
    have hcard : s.card ≤ a.card + b.card + 1 := (card_le_card hs).trans
      ((card_insert_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) 1))
    have h : (s.card:ℝ) ≤ ↑(a.card + b.card + 1) := Nat.cast_le.mpr hcard
    rw [Nat.cast_add,Nat.cast_add,Nat.cast_one] at h
    refine h.trans ((add_le_add (add_le_add (cell_count h1 (by decide) h6 N m 1)
      (cell_count h1 (by decide) h6 N m 5)) le_rfl).trans ?_)
    simp only [scale,ite_eq_right h3,Nat.cast_ofNat,div_eq_mul_inv,mul_inv_rev]
    linarith only [show 0 ≤ (m:ℝ) * (q:ℝ)⁻¹ by positivity]

/-- Inserting the missing prime 3 in the Euler comparison improves 2/3 to 3/4.
The squarefree subproducts are those in A76N12.euler_cost. -/
theorem euler_three (hn : threshold ≤ N) (he : Even N) (hq : q ∈ slice N) (h3 : ¬ 3 ∣ q) :
    (q:ℝ) ≤ 0.333267 * log N * (q.totient:ℝ) := by
  obtain ⟨hi,hc⟩ := mem_filter.mp hq
  have hp (p : ℕ) (h : p ∈ q.primeFactors) : 2 < p := by
    obtain ⟨pr,hd,_⟩ := Nat.mem_primeFactors.mp h
    have hne : p ≠ 2 := by
      intro hh
      subst p
      exact Nat.prime_two.coprime_iff_not_dvd.mp
        (Nat.Coprime.of_dvd_left hd hc) (even_iff_two_dvd.mp he)
    exact lt_of_le_of_ne pr.two_le (Ne.symm hne)
  have sub : q.primeFactors.powerset.image modulus ⊆ slice N := by
    intro r hr
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hr
    have hf (p : ℕ) (h : p ∈ t) := Nat.mem_primeFactors.mp (mem_powerset.mp ht h)
    exact A76N12.down hq ((Q10.forall_dvd_iff_prod_dvd t q (fun p h ↦ (hf p h).1)).mp
      (fun p h ↦ (hf p h).2.1))
  have hsum := (sum_le_sum_of_subset_of_nonneg (f := fun r : ℕ ↦ (r:ℝ)⁻¹) sub
    (fun _ _ _ ↦ by positivity)).trans (Next75A12.full_odd_cost hn he)
  rw [sum_image (V11.modulus_injOn (fun _ ht _ h ↦
    Nat.prime_of_mem_primeFactors (mem_powerset.mp ht h)))] at hsum
  have hm : Moment.mass q.primeFactors ≤ 0.249950002 * log N := by
    simpa only [Moment.mass_expand,Moment.recip,one_div] using hsum
  have hφ : (q.totient:ℝ) = q * ∏ p ∈ q.primeFactors, (1 - 1/(p:ℝ)) := by
    have h := congrArg (fun x : ℚ ↦ (x:ℝ)) (Nat.totient_eq_mul_prod_factors q)
    simpa only [Rat.cast_natCast,Rat.cast_mul,Rat.cast_prod,Rat.cast_sub,Rat.cast_one,
      Rat.cast_inv,one_div] using h
  have hnot : 3 ∉ q.primeFactors := fun h ↦ h3 (Nat.mem_primeFactors.mp h).2.1
  have hc' : 3/4 ≤ Moment.mass q.primeFactors *
      ∏ p ∈ q.primeFactors, (1 - 1/(p:ℝ)) := by
    have h := Moment.comparison (insert 3 q.primeFactors) (by
      intro p h
      rcases mem_insert.mp h with rfl | hv
      · decide
      · exact hp p hv)
    rw [Moment.mass,prod_insert hnot,prod_insert hnot,Nat.cast_ofNat] at h
    rw [Moment.mass]
    linarith only [h]
  have ht := mul_le_mul_of_nonneg_left hc' (Nat.cast_nonneg q)
  rw [mul_left_comm (q:ℝ) (Moment.mass _), ← hφ] at ht
  have hl : 0 ≤ log N := log_natCast_nonneg N
  have hh : 0 ≤ (q.totient:ℝ) := Nat.cast_nonneg _
  linarith only [ht,mul_le_mul_of_nonneg_right hm hh,mul_nonneg hl hh]

theorem euler_wheel (hn : threshold ≤ N) (he : Even N) (hq : q ∈ slice N) :
    (q:ℝ) ≤ scale q * log N * (q.totient:ℝ) := by
  have hl := log_natCast_nonneg N
  by_cases h : 3 ∣ q
  · refine (A76N12.euler_cost hn he hq).trans ?_
    gcongr
    norm_num [scale,h]
  · refine (euler_three hn he hq h).trans ?_
    gcongr
    norm_num [scale,h]

theorem pool_bound (hn : threshold ≤ N) (he : Even N) (hq : q ∈ slice N) (m : ℕ) :
    |poolLog N m q - (m:ℝ) / q.totient| ≤
      m * log N * (scale q * (q:ℝ)⁻¹) + 3 * log N := by
  have h1 : 0 < q := (mem_Icc.mp (mem_filter.mp hq).1).1
  have hq' : 0 < (q:ℝ) := Nat.cast_pos.mpr h1
  have ht : 0 < (q.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr h1)
  have hl := log_natCast_nonneg N
  have hc : (m:ℝ) / q.totient ≤ m * log N * (scale q * (q:ℝ)⁻¹) := by
    rw [← mul_assoc,← div_eq_mul_inv,div_le_div_iff₀ ht hq']
    exact (mul_le_mul_of_nonneg_left (euler_wheel hn he hq) (Nat.cast_nonneg m)).trans_eq
      (by ring)
  have hp : 0 ≤ poolLog N m q := by
    rw [poolLog,← sum_filter]
    exact sum_nonneg fun p _ ↦ log_natCast_nonneg p
  rw [abs_le]
  constructor
  · linarith only [hc,hp,hl]
  · linarith only [wheel he hq m,show 0 ≤ (m:ℝ) / q.totient by positivity]

private theorem cost (hn : threshold ≤ N) (he : Even N) :
    ∑ q ∈ slice N, scale q * (q:ℝ)⁻¹ ≤ 0.097203 * log N := by
  have h3 := A76N12.reciprocal hn he 3
  rw [A76N12.multiples,Nat.cast_ofNat] at h3
  simp only [scale,add_mul,ite_mul,zero_mul,sum_add_distrib,← sum_filter,← mul_sum]
  linarith only [h3,Next75A12.full_odd_cost hn he,log_natCast_nonneg N]

private theorem overhead (hn : threshold ≤ N) :
    ((slice N).card:ℝ) * (3 * log N) ≤ H N / 10^159 := by
  have hl : 1 ≤ log N := by linarith only [K15.huge hn]
  have hl0 : 0 < log N := by linarith
  have hcard : (slice N).card ≤ capN N := by
    refine (card_le_card (show slice N ⊆ Icc 1 (capN N) from filter_subset _ _)).trans ?_
    rw [Nat.card_Icc]; omega
  have h := (Nat.cast_le.mpr hcard : ((slice N).card:ℝ) ≤ capN N).trans
    (Article169.Side75A12.cap_le_start hn)
  have hs : 0 ≤ start N := by unfold start; positivity
  calc
    _ ≤ start N * (3 * log N) := by gcongr
    _ ≤ start N * (3 * (1 + log N)^3) := by
      gcongr
      exact (by linarith : log N ≤ 1 + log N).trans
        (le_self_pow₀ (by linarith) (by decide))
    _ = 3 * ((N:ℝ) / (1 + log N)^3) := by unfold start; field_simp
    _ ≤ _ := by linarith only [Article169.Side75A12.cube hn,P13.hpos (above hn)]

/-- Uniform in the full finite prefix range, including the terminal atom. -/
theorem all_m (hn : threshold ≤ N) (he : Even N) (hm : m ≤ N-2) :
    discrepancy N m ≤ 0.097203 * m * log N ^ 2 + H N / 10^149 := by
  have hc : ∀ q ∈ slice N, |(1:ℝ)| ≤ 54 * Weighted.tau q ^ 3 := by
    intro q hq
    have hp := (mem_Icc.mp (mem_filter.mp hq).1).1
    have hv : 1 ≤ Weighted.tau q := by
      unfold Weighted.tau
      exact_mod_cast (show 1 ≤ q.divisors.card from
        card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd _, Nat.ne_of_gt hp⟩⟩)
    rw [abs_one]
    exact one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hv)
  have h := Wider51.combined (c := fun _ ↦ 1) hn (filter_subset _ _) hc
    (fun _ ↦ N) (fun _ ↦ (m:ℝ)) (fun _ _ ↦ Nat.cast_le.mpr (hm.trans (Nat.sub_le N 2)))
  simp only [abs_one, one_mul, sum_mul] at h
  have ht := sum_le_sum (s := slice N) fun q hq ↦ pool_bound hn he hq m
  rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul] at ht
  have hl := log_natCast_nonneg N
  have hh := ht.trans (add_le_add
    (mul_le_mul_of_nonneg_left (cost hn he) (by positivity : 0 ≤ (m:ℝ) * log N))
    (overhead hn))
  refine le_trans ?_ ((add_le_add hh h).trans ?_)
  · rw [discrepancy, Wider51.slice, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun q _ ↦ ?_
    obtain ⟨hlo,hhi⟩ := thetaAP_sub_logAP hm (above hn) q
    have hu := abs_sub_le (psiAP m q N) (thetaAP m q N) (poolLog N m q)
    rw [abs_of_nonneg hlo] at hu
    rw [Prefix54.err,add_comm]
    exact (abs_sub_le _ (poolLog N m q) _).trans
      (add_le_add (hu.trans (add_le_add le_rfl hhi)) le_rfl)
  · linarith only [P13.hpos (above hn)]

-- Interior estimate from R70A17.
/-- Interior Abel increments, after multiplying by their left endpoint. -/
theorem interior (hm : m ∈ cuts N) (ht : m < N-2) :
    diff N m * m ≤ 1 / (log m)^2 := by
  have h1 : 1 < (m:ℝ) := by exact_mod_cast (show 1 < m from (cut_bounds hm).1)
  have h0 := zero_lt_one.trans h1
  have hp := log_pos h1
  have hl := log_le_log h0 (show (m:ℝ) ≤ m+1 by linarith)
  have hq := hp.trans_le hl
  have h := log_le_sub_one_of_pos (show 0 < ((m:ℝ)+1)/m by positivity)
  rw [log_div (by positivity) h0.ne', le_sub_iff_add_le, le_div_iff₀ h0] at h
  rw [diff, invLog, invLog, ite_eq_left ht.le, ite_eq_left (Nat.succ_le_of_lt ht),
    Nat.cast_add, Nat.cast_one]
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_right h hp.le, hl]

private theorem increment (hn : threshold ≤ N) (he : Even N) (hm : m ∈ cuts N)
    (ht : m < N-2) :
    diff N m * discrepancy N m ≤ 0.097207 + diff N m * (H N / 10^149) := by
  have hd := Abel54.pos hm
  rcases le_total (m:ℝ) (start N) with h|h
  · have hb : discrepancy N m ≤ H N / 10^149 := by
      linarith only [Side75A12.early hn ht.le h,Article169.Side75A12.cube hn,
        P13.hpos (above hn)]
    exact (mul_le_mul_of_nonneg_left hb hd).trans (le_add_of_nonneg_left (by norm_num))
  have hN : 0 < (N:ℝ) := by exact_mod_cast zero_lt_one.trans (above hn)
  have hl : 0 < log N := by linarith only [Sector.at_tower hn]
  have hm' : 0.9999825 * log N ≤ log m := by
    unfold start at h
    have hh := log_le_log (by positivity) h
    rw [log_div hN.ne' (by positivity),log_pow,Nat.cast_ofNat] at hh
    linarith only [hh,Sector.log_cut (Sector.at_tower hn),hl]
  refine (mul_le_mul_of_nonneg_left (all_m hn he ht.le) hd).trans ?_
  rw [mul_add]
  apply add_le_add_left
  calc
    _ = 0.097203 * log N ^ 2 * (diff N m * m) := by ring
    _ ≤ 0.097203 * log N ^ 2 * (1 / log m ^ 2) :=
      mul_le_mul_of_nonneg_left (interior hm ht) (by positivity)
    _ ≤ 0.097203 * log N ^ 2 * (1 / (0.9999825 * log N) ^ 2) := by gcongr
    _ ≤ 0.097207 := by field_simp; norm_num

/-- Nonterminal prefixes, charged against the actual Abel increments. -/
def front (N : ℕ) (x : ℝ) := (cuts N).filter fun m ↦ m < N-2 ∧ (m:ℝ) ≤ x

def bill (N : ℕ) (s : Finset ℕ) := ∑ m ∈ s, diff N m * discrepancy N m

theorem front_cost (hn : threshold ≤ N) (he : Even N) {x : ℝ} (hx : 0 ≤ x) :
    bill N (front N x) ≤ 0.097207 * x + 2 * (H N / 10^149) := by
  have hs : front N x ⊆ cuts N := filter_subset _ _
  have hsub : front N x ⊆ Ioc 0 ⌊x⌋₊ := by
    intro m hm
    refine mem_Ioc.mpr ⟨?_,Nat.le_floor (mem_filter.mp hm).2.2⟩
    have := (cut_bounds (hs hm)).1
    omega
  have hc := card_le_card hsub
  rw [Nat.card_Ioc,Nat.sub_zero] at hc
  have hcr := (Nat.cast_le.mpr hc : ((front N x).card:ℝ) ≤ ↑⌊x⌋₊).trans (Nat.floor_le hx)
  have hd := (sum_le_sum_of_subset_of_nonneg (f := diff N) hs
    (fun _ h _ ↦ Abel54.pos h)).trans (small_mass N)
  have hp := P13.hpos (above hn)
  unfold bill
  refine (sum_le_sum fun m hm ↦ increment hn he (hs hm) (mem_filter.mp hm).2.1).trans ?_
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,← sum_mul,mul_comm _ (0.097207:ℝ)]
  exact add_le_add (mul_le_mul_of_nonneg_left hcr (by norm_num))
    (mul_le_mul_of_nonneg_right hd (by positivity))

theorem front_allowance (hn : threshold ≤ N) (he : Even N) :
    bill N (front N (0.241508 * H N)) + 2 * (H N / 10^150) ≤ 0.023476269 * H N := by
  have hp := P13.hpos (above hn)
  linarith only [front_cost hn he (x := 0.241508 * H N) (by positivity),hp]

theorem residual (hn : threshold ≤ N) (he : Even N) {x : ℝ} (hx : 0 ≤ x) :
    totalErr N ≤ bill N (cuts N \ front N x) + 0.097207 * x + H N / 10^148 := by
  have hs : front N x ⊆ cuts N := filter_subset _ _
  have h := front_cost hn he hx
  unfold bill at h ⊢
  rw [sum_sdiff_eq_sub hs]
  linarith only [h,Side75A12.transfer hn,P13.hpos (above hn)]

theorem pooled (hn : threshold ≤ N) (he : Even N)
    (h : bill N (cuts N \ front N (0.1 * H N)) ≤ 0.013755586949247945 * H N) :
    Joint.Pooled N 1.699998 := by
  have hp := P13.hpos (above hn)
  apply Pool75.pooled_of_error hn he
  linarith only [residual hn he (x := 0.1 * H N) (by positivity),h,hp]

#print axioms all_m
#print axioms front_allowance
#print axioms residual
#print axioms pooled

open Chebyshev
/-- Explicit error, before summation and for every inclusive endpoint. -/
theorem printed (hn : threshold ≤ N) (he : Even N) (hm : m ≤ N-2) (hq : q ∈ slice N) :
    Prefix54.err N m q ≤ m * log N * (scale q * (q:ℝ)⁻¹) + 6 * √(N:ℝ) * log N := by
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have hl := log_pos hN
  have hs : 1 ≤ √(N:ℝ) := le_sqrt_of_sq_le (by simpa using hN.le)
  have hu := powers_le (show (m:ℝ) ≤ N by exact_mod_cast hm.trans (Nat.sub_le N 2)) q N
  obtain ⟨hlo,hhi⟩ := thetaAP_sub_logAP hm (above hn) q
  have hh := abs_sub_le (psiAP m q N) (thetaAP m q N) (poolLog N m q)
  rw [abs_of_nonneg hlo] at hh
  unfold Prefix54.err
  refine (abs_sub_le _ (poolLog N m q) _).trans ?_
  linarith only [pool_bound hn he hq m,hu,hhi,hh,psi_sub_theta_le hN.le,
    mul_le_mul_of_nonneg_right hs hl.le]

theorem power_cost (hn : threshold ≤ N) :
    (capN N:ℝ) * (6 * √(N:ℝ) * log N) ≤ (N:ℝ) / (1+log N)^136 := by
  have hN : 0 < (N:ℝ) := by exact_mod_cast zero_lt_one.trans (above hn)
  have hl : 0 < log N := by linarith only [K15.huge hn]
  have ha : 0 < 1+log N := by positivity
  have hb := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr ha)
  rw [Real.log_sqrt ha.le] at hb
  have hd : √(1+log N) < log N / 10000000 := by
    rw [Real.sqrt_lt (by positivity) (by positivity)]
    have ht := Sector.at_tower hn
    nlinarith only [ht,mul_nonneg (sub_nonneg.mpr ht) hl.le]
  have hc : (capN N:ℝ) ≤ (N:ℝ)^(0.4999:ℝ) := Nat.floor_le (by positivity)
  refine (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ 6 * √(N:ℝ) * log N)).trans ?_
  rw [sqrt_eq_rpow]
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_mul (by positivity) (by positivity),log_rpow hN,log_mul (by positivity) hl.ne',
    log_mul (by norm_num) (by positivity),log_rpow hN,log_div hN.ne' (by positivity),
    log_pow,Nat.cast_ofNat]
  linarith only [hd,hb,Sector.at_tower hn,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<6),
    log_le_log hl (show log N ≤ 1+log N by linarith)]

theorem precise (hn : threshold ≤ N) (he : Even N) (hm : m ≤ N-2) :
    discrepancy N m ≤ 0.097203 * m * log N ^ 2 + (N:ℝ) / (1+log N)^136 := by
  have hl := log_natCast_nonneg N
  have hc : (slice N).card ≤ capN N := by
    refine (card_le_card (show slice N ⊆ Icc 1 (capN N) from filter_subset _ _)).trans ?_
    rw [Nat.card_Icc]; omega
  unfold discrepancy
  refine (sum_le_sum fun q hq ↦ printed hn he hm hq).trans ?_
  rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul]
  apply add_le_add
  · exact (mul_le_mul_of_nonneg_left (cost hn he)
      (by positivity : 0 ≤ (m:ℝ) * log N)).trans_eq (by ring)
  · exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (by positivity)).trans (power_cost hn)

theorem prefix135 (hn : threshold ≤ N) (he : Even N) (hm : m ≤ N-2)
    (hy : (m:ℝ) ≤ 10.287 * N / (1 + log N)^137) :
    (∑ q ∈ slice N, Prefix54.err N m q) ≤ (N:ℝ) / (1+log N)^135 := by
  have hl : 100000 ≤ log N := by linarith only [Sector.at_tower hn]
  have hp : 0 < log N := by linarith
  have ha : 0 < 1+log N := by positivity
  refine (precise hn he hm).trans ?_
  calc
    _ ≤ 0.097203 * (10.287 * N / (1 + log N)^137) * (1+log N)^2 +
        (N:ℝ) / (1+log N)^136 := by gcongr; linarith
    _ = (N:ℝ) / (1+log N)^136 * (0.097203 * 10.287 * (1+log N) + 1) := by
      rw [show 137 = 136+1 from rfl,pow_succ]
      field_simp
    _ ≤ (N:ℝ) / (1+log N)^136 * (1+log N) :=
      mul_le_mul_of_nonneg_left (by linarith only [hl]) (by positivity)
    _ = _ := by rw [show 136 = 135+1 from rfl,pow_succ]; field_simp

#print axioms printed
#print axioms precise
#print axioms prefix135
end Article169.B76N12
