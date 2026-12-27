import Coupled69

/-! Direct unweighted transfer, separating the atom at N-2 from the interior of the
Abel measure. All estimates in this file start at the printed threshold. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 3000000
open scoped Classical
namespace Article169.R70A17
open Finset Real Wider51 Abel54 Pool54 F20 Charge55
open ArithmeticFunction hiding log id
variable {N m q : ℕ}

/-- Unweighted von Mangoldt discrepancy for just the required residues. -/
def discrepancy (N m : ℕ) : ℝ := ∑ q ∈ slice N, Prefix54.err N m q

private theorem large (hn : threshold ≤ N) : 4 ≤ N := by
  have hn' := above hn
  exact_mod_cast (show (4:ℝ) ≤ N by
    linarith only [K15.huge hn, log_le_sub_one_of_pos (by positivity : 0 < (N:ℝ))])

private theorem correction (hn : threshold ≤ N) (hm : m ≤ N-2) :
    ∑ q ∈ slice N, |poolLog N m q - (m:ℝ) / q.totient| ≤
      discrepancy N m + H N / 10^150 := by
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
  refine le_trans ?_ (add_le_add (le_refl (discrepancy N m)) h)
  rw [discrepancy, Wider51.slice, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun q _ ↦ ?_
  obtain ⟨hlo,hhi⟩ := thetaAP_sub_logAP hm (above hn) q
  have hh := abs_sub_le (psiAP m q N) (thetaAP m q N) (poolLog N m q)
  rw [abs_of_nonneg hlo] at hh
  rw [abs_sub_comm]
  exact (abs_sub_le _ (psiAP m q N) _).trans (add_le_add
    (le_of_eq (abs_sub_comm _ _)) (hh.trans (add_le_add le_rfl hhi)))

/-- No divisor moments or uniform maximal estimate enter this transfer. -/
theorem transfer (hn : threshold ≤ N) :
    totalErr N ≤ (∑ m ∈ cuts N, diff N m * discrepancy N m) + 2 * (H N / 10^150) := by
  have hp := P13.hpos (above hn)
  have hh := sum_le_sum (s := cuts N) fun m hm ↦ mul_le_mul_of_nonneg_left
    (correction hn (cut_bounds hm).2) (pos hm)
  simp only [mul_add, sum_add_distrib, ← sum_mul] at hh
  refine le_trans ?_ (hh.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (small_mass N) (by positivity))))
  simp only [totalErr, Ux17.E, T04.err, ← Sharp54.mass_eq (large hn), deviation, mul_sum]
  rw [sum_comm (s := cuts N)]
  refine sum_le_sum fun q _ ↦ (abs_sum_le_sum_abs _ _).trans ?_
  exact sum_le_sum fun m hm ↦ by rw [abs_mul, abs_of_nonneg (pos hm)]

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

private theorem late_log (hn : threshold ≤ N) (hm : (N:ℝ) / (1 + log N)^6 ≤ m) :
    0.9999 * log N ≤ log m := by
  have hN : 0 < (N:ℝ) := by exact_mod_cast zero_lt_one.trans (above hn)
  have hl := log_pos (show (1:ℝ) < N by exact_mod_cast above hn)
  have h := log_le_log (by positivity) hm
  rw [log_div hN.ne' (by positivity), log_pow, Nat.cast_ofNat] at h
  linarith only [h, Sector.log_cut (Sector.at_tower hn), hl]

private theorem end_log (hn : threshold ≤ N) : 0.9999 * log N ≤ log (N-2:ℕ) := by
  have hn' := large hn
  have hl : 2 ≤ 1 + log N := by linarith only [K15.huge hn]
  apply late_log hn
  rw [div_le_iff₀ (pow_pos (by linarith only [hl] : 0 < 1 + log N) 6)]
  have h : N ≤ (N-2)*2 := by omega
  exact le_trans (by exact_mod_cast h : (N:ℝ) ≤ ((N-2:ℕ):ℝ)*2)
    (mul_le_mul_of_nonneg_left (hl.trans (le_self_pow₀ (by linarith) (by decide)))
      (Nat.cast_nonneg _))


private theorem cube (hn : threshold ≤ N) :
    (N:ℝ) / (1 + log N)^3 ≤ H N / 10^160 := by
  have hl : 0 < log N := by linarith only [K15.huge hn]
  have hc : 0 < CN N := by linarith only [Sector.cn N]
  have h1 : (10:ℝ)^160 ≤ CN N * log N := by
    linarith only [K15.huge hn, mul_le_mul_of_nonneg_right (Sector.cn N).le hl.le]
  unfold H
  rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ ≤ (N:ℝ) * (log N ^ 2 * (CN N * log N)) := by gcongr
    _ = CN N * N * log N ^ 3 := by ring
    _ ≤ _ := by gcongr; linarith

private theorem atom (hn : threshold ≤ N) :
    diff N (N-2) ≤ 1.001 / log N := by
  have hl : 0 < log N := by linarith only [K15.huge hn]
  have h := end_log hn
  have hp : 0 < log (N-2:ℕ) := by linarith only [h,hl]
  rw [diff, invLog, invLog, ite_eq_left le_rfl, ite_eq_right (by omega), sub_zero,
    div_le_div_iff₀ hp hl]
  linarith only [h,hl]

private theorem inside (hn : threshold ≤ N) (hm : m ∈ cuts N) (ht : m < N-2) :
    diff N m * m ≤ diff N m * ((N:ℝ) / (1 + log N)^3) + 1.001 / (log N)^2 := by
  have hl : 1 ≤ 1 + log N := by linarith only [K15.huge hn]
  by_cases hs : (m:ℝ) ≤ (N:ℝ) / (1 + log N)^6
  · have h := hs.trans (div_le_div_of_nonneg_left (Nat.cast_nonneg _)
      (pow_pos (zero_lt_one.trans_le hl) 3) (pow_le_pow_right₀ hl (by decide : 3 ≤ 6)))
    exact (mul_le_mul_of_nonneg_left h (pos hm)).trans (le_add_of_nonneg_right (by positivity))
  have hh := late_log hn (le_of_not_ge hs)
  have hp : 0 < log N := by linarith only [K15.huge hn]
  have hq : 0 < log m := by linarith only [hh,hp]
  refine (interior hm ht).trans (le_add_of_nonneg_of_le (mul_nonneg (pos hm) (by positivity)) ?_)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [pow_le_pow_left₀ (by positivity) hh 2, sq_nonneg (log N)]

/-- Interior errors are allowed a constant relative tolerance. Only the terminal
sample requires a logarithmic saving. The additive allowance pays for interpolation. -/
theorem two_scale (hn : threshold ≤ N) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hi : ∀ m : ℕ, 2 ≤ m → m < N-2 →
      discrepancy N m ≤ 2 * r * m + 6 * ((N:ℝ) / (1 + log N)^3))
    (he : discrepancy N (N-2) ≤ r * N / log N) :
    totalErr N ≤ 4.62 * r * H N + H N / 10^148 := by
  have hb := large hn
  have hl : 0 < log N := by linarith only [K15.huge hn]
  have hH := P13.hpos (above hn)
  let s := Ico 2 (N-2)
  let d := (N:ℝ) / (1 + log N)^3
  have hd : 0 ≤ d := by unfold d; positivity
  have hs : s ⊆ cuts N := Ico_subset_Ico le_rfl (Nat.le_succ _)
  have hmass : ∑ m ∈ s, diff N m ≤ 2 :=
    (sum_le_sum_of_subset_of_nonneg hs (fun _ hm _ ↦ pos hm)).trans (small_mass N)
  have hcard : (s.card:ℝ) ≤ N := by
    unfold s
    rw [Nat.card_Ico]
    exact_mod_cast (by omega : N - 2 - 2 ≤ N)
  have hsum : ∑ m ∈ s, diff N m * discrepancy N m ≤
      2 * (8 * d) + N * (2 * r * (1.001 / (log N)^2)) := by
    refine le_trans (sum_le_sum (s := s)
      (g := fun m ↦ diff N m * (8*d) + 2 * r * (1.001 / (log N)^2)) fun m hm ↦ ?_) ?_
    · obtain ⟨ha,hb'⟩ := mem_Ico.mp hm
      refine (mul_le_mul_of_nonneg_left (hi m ha hb') (pos (hs hm))).trans ?_
      change diff N m * (2 * r * m + 6*d) ≤ _
      have h := inside hn (hs hm) hb'
      change diff N m * m ≤ diff N m * d + _ at h
      linarith only [mul_le_mul_of_nonneg_left h hr,
        mul_le_mul_of_nonneg_right hr' (mul_nonneg (pos (hs hm)) hd)]
    · rw [sum_add_distrib, ← sum_mul, sum_const, nsmul_eq_mul]
      exact add_le_add (mul_le_mul_of_nonneg_right hmass (by positivity))
        (mul_le_mul_of_nonneg_right hcard (by positivity))
  have hcut : cuts N = insert (N-2) s := by
    ext i
    simp only [cuts, s, mem_insert, mem_Ico]
    omega
  have het := mul_le_mul (atom hn) he
    (show 0 ≤ discrepancy N (N-2) from sum_nonneg fun _ _ ↦ abs_nonneg _) (by positivity)
  have hc : 1.001 / log N * (r * N / log N) +
      N * (2 * r * (1.001 / (log N)^2)) ≤ 4.62 * r * H N := by
    unfold H
    calc
      _ = 4.62 * r * ((65/100) * N / log N ^ 2) := by ring
      _ ≤ _ := by gcongr; exact (Sector.cn N).le
  have ht := transfer hn
  rw [hcut, sum_insert (by simp [s])] at ht
  have hdc : d ≤ H N / 10^160 := cube hn
  linarith only [ht, hdc, hsum, het, hc, hH]


private theorem reciprocal (hn : threshold ≤ N) :
    ∑ q ∈ slice N, 1 / (q.totient:ℝ) ≤ (1 + log N)^2 := by
  have hs : slice N ⊆ Icc 1 N :=
    (filter_subset _ _).trans (Icc_subset_Icc le_rfl (limit_le (Nat.le_of_lt (above hn))))
  refine le_trans ?_ ((sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ ↦
    by unfold G20.tau; positivity)).trans (G20.divisor_moment N 1))
  refine sum_le_sum fun q hq ↦ ?_
  have hq1 := (mem_Icc.mp (hs hq)).1
  have hp : 0 < (q:ℝ) := by exact_mod_cast (show 0 < q from hq1)
  rw [pow_one, le_div_iff₀ hp, mul_comm, mul_one_div]
  exact H08.div_totient_le_tau hq1

private theorem psi_mono {a b : ℕ} (h : a ≤ b) :
    psiAP a q N ≤ psiAP b q N := by
  simp only [psiAP, Nat.floor_natCast]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (Icc_subset_Icc le_rfl h))
    (fun _ _ _ ↦ vonMangoldt_nonneg)

/-- An interval is charged for its width only once. No factor log N is needed
for the change in the von Mangoldt sum, by monotonicity in the endpoint. -/
theorem interpolate (hn : threshold ≤ N) {a b : ℕ} (ha : a ≤ m) (hb : m ≤ b) :
    discrepancy N m ≤ discrepancy N a + discrepancy N b +
      ((b:ℝ) - a) * (1 + log N)^2 := by
  have hab : (a:ℝ) ≤ b := Nat.cast_le.mpr (ha.trans hb)
  refine le_trans ?_ (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (reciprocal hn) (sub_nonneg.mpr hab)))
  rw [discrepancy, discrepancy, discrepancy, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun q _ ↦ ?_
  have h1 := psi_mono (q := q) (N := N) ha
  have h2 := psi_mono (q := q) (N := N) hb
  have h3 := div_le_div_of_nonneg_right (Nat.cast_le.mpr ha : (a:ℝ) ≤ m)
    (Nat.cast_nonneg q.totient : (0:ℝ) ≤ q.totient)
  have h4 := div_le_div_of_nonneg_right (Nat.cast_le.mpr hb : (m:ℝ) ≤ b)
    (Nat.cast_nonneg q.totient : (0:ℝ) ≤ q.totient)
  have ea := abs_le.mp (le_refl (Prefix54.err N a q))
  have eb := abs_le.mp (le_refl (Prefix54.err N b q))
  have fa : 0 ≤ Prefix54.err N a q := abs_nonneg _
  have fb : 0 ≤ Prefix54.err N b q := abs_nonneg _
  rw [mul_one_div, sub_div, Prefix54.err, abs_le]
  constructor <;> linarith only [h1,h2,h3,h4,ea.1,eb.2,fa,fb]

/-- Exact integral stride, with the final endpoint added separately. -/
def stride (N : ℕ) := ⌊(N:ℝ) / (1 + log N)^5⌋₊

private theorem stride_bounds (hn : threshold ≤ N) :
    (N:ℝ) / (1 + log N)^5 ≤ 2 * stride N ∧
    (stride N:ℝ) ≤ (N:ℝ) / (1 + log N)^5 := by
  have hN : 0 < (N:ℝ) := by exact_mod_cast zero_lt_one.trans (above hn)
  have hl : 0 < log N := by linarith only [K15.huge hn]
  have h : 2 ≤ (N:ℝ) / (1 + log N)^5 := by
    apply (log_le_log_iff (by norm_num) (by positivity)).mp
    rw [log_div hN.ne' (by positivity), log_pow, Nat.cast_ofNat]
    linarith only [Sector.log_cut (Sector.at_tower hn), K15.huge hn, Real.log_two_lt_d9]
  unfold stride
  exact ⟨by linarith only [h, Nat.lt_floor_add_one ((N:ℝ) / (1 + log N)^5)],
    Nat.floor_le (by positivity)⟩

theorem stride_pos (hn : threshold ≤ N) : 0 < stride N := by
  have hN : 0 < (N:ℝ) := by exact_mod_cast zero_lt_one.trans (above hn)
  have hl : 0 < log N := by linarith only [K15.huge hn]
  have h := lt_of_lt_of_le (by positivity) (stride_bounds hn).1
  exact Nat.cast_pos.mp (show (0:ℝ) < stride N by linarith only [h])

/-- The last possible grid index is at most twice the fifth power of 1 + log N. -/
theorem grid_size (hn : threshold ≤ N) :
    (((N-2) / stride N : ℕ):ℝ) ≤ 2 * (1 + log N)^5 := by
  have hp : (0:ℝ) < stride N := Nat.cast_pos.mpr (stride_pos hn)
  have hl : 0 < log N := by linarith only [K15.huge hn]
  apply (mul_le_mul_iff_left₀ hp).mp
  have h := (div_le_iff₀ (by positivity)).mp (stride_bounds hn).1
  have hv := (Nat.div_mul_le_self (N-2) (stride N)).trans (Nat.sub_le N 2)
  have hw : (((N-2) / stride N : ℕ):ℝ) * stride N ≤ N := by exact_mod_cast hv
  exact hw.trans (by linarith only [h])

/-- A finite set of ordinary (non-maximal) progression sums. -/
def Sampled (N : ℕ) (r : ℝ) : Prop :=
  discrepancy N (N-2) ≤ r * N / log N ∧
  ∀ k : ℕ, 0 < k → k * stride N < N-2 →
    discrepancy N (k * stride N) ≤ r * (k * stride N : ℕ) + 2 * ((N:ℝ) / (1 + log N)^3)

private theorem sample_bound (hn : threshold ≤ N) {r : ℝ} (hr : 0 ≤ r)
    (h : Sampled N r) {a : ℕ} (ha : a ≤ N-2) (hg : a = N-2 ∨ stride N ∣ a) :
    discrepancy N a ≤ r * a + 2 * ((N:ℝ) / (1 + log N)^3) := by
  have hl : 2 ≤ log N := by linarith only [K15.huge hn]
  have hp : 0 < log N := by linarith only [hl]
  rcases ha.eq_or_lt with he|he
  · subst a
    refine h.1.trans (le_add_of_le_of_nonneg ?_ (by positivity))
    rw [mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ((div_le_iff₀ hp).mpr ?_) hr
    have hb := large hn
    exact le_trans (by exact_mod_cast (by omega : N ≤ (N-2)*2) :
      (N:ℝ) ≤ ((N-2:ℕ):ℝ) * 2) (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg _))
  obtain ⟨k,hk⟩ := hg.resolve_left he.ne
  rw [mul_comm] at hk
  subst a
  by_cases hz : k = 0
  · subst k
    simp [discrepancy, Prefix54.err, psiAP]
    positivity
  exact h.2 k (Nat.pos_of_ne_zero hz) he

/-- Actual distribution budget at the printed start, using the sparse grid only. -/
theorem sampled_error (hn : threshold ≤ N) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1)
    (h : Sampled N r) :
    totalErr N ≤ 4.62 * r * H N + H N / 10^148 := by
  refine two_scale hn hr hr' ?_ h.1
  intro m _ hm
  let a := m / stride N * stride N
  let b := min (N-2) (a + stride N)
  have ha : a ≤ m := Nat.div_mul_le_self _ _
  have hb : m ≤ b := by
    apply le_min hm.le
    have hi := Nat.mod_lt m (stride_pos hn)
    have hj := Nat.mod_add_div m (stride N)
    rw [mul_comm (stride N)] at hj
    unfold a
    omega
  have hd : stride N ∣ a := dvd_mul_left _ _
  have hga := sample_bound hn hr h (ha.trans hm.le) (Or.inr hd)
  have hgb := sample_bound hn hr h (show b ≤ N-2 from min_le_left _ _)
    (by unfold b; rcases min_choice (N-2) (a + stride N) with hl|hl
        · exact Or.inl hl
        · rw [hl]; exact Or.inr (dvd_add hd dvd_rfl))
  have hl : 1 ≤ 1 + log N := by linarith only [K15.huge hn]
  have hpos := zero_lt_one.trans_le hl
  have hw : (b:ℝ) - a ≤ stride N := by
    rw [sub_le_iff_le_add']
    exact_mod_cast (show b ≤ a + stride N from min_le_right _ _)
  have ha' : (a:ℝ) ≤ m := Nat.cast_le.mpr ha
  have hd1 := (stride_bounds hn).2
  have hd2 := hd1.trans (div_le_div_of_nonneg_left (Nat.cast_nonneg _)
    (pow_pos hpos 3) (pow_le_pow_right₀ hl (by decide : 3 ≤ 5)))
  have hgap : ((b:ℝ) - a) * (1 + log N)^2 ≤ (N:ℝ) / (1 + log N)^3 := by
    refine (mul_le_mul_of_nonneg_right (hw.trans hd1) (sq_nonneg _)).trans_eq ?_
    field_simp
  have h1 := mul_le_mul_of_nonneg_left ha' hr
  have h2 := mul_le_mul_of_nonneg_left hw hr
  have h3 := mul_le_mul_of_nonneg_right hr' (Nat.cast_nonneg (stride N) : (0:ℝ) ≤ stride N)
  linarith only [interpolate hn ha hb,hga,hgb,hgap,h1,h2,h3,hd2]


theorem of_uniform (hn : threshold ≤ N) {r : ℝ} (hr : 1 / 10^140 ≤ r)
    (h : Prefix54.Uniform N) : Sampled N r := by
  have hl : 1 ≤ 1 + log N := by linarith only [K15.huge hn]
  have hp : 0 < log N := by linarith only [K15.huge hn]
  have hr0 : 0 ≤ r := by linarith only [hr]
  have hh (m : ℕ) (hm : m ≤ N-2) : discrepancy N m ≤ (N:ℝ) / (1 + log N)^3 :=
    (h m hm).trans (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
      (pow_le_pow_right₀ hl (by decide : 3 ≤ 135)))
  constructor
  · refine (hh _ le_rfl).trans ?_
    rw [div_le_div_iff₀ (by positivity) hp, mul_comm r, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    have h1 := mul_le_mul_of_nonneg_right hr (sq_nonneg (1 + log N))
    have h2 : 1 ≤ r * (1 + log N)^2 := by
      linarith only [h1, pow_le_pow_left₀ (by norm_num)
        (show (10:ℝ)^240 ≤ 1 + log N by linarith only [K15.huge hn]) 2]
    rw [pow_succ, ← mul_assoc]
    exact le_trans (by linarith : log N ≤ 1 + log N) (le_mul_of_one_le_left (by positivity) h2)
  · intro k _ hk
    refine (hh _ hk.le).trans (le_add_of_nonneg_of_le (by positivity) ?_)
    exact le_mul_of_one_le_left (by positivity) (by norm_num)

theorem old_cut_implies_sampled (hn : threshold ≤ N) (h : Explicit64.Cut N) :
    Sampled N (2 / 10^140) := of_uniform hn (by norm_num) (Explicit64.from_cut hn h)

/-- Retains the original unweighted allowance with sparse, relative precision. -/
theorem small_error (hn : threshold ≤ N) (h : Sampled N (2 / 10^140)) :
    totalErr N ≤ H N / 10^139 := by
  linarith only [sampled_error hn (by norm_num) (by norm_num) h, P13.hpos (above hn)]

/-- Even the larger tolerance below retains the 15-place short-set bound. -/
theorem short (hn : threshold ≤ N) (he : Even N) (h : Sampled N (1 / 10^18)) :
    0.608264787976764 * H N - Finish67.charge N < ((Band59.short N).card:ℝ) := by
  linarith only [Coupled69.short_lower hn he, sampled_error hn (by norm_num) (by norm_num) h,
    P13.hpos (above hn)]

/-- A quantitative tradeoff with the two independent budget tests. -/
theorem count (hn : threshold ≤ N) (he : Even N) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1)
    (h : Sampled N r)
    (hc : Finish67.charge N + 909.216 * r * H N ≤ 0.608261348718764 * H N ∨
      0.6 * Peak66.pending N + 16.4389292 * Finish67.charge N + 15915 * r * H N ≤
        48.26397524965459 * H N) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  have hi := sampled_error hn hr hr' h
  have hp := P13.hpos (above hn)
  apply Coupled69.pointwise hn he
  rcases hc with hc|hc
  · left
    linarith only [hi,hc,hp]
  · right; left
    unfold Coupled69.cost
    linarith only [hi,hc,hp,mul_nonneg hr hp.le]


/-- The entire initial range below this point can be discarded unconditionally. -/
def start (N : ℕ) := (N:ℝ) / (1 + log N)^6

private theorem cap_le_start (hn : threshold ≤ N) : (capN N:ℝ) ≤ start N := by
  have hN : 0 < (N:ℝ) := by exact_mod_cast zero_lt_one.trans (above hn)
  have hl : 0 < log N := by linarith only [K15.huge hn]
  refine (Nat.floor_le (by positivity : 0 ≤ (N:ℝ)^(0.4999:ℝ))).trans ?_
  unfold start
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_rpow hN, log_div hN.ne' (by positivity), log_pow, Nat.cast_ofNat]
  linarith only [Sector.log_cut (Sector.at_tower hn), hl]

private theorem early_term (hn : threshold ≤ N) (hm : m ≤ N-2)
    (hy : (m:ℝ) ≤ start N) (hq : q ∈ slice N) :
    Prefix54.err N m q ≤ 2 * (1 + log N) * start N * (1 / (q.totient:ℝ)) := by
  obtain ⟨h1,h2⟩ := mem_Icc.mp (mem_filter.mp hq).1
  have hp : 0 < (q:ℝ) := by exact_mod_cast (show 0 < q from h1)
  have ht : 0 < (q.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr h1)
  have hl : 0 < log N := by linarith only [K15.huge hn]
  have hq' := (Nat.cast_le.mpr h2 : (q:ℝ) ≤ capN N).trans (cap_le_start hn)
  have hy0 := hp.trans_le hq'
  let s := (Ioc 0 m).filter fun n ↦ n ≡ N [MOD q]
  have hc : (s.card:ℝ) ≤ 2 * start N / q.totient := by
    have h := (abs_lt.mp (V05.modEq_Ioc_error h1 0 m N)).2
    rw [Nat.sub_zero] at h
    change (s.card:ℝ) - (m:ℝ) / q < 1 at h
    refine le_trans ?_ (div_le_div_of_nonneg_left (by positivity) ht
      (Nat.cast_le.mpr (Nat.totient_le q)))
    rw [sub_lt_iff_lt_add, ← div_self hp.ne', ← add_div] at h
    exact h.le.trans (div_le_div_of_nonneg_right (by linarith only [hy,hq']) hp.le)
  have hs : psiAP m q N ≤ 2 * start N / q.totient * log N := by
    rw [psiAP, Nat.floor_natCast, show Icc 1 m = Ioc 0 m by
      ext n; simp only [mem_Icc, mem_Ioc]; omega]
    refine le_trans (b := ∑ _ ∈ s, log N) (sum_le_sum fun n hn' ↦ ?_) ?_
    · obtain ⟨hn1,hn2⟩ := mem_Ioc.mp (mem_filter.mp hn').1
      exact vonMangoldt_le_log.trans (log_le_log (by exact_mod_cast hn1)
        (Nat.cast_le.mpr (hn2.trans (hm.trans (Nat.sub_le N 2)))))
    · rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hc hl.le
  have hs0 : 0 ≤ psiAP m q N := sum_nonneg fun _ _ ↦ vonMangoldt_nonneg
  have ht' := div_le_div_of_nonneg_right hy ht.le
  rw [Prefix54.err]
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg hs0, abs_of_nonneg (by positivity : 0 ≤ (m:ℝ) / q.totient)]
  exact (add_le_add hs ht').trans ((le_add_of_nonneg_right (div_nonneg hy0.le ht.le)).trans_eq (by ring))

theorem early (hn : threshold ≤ N) (hm : m ≤ N-2) (hy : (m:ℝ) ≤ start N) :
    discrepancy N m ≤ 2 * ((N:ℝ) / (1 + log N)^3) := by
  have hl : 0 < log N := by linarith only [K15.huge hn]
  have hy0 : 0 ≤ start N := by unfold start; positivity
  refine (sum_le_sum (s := slice N) fun _ hq ↦ early_term hn hm hy hq).trans ?_
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left (reciprocal hn) (by positivity)).trans_eq ?_
  unfold start
  field_simp

/-- The full Abel mass on the remaining range is bounded by the first inverse log. -/
private theorem late_mass (hn : threshold ≤ N) :
    ∑ m ∈ (cuts N).filter (fun m : ℕ ↦ start N ≤ (m:ℝ)), diff N m ≤ 1.001 / log N := by
  have hl : 0 < log N := by linarith only [K15.huge hn]
  let s := (cuts N).filter (fun m : ℕ ↦ start N ≤ (m:ℝ))
  by_cases hs : s.Nonempty
  · let a := s.min' hs
    have ha : a ∈ s := min'_mem s hs
    have h := late_log hn (mem_filter.mp ha).2
    have hp : 0 < log a := by linarith only [h,hl]
    have hca := cut_bounds (mem_filter.mp ha).1
    have hsub : s ⊆ Ico a (N-2+1) := fun m hm ↦ mem_Ico.mpr
      ⟨min'_le _ _ hm, (mem_Ico.mp (mem_filter.mp hm).1).2⟩
    have hsup : Ico a (N-2+1) ⊆ cuts N := Ico_subset_Ico hca.1 le_rfl
    refine (sum_le_sum_of_subset_of_nonneg hsub (fun _ hh _ ↦ pos (hsup hh))).trans ?_
    rw [telescope hca.2, div_le_div_iff₀ hp hl]
    linarith only [h,hl]
  · change ∑ m ∈ s, diff N m ≤ _
    rw [not_nonempty_iff_eq_empty.mp hs, sum_empty]
    positivity

/-- A single inverse logarithm suffices above the unconditional cutoff. -/
theorem flat_error (hn : threshold ≤ N) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ m : ℕ, m ≤ N-2 → start N ≤ (m:ℝ) → discrepancy N m ≤ r * N / log N) :
    totalErr N ≤ 1.54 * r * H N + 2.00000001 * H N / 10^150 := by
  have hl : 0 < log N := by linarith only [K15.huge hn]
  have hp := P13.hpos (above hn)
  let P := fun m : ℕ ↦ start N ≤ (m:ℝ)
  have h1 : ∑ m ∈ (cuts N).filter P, diff N m * discrepancy N m ≤ 1.54 * r * H N := by
    refine (sum_le_sum (s := (cuts N).filter P) fun m hm ↦
      mul_le_mul_of_nonneg_left (h m (cut_bounds (mem_filter.mp hm).1).2 (mem_filter.mp hm).2)
        (pos (mem_filter.mp hm).1)).trans ?_
    rw [← sum_mul]
    refine (mul_le_mul_of_nonneg_right (late_mass hn) (by positivity)).trans ?_
    unfold H
    calc
      _ = 1.54 * r * ((65/100) * N / log N ^ 2) := by ring
      _ ≤ _ := by gcongr; exact (Sector.cn N).le
  have h2 : ∑ m ∈ (cuts N).filter (fun m ↦ ¬ P m), diff N m * discrepancy N m ≤
      2 * (2 * (H N / 10^160)) := by
    have hs : (cuts N).filter (fun m ↦ ¬ P m) ⊆ cuts N := filter_subset _ _
    have hmass := (sum_le_sum_of_subset_of_nonneg hs (fun _ hm _ ↦ pos hm)).trans (small_mass N)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hmass (by positivity))
    rw [sum_mul]
    refine sum_le_sum fun m hm ↦ mul_le_mul_of_nonneg_left ?_ (pos (hs hm))
    exact (early hn (cut_bounds (hs hm)).2 (le_of_not_ge (mem_filter.mp hm).2)).trans
      (mul_le_mul_of_nonneg_left (cube hn) (by norm_num))
  have ht := transfer hn
  rw [← sum_filter_add_sum_filter_not (cuts N) P] at ht
  linarith only [h1,h2,ht,hp]


/-- Same B, K and residue convention as Explicit64.Cut. Only the sampled indices
above the elementary range and the final endpoint need to be estimated. -/
def Cut3 (N : ℕ) : Prop :=
  ∀ m : ℕ, m ≤ N-2 → start N ≤ (m:ℝ) → (m = N-2 ∨ stride N ∣ m) →
    (∑ q ∈ (Icc 1 ⌊Real.sqrt N / log N ^ R64A17.endpoint threshold⌋₊).filter
      (fun q ↦ q.Coprime N), Prefix54.err N m q) ≤
        2.302585 * (E 6 14000 : ℝ) * N / log N ^ 3

theorem weaken_cut (hn : threshold ≤ N) (h : Explicit64.Cut N) : Cut3 N := by
  intro m hm _ _
  have hl : 1 ≤ log N := by linarith only [K15.huge hn]
  have hv := h m hm
  rw [show (136:ℝ) = ((136:ℕ):ℝ) by norm_num, Real.rpow_natCast] at hv
  exact hv.trans (div_le_div_of_nonneg_left (by positivity)
    (pow_pos (zero_lt_one.trans_le hl) _) (pow_le_pow_right₀ hl (by decide : 3 ≤ 136)))

open private Article169.R64A18.log_ten_lower from R64A18

private theorem coefficient (hn : threshold ≤ N) : 2.302585 * (E 6 14000:ℝ) ≤ log N := by
  have h0 : 0 < (threshold:ℝ) := by exact_mod_cast zero_lt_one.trans (show 1 < threshold from above le_rfl)
  refine le_trans ?_ (log_le_log h0 (Nat.cast_le.mpr hn))
  unfold threshold
  rw [E_step 6, Nat.cast_pow, Nat.cast_ofNat, log_pow, mul_comm]
  exact mul_le_mul_of_nonneg_left (by linarith only [Article169.R64A18.log_ten_lower])
    (Nat.cast_nonneg _)

private theorem sample3 (hn : threshold ≤ N) (h : Cut3 N) (hm : m ≤ N-2)
    (hg : m = N-2 ∨ stride N ∣ m) : discrepancy N m ≤ (N:ℝ) / (log N)^2 := by
  have hl : 2 ≤ log N := by linarith only [K15.huge hn]
  have hp : 0 < log N := by linarith only [hl]
  by_cases hy : start N ≤ (m:ℝ)
  · have hs : slice N ⊆ (Icc 1 ⌊Real.sqrt N / log N ^ R64A17.endpoint threshold⌋₊).filter
        (fun q ↦ q.Coprime N) :=
      filter_subset_filter _ (Icc_subset_Icc le_rfl (R64A17.level_bound le_rfl N hn))
    refine le_trans (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ ↦ abs_nonneg _))
      ((h m hm hy hg).trans ?_)
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (coefficient hn)
      (Nat.cast_nonneg N)) (by positivity : 0 ≤ log N ^ 3)).trans_eq ?_
    field_simp
  refine (early hn hm (le_of_not_ge hy)).trans ?_
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity), mul_comm 2, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  rw [pow_succ (1 + log N) 2, mul_comm _ (1 + log N)]
  exact mul_le_mul (by linarith) (pow_le_pow_left₀ hp.le (by linarith) 2)
    (sq_nonneg _) (by positivity)

/-- A sufficient estimate restricted to the exact slice, with no tower coefficient. -/
theorem grid_error (hn : threshold ≤ N)
    (h : ∀ m : ℕ, m ≤ N-2 → (m = N-2 ∨ stride N ∣ m) →
      discrepancy N m ≤ (N:ℝ) / (log N)^2) :
    totalErr N ≤ 2.00000002 * H N / 10^150 := by
  have hl : 2 ≤ log N := by linarith only [K15.huge hn]
  have hp : 0 < log N := by linarith only [hl]
  have hh : ∀ m : ℕ, m ≤ N-2 → start N ≤ (m:ℝ) →
      discrepancy N m ≤ (3 / 10^160) * N / log N := by
    intro m hm _
    let a := m / stride N * stride N
    let b := min (N-2) (a + stride N)
    have ha : a ≤ m := Nat.div_mul_le_self _ _
    have hb : m ≤ b := by
      apply le_min hm
      have hi := Nat.mod_lt m (stride_pos hn)
      have hj := Nat.mod_add_div m (stride N)
      rw [mul_comm (stride N)] at hj
      unfold a
      omega
    have hd : stride N ∣ a := dvd_mul_left _ _
    have hga := h a (ha.trans hm) (Or.inr hd)
    have hgb := h b (show b ≤ N-2 from min_le_left _ _)
      (by unfold b; rcases min_choice (N-2) (a + stride N) with he|he
          · exact Or.inl he
          · rw [he]; exact Or.inr (dvd_add hd dvd_rfl))
    have hw : (b:ℝ) - a ≤ stride N := by
      rw [sub_le_iff_le_add']
      exact_mod_cast (show b ≤ a + stride N from min_le_right _ _)
    have hgap : ((b:ℝ) - a) * (1 + log N)^2 ≤ (N:ℝ) / (log N)^2 := by
      refine (mul_le_mul_of_nonneg_right (hw.trans (stride_bounds hn).2) (sq_nonneg _)).trans ?_
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity), mul_assoc,
        show (5:ℕ) = 2+3 by decide, pow_add]
      have hsq := (pow_le_pow_left₀ hp.le (by linarith : log N ≤ 1 + log N) 2).trans
        (pow_le_pow_right₀ (by linarith) (by decide : 2 ≤ 3))
      gcongr
    refine le_trans (by linarith only [interpolate hn ha hb,hga,hgb,hgap] :
      discrepancy N m ≤ 3 * ((N:ℝ) / log N ^ 2)) ?_
    field_simp
    have hN : (0:ℝ) < N := by exact_mod_cast zero_lt_one.trans (above hn)
    nlinarith only [K15.huge hn, mul_le_mul_of_nonneg_right (K15.huge hn) hN.le, hN]
  linarith only [flat_error hn (by norm_num) hh, P13.hpos (above hn)]

/-- A reduction by 133 logarithms at unchanged explicit constants, with no
unestimated lower endpoints. The sparse input itself remains a hypothesis. -/
theorem cut3_error (hn : threshold ≤ N) (h : Cut3 N) :
    totalErr N ≤ 2.00000002 * H N / 10^150 := by
  exact grid_error hn fun _ hm hg ↦ sample3 hn h hm hg

theorem count3 (hn : threshold ≤ N) (he : Even N) (h : Cut3 N)
    (hc : Finish67.charge N ≤ 0.608261348718764 * H N ∨
      0.6 * Peak66.pending N + 16.4389292 * Finish67.charge N ≤ 48.26397524965459 * H N) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  have hi := cut3_error hn h
  have hp := P13.hpos (above hn)
  apply Coupled69.pointwise hn he
  rcases hc with hc|hc
  · left
    linarith only [hi,hc,hp]
  · right; left
    unfold Coupled69.cost
    linarith only [hi,hc,hp]

end Article169.R70A17
#print axioms Article169.R70A17.transfer
#print axioms Article169.R70A17.two_scale
#print axioms Article169.R70A17.grid_size
#print axioms Article169.R70A17.sampled_error
#print axioms Article169.R70A17.old_cut_implies_sampled
#print axioms Article169.R70A17.small_error
#print axioms Article169.R70A17.short
#print axioms Article169.R70A17.count
#print axioms Article169.R70A17.early
#print axioms Article169.R70A17.flat_error
#print axioms Article169.R70A17.weaken_cut
#print axioms Article169.R70A17.grid_error
#print axioms Article169.R70A17.cut3_error
#print axioms Article169.R70A17.count3
