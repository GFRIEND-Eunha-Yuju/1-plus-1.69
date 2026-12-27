import Reduction74
import Coupled69

/-! A coarse grid with two different tolerances. The unweighted transfer, Abel atom,
early range, and monotone interpolation lemmas below are adapted from R70A17
(the prior source is outside the R74 kernel import closure). -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 3000000
open scoped Classical
namespace Article169.Side75A12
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

/-- L = log N. Separating the atom replaces the full Abel mass O(1/L)
by O(log(1+L)/L²) on the late interior. -/
def J (N : ℕ) := log (1 + log N)

private theorem log_facts (hn : threshold ≤ N) :
    0 < log N ∧ 0 < J N ∧ 1000 * J N ≤ log N := by
  have h := Sector.at_tower hn
  unfold J
  exact ⟨by linarith only [h], log_pos (by linarith only [h]),
    by linarith only [h, Sector.log_cut h]⟩

def late (N : ℕ) := (Ico 2 (N-2)).filter fun m : ℕ ↦ start N ≤ (m:ℝ)

theorem interior_mass (hn : threshold ≤ N) :
    ∑ m ∈ late N, diff N m ≤ 6.01 * J N / log N ^ 2 := by
  obtain ⟨hl,hj,_⟩ := log_facts hn
  by_cases hs : (late N).Nonempty
  · let a := (late N).min' hs
    have ha : a ∈ late N := min'_mem _ hs
    obtain ⟨hi,hy⟩ := mem_filter.mp ha
    obtain ⟨ha2,haN⟩ := mem_Ico.mp hi
    have hsub : late N ⊆ Ico a (N-2) := fun m hm ↦ mem_Ico.mpr
      ⟨min'_le _ _ hm, (mem_Ico.mp (mem_filter.mp hm).1).2⟩
    have hsup : Ico a (N-2) ⊆ cuts N := Ico_subset_Ico ha2 (Nat.le_succ _)
    refine (sum_le_sum_of_subset_of_nonneg hsub (fun _ hh _ ↦ pos (hsup hh))).trans ?_
    have ht := telescope haN.le
    rw [sum_Ico_succ_top haN.le] at ht
    have he : 1 / log N ≤ diff N (N-2) := by
      rw [diff, invLog, invLog, ite_eq_left le_rfl, ite_eq_right (by omega), sub_zero]
      exact one_div_le_one_div_of_le
        (log_pos (by exact_mod_cast (show 1 < N-2 by omega)))
        (log_le_log (by exact_mod_cast (show 0 < N-2 by omega)) (Nat.cast_le.mpr (Nat.sub_le _ _)))
    have hN : 0 < (N:ℝ) := by exact_mod_cast zero_lt_one.trans (above hn)
    have h := log_le_log (by unfold start; positivity) hy
    rw [start, log_div hN.ne' (by positivity), log_pow, Nat.cast_ofNat] at h
    change log N - 6 * J N ≤ log a at h
    have hx := late_log hn hy
    have hp : 0 < log a := by linarith only [hl,hx]
    refine le_trans (b := 1 / log a - 1 / log N) (by linarith only [he,ht]) ?_
    field_simp
    linarith only [mul_le_mul_of_nonneg_right h hl.le,
      mul_le_mul_of_nonneg_left hx hj.le, mul_pos hj hl]
  · rw [not_nonempty_iff_eq_empty.mp hs, sum_empty]
    positivity

/-- A constant times N/log(1+log N) on the interior; only the last point pays a log. -/
def allowance (N : ℕ) := 0.00001 * N / J N

theorem separated_error (hn : threshold ≤ N)
    (hEnd : discrepancy N (N-2) ≤ 0.001617 * N / log N)
    (hInt : ∀ m ∈ late N, discrepancy N m ≤ 3 * allowance N) :
    totalErr N ≤ 0.002769 * H N := by
  obtain ⟨hl,hj,_⟩ := log_facts hn
  have hH := P13.hpos (above hn)
  have hb := large hn
  let s := Ico 2 (N-2)
  let P := fun m : ℕ ↦ start N ≤ (m:ℝ)
  have hs : s ⊆ cuts N := Ico_subset_Ico le_rfl (Nat.le_succ _)
  have hcut : cuts N = insert (N-2) s := by
    ext i
    simp only [cuts, s, mem_insert, mem_Ico]
    omega
  have ht := transfer hn
  rw [hcut, sum_insert (by simp [s]), ← sum_filter_add_sum_filter_not s P] at ht
  have h1 : ∑ m ∈ s.filter P, diff N m * discrepancy N m ≤
      0.0001803 * N / log N ^ 2 := by
    refine (sum_le_sum (s := s.filter P) fun m hm ↦
      mul_le_mul_of_nonneg_left (hInt m hm) (pos (hs (mem_filter.mp hm).1))).trans ?_
    rw [← sum_mul]
    refine (mul_le_mul_of_nonneg_right (interior_mass hn)
      (by unfold allowance; positivity : 0 ≤ 3 * allowance N)).trans_eq ?_
    unfold allowance
    field_simp
    ring
  have h2 : ∑ m ∈ s.filter (fun m ↦ ¬ P m), diff N m * discrepancy N m ≤
      2 * (2 * (H N / 10^160)) := by
    have hsub : s.filter (fun m ↦ ¬ P m) ⊆ cuts N := (filter_subset _ _).trans hs
    have hm := (sum_le_sum_of_subset_of_nonneg hsub (fun _ hh _ ↦ pos hh)).trans (small_mass N)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hm (by positivity))
    rw [sum_mul]
    refine sum_le_sum fun m hx ↦ mul_le_mul_of_nonneg_left ?_ (pos (hsub hx))
    exact (early hn (cut_bounds (hsub hx)).2 (le_of_not_ge (mem_filter.mp hx).2)).trans
      (mul_le_mul_of_nonneg_left (cube hn) (by norm_num))
  have he := mul_le_mul (atom hn) hEnd
    (show 0 ≤ discrepancy N (N-2) from sum_nonneg fun _ _ ↦ abs_nonneg _) (by positivity)
  have hc : 1.001 / log N * (0.001617 * N / log N) + 0.0001803 * N / log N ^ 2 ≤
      0.002768 * H N := by
    unfold H
    calc
      _ = 0.001798917 * N / log N ^ 2 := by ring
      _ ≤ (0.002768 * CN N) * N / log N ^ 2 := by
        gcongr
        linarith only [Sector.cn N]
      _ = _ := by ring
  linarith only [ht,h1,h2,he,hc,hH]

/-- Coarse grid. The error from monotone interpolation is bounded by one allowance. -/
def width (N : ℕ) := allowance N / (1 + log N)^2
def step (N : ℕ) := ⌊width N⌋₊

private theorem step_bounds (hn : threshold ≤ N) :
    0 < step N ∧ width N ≤ 2 * step N ∧ (step N:ℝ) ≤ width N := by
  obtain ⟨hl,hj,hj'⟩ := log_facts hn
  have hN : 0 < (N:ℝ) := by exact_mod_cast zero_lt_one.trans (above hn)
  have h : 2 ≤ (N:ℝ) / (1 + log N)^5 := by
    apply (log_le_log_iff (by norm_num) (by positivity)).mp
    rw [log_div hN.ne' (by positivity), log_pow, Nat.cast_ofNat]
    linarith only [Sector.log_cut (Sector.at_tower hn), K15.huge hn, Real.log_two_lt_d9]
  have hw : 2 ≤ width N := by
    refine h.trans ?_
    rw [width, allowance, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : J N ≤ 0.00001 * (1 + log N)^3 := by
      have h2 : 100 ≤ (1 + log N)^2 :=
        le_trans (by norm_num : (100:ℝ) ≤ 10^2)
          (pow_le_pow_left₀ (by norm_num) (by linarith only [K15.huge hn]) 2)
      rw [pow_succ]
      linarith only [mul_le_mul_of_nonneg_right h2 (show 0 ≤ 1 + log N by positivity),hj']
    linarith only [mul_le_mul_of_nonneg_right h1
      (show 0 ≤ (N:ℝ) * (1 + log N)^2 by positivity)]
  unfold step
  refine ⟨Nat.floor_pos.mpr (by linarith only [hw]), ?_, Nat.floor_le (by linarith only [hw])⟩
  linarith only [hw, Nat.lt_floor_add_one (width N)]

theorem grid_size (hn : threshold ≤ N) :
    (((N-2) / step N : ℕ):ℝ) ≤ 200000 * J N * (1 + log N)^2 := by
  have hp : (0:ℝ) < step N := Nat.cast_pos.mpr (step_bounds hn).1
  obtain ⟨hl,hj,_⟩ := log_facts hn
  apply (mul_le_mul_iff_left₀ hp).mp
  have h := (step_bounds hn).2.1
  rw [width, allowance, div_div, div_le_iff₀ (by positivity)] at h
  have hv := (Nat.div_mul_le_self (N-2) (step N)).trans (Nat.sub_le N 2)
  have hw : (((N-2) / step N : ℕ):ℝ) * step N ≤ N := by exact_mod_cast hv
  exact hw.trans (by linarith only [h])

/-- Pointwise BV input on the exact moduli and the single residue N.
The interior indices only need one test per step. No maximum over residues. -/
def Sampled (N : ℕ) : Prop :=
  discrepancy N (N-2) ≤ 0.001617 * N / log N ∧
  ∀ m : ℕ, 0 < m → m < N-2 → step N ∣ m → discrepancy N m ≤ allowance N

private theorem terminal_le (hn : threshold ≤ N) :
    0.001617 * N / log N ≤ allowance N := by
  obtain ⟨hl,hj,hj'⟩ := log_facts hn
  rw [allowance, div_le_div_iff₀ hl hj]
  linarith only [mul_le_mul_of_nonneg_left hj' (Nat.cast_nonneg N : (0:ℝ) ≤ N),
    mul_nonneg (Nat.cast_nonneg N : (0:ℝ) ≤ N) hl.le]

private theorem at_grid (hn : threshold ≤ N) (h : Sampled N)
    (hm : m ≤ N-2) (hg : m = N-2 ∨ step N ∣ m) :
    discrepancy N m ≤ allowance N := by
  rcases hm.eq_or_lt with he|he
  · subst m
    exact h.1.trans (terminal_le hn)
  by_cases hz : m = 0
  · subst m
    have hj := (log_facts hn).2.1
    simp [discrepancy, Prefix54.err, psiAP, allowance]
    positivity
  exact h.2 m (Nat.pos_of_ne_zero hz) he (hg.resolve_left he.ne)

theorem sampled_error (hn : threshold ≤ N) (h : Sampled N) :
    totalErr N ≤ 0.002769 * H N := by
  refine separated_error hn h.1 ?_
  intro m hx
  have hm := (mem_Ico.mp (mem_filter.mp hx).1).2
  let a := m / step N * step N
  let b := min (N-2) (a + step N)
  have ha : a ≤ m := Nat.div_mul_le_self _ _
  have hb : m ≤ b := by
    apply le_min hm.le
    have hi := Nat.mod_lt m (step_bounds hn).1
    have hj := Nat.mod_add_div m (step N)
    rw [mul_comm (step N)] at hj
    unfold a
    omega
  have hd : step N ∣ a := dvd_mul_left _ _
  have hga := at_grid hn h (ha.trans hm.le) (Or.inr hd)
  have hgb := at_grid hn h (show b ≤ N-2 from min_le_left _ _)
    (by unfold b; rcases min_choice (N-2) (a + step N) with he|he
        · exact Or.inl he
        · rw [he]; exact Or.inr (dvd_add hd dvd_rfl))
  have hw : (b:ℝ) - a ≤ step N := by
    rw [sub_le_iff_le_add']
    exact_mod_cast (show b ≤ a + step N from min_le_right _ _)
  have hgap : ((b:ℝ) - a) * (1 + log N)^2 ≤ allowance N := by
    have hl := (log_facts hn).1
    exact (le_div_iff₀ (by positivity : 0 < (1 + log N)^2)).mp
      (hw.trans (step_bounds hn).2.2)
  linarith only [interpolate hn ha hb, hga, hgb, hgap]

theorem pooled (hn : threshold ≤ N) (he : Even N) (h : Sampled N) :
    Joint.Pooled N 1.699998 :=
  Reduction74.pooled_of_error hn he (sampled_error hn h)

/-- Real BV exponent for the old tower coefficient. No change of threshold:
the extra power pays precisely a factor of 620 at the left endpoint. -/
def exponent : ℝ := 2 + log 620 / log (log threshold)

private theorem threshold_log : 620 < log threshold := by
  linarith only [Sector.at_tower (le_refl threshold)]

theorem exponent_range : 2 < exponent ∧ exponent < 3 := by
  have hl := threshold_log
  have hp : 0 < log (log threshold) := log_pos (by linarith only [hl])
  have hh : 0 < log 620 := log_pos (by norm_num)
  have hu : log 620 / log (log threshold) < 1 := by
    rw [div_lt_iff₀ hp, one_mul]
    exact log_lt_log (by norm_num) hl
  unfold exponent
  constructor <;> linarith only [div_pos hh hp, hu]

theorem absorb (hn : threshold ≤ N) {K : ℝ} (hk : K ≤ log threshold) :
    K * N / log N ^ exponent ≤ 0.001617 * N / log N := by
  have ht : 0 < (threshold:ℝ) := by exact_mod_cast zero_lt_one.trans (above le_rfl)
  have h := log_le_log ht (Nat.cast_le.mpr hn)
  have hl := (log_facts hn).1
  have h0 : 0 < log threshold := by linarith only [threshold_log]
  have hp : 0 < log (log threshold) := log_pos (by linarith only [threshold_log])
  have hδ := div_pos (log_pos (by norm_num : (1:ℝ) < 620)) hp
  have hx : 620 ≤ log N ^ (log 620 / log (log threshold)) := by
    refine le_trans ?_ (rpow_le_rpow h0.le h hδ.le)
    apply (log_le_log_iff (by norm_num) (by positivity)).mp
    rw [log_rpow h0, div_mul_cancel₀ _ hp.ne']
  rw [exponent, rpow_add hl, rpow_two, div_le_div_iff₀ (by positivity) hl]
  have hN : 0 < (N:ℝ) := by exact_mod_cast zero_lt_one.trans (above hn)
  linarith only [mul_le_mul_of_nonneg_right (hk.trans h) (mul_pos hN hl).le,
    mul_le_mul_of_nonneg_left hx (mul_pos hN (pow_pos hl 2)).le, mul_pos hN (pow_pos hl 2)]

/-- For the usual BV modulus cutoff it suffices to take Q = floor(√N / log^B N),
B ≤ R64A17.endpoint threshold. Q = capN N is admissible directly. -/
def Window (N Q : ℕ) (K : ℝ) : Prop :=
  ∀ m : ℕ, 0 < m → m ≤ N-2 → (m = N-2 ∨ step N ∣ m) →
    (∑ q ∈ (Icc 1 Q).filter (fun q ↦ q.Coprime N), Prefix54.err N m q) ≤
      K * N / log N ^ exponent

theorem window_sampled (hn : threshold ≤ N) {K : ℝ} {Q : ℕ} (hq : capN N ≤ Q)
    (hk : K ≤ log threshold) (h : Window N Q K) : Sampled N := by
  have hs : slice N ⊆ (Icc 1 Q).filter (fun q ↦ q.Coprime N) :=
    filter_subset_filter _ (Icc_subset_Icc le_rfl hq)
  have ha (m : ℕ) (hp : 0 < m) (hm : m ≤ N-2) (hg : m = N-2 ∨ step N ∣ m) :
      discrepancy N m ≤ 0.001617 * N / log N :=
    (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ ↦ abs_nonneg _)).trans
      ((h m hp hm hg).trans (absorb hn hk))
  have hb := large hn
  exact ⟨ha (N-2) (by omega) le_rfl (Or.inl rfl), fun m hp hm hd ↦
    (ha m hp hm.le (Or.inr hd)).trans (terminal_le hn)⟩

open private Article169.R64A18.log_ten_lower from R64A18

theorem tower_error (hn : threshold ≤ N) {B : ℝ} (hb : B ≤ R64A17.endpoint threshold)
    (h : Window N ⌊Real.sqrt N / log N ^ B⌋₊ (2.302585 * (E 6 14000 : ℝ))) :
    totalErr N ≤ 0.002769 * H N := by
  refine sampled_error hn (window_sampled hn (R64A17.level_bound hb N hn) ?_ h)
  unfold threshold
  rw [E_step 6, Nat.cast_pow, Nat.cast_ofNat, log_pow, mul_comm]
  exact mul_le_mul_of_nonneg_left (by linarith only [Article169.R64A18.log_ten_lower])
    (Nat.cast_nonneg _)

/-- Compare the new hypotheses with the old ones, in the direction of weakening. -/
theorem weaken_cut (hn : threshold ≤ N) (h : Explicit64.Cut N) :
    Window N ⌊Real.sqrt N / log N ^ R64A17.endpoint threshold⌋₊
      (2.302585 * (E 6 14000 : ℝ)) := by
  intro m _ hm _
  have hl : 1 ≤ log N := by linarith only [Sector.at_tower hn]
  exact (h m hm).trans (div_le_div_of_nonneg_left (by positivity)
    (rpow_pos_of_pos (zero_lt_one.trans_le hl) _)
    (rpow_le_rpow_of_exponent_le hl (by linarith only [exponent_range.2])))

theorem weaken_prefix (hn : threshold ≤ N) (h : Prefix54.Uniform N) : Sampled N := by
  have hl : 1000 ≤ log N := by linarith only [Sector.at_tower hn]
  have hp : 0 < log N := by linarith only [hl]
  have h1 : 1 ≤ 1 + log N := by linarith only [hl]
  have ha (m : ℕ) (hm : m ≤ N-2) : discrepancy N m ≤ 0.001617 * N / log N := by
    refine (h m hm).trans ((div_le_div_of_nonneg_left (Nat.cast_nonneg N)
      (by positivity) (pow_le_pow_right₀ h1 (by decide : 2 ≤ 135))).trans ?_)
    rw [div_le_div_iff₀ (by positivity) hp, mul_comm 0.001617, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg N)
    linarith only [mul_le_mul_of_nonneg_right hl hp.le,hp]
  exact ⟨ha _ le_rfl, fun m _ hm _ ↦ (ha m hm.le).trans (terminal_le hn)⟩

open Filter in
theorem eventually_sampled : ∀ᶠ N : ℕ in atTop, Sampled N := by
  filter_upwards [eventually_ge_atTop threshold, Prefix54.eventual] with N hn hb
  exact weaken_prefix hn hb

#print axioms interior_mass
#print axioms separated_error
#print axioms grid_size
#print axioms sampled_error
#print axioms pooled
#print axioms exponent_range
#print axioms tower_error
#print axioms weaken_cut
#print axioms weaken_prefix
#print axioms eventually_sampled
end Article169.Side75A12
