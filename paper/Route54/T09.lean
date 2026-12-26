import Route53.Ideal53
import Wider51

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
open scoped Classical
namespace Article169.T09
open Finset Real Weighted Wider51 Filter F20 Kernel53
variable {N q n : ℕ} {c : ℕ → ℝ}

def kernel (i : ℕ) : ℝ := (log (max 2 (i+1) : ℕ))⁻¹
def X (N : ℕ) : ℝ := ∑ i ∈ range (N-2), kernel i
def term (N q n : ℕ) : ℝ :=
  if n ∈ Sift.pool N ∧ n ≡ N [MOD q] then log n else 0
def E (N n q : ℕ) := (∑ i ∈ range n, term N q (i+1)) - (n:ℝ) / q.totient
def delta (N i : ℕ) := kernel i - if i+1 < N-2 then kernel (i+1) else 0

private theorem delta_pos (N i : ℕ) : 0 ≤ delta N i := by
  have hp : (1:ℝ) < (max 2 (i+1) : ℕ) := by exact_mod_cast (show 1 < max 2 (i+1) by omega)
  apply sub_nonneg.mpr
  split
  · simp only [kernel, ← one_div]
    exact one_div_le_one_div_of_le (log_pos hp)
      (log_le_log (zero_lt_one.trans hp) (by exact_mod_cast (show max 2 (i+1) ≤ max 2 (i+1+1) by omega)))
  · exact inv_nonneg.mpr (log_pos hp).le

private theorem delta_mass (N : ℕ) : ∑ i ∈ range (N-2), delta N i ≤ 2 := by
  let f (i : ℕ) := if i < N-2 then kernel i else 0
  have h : (∑ i ∈ range (N-2), delta N i) = -(f (N-2) - f 0) := by
    rw [← sum_range_sub, ← sum_neg_distrib]
    refine sum_congr rfl fun i hi => ?_
    simp only [delta, f, ite_eq_left (mem_range.mp hi), neg_sub]
  rw [h]
  simp only [f, lt_self_iff_false, ↓reduceIte, zero_sub, neg_neg]
  split
  · norm_num [kernel, ← one_div, div_le_iff₀ (by linarith [log_two_gt_d9] : 0 < log 2)]
    linarith only [log_two_gt_d9]
  · norm_num

private theorem shift (n : ℕ) (f : ℕ → ℝ) :
    ∑ i ∈ range n, f (i+1) = ∑ p ∈ Icc 1 n, f p := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih, sum_Icc_succ_top (by omega : 1 ≤ n+1)]

theorem abel (N q : ℕ) :
    realAP N q - X N / q.totient = ∑ i ∈ range (N-2), E N (i+1) q * delta N i := by
  let b (i : ℕ) := term N q (i+1) - 1 / (q.totient : ℝ)
  have h (n : ℕ) : ∑ i ∈ range n, b i = E N n q := by
    simp only [b, E, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, mul_one_div]
  have ht : realAP N q = ∑ i ∈ range (N-2), term N q (i+1) * kernel i := by
    have hs : Sift.pool N ⊆ Icc 1 (N-2) := by
      intro p hp
      obtain ⟨ha,hb,_⟩ := mem_filter.mp hp
      exact mem_Icc.mpr ⟨(mem_filter.mp ha).2.one_le, by omega⟩
    let f (p : ℕ) : ℝ := if p ∈ Sift.pool N ∧ p ≡ N [MOD q] then 1 else 0
    calc
      _ = ∑ p ∈ Sift.pool N, f p := sum_congr rfl fun p hp => by simp [f,hp]
      _ = ∑ p ∈ Icc 1 (N-2), f p := sum_subset hs fun p _ ho => by simp [f,ho]
      _ = _ := by
        rw [← shift]
        refine sum_congr rfl fun i _ => ?_
        unfold term f kernel
        split
        · rename_i h
          have hpr := (mem_filter.mp (mem_filter.mp h.1).1).2
          rw [max_eq_right hpr.two_le, mul_inv_cancel₀ (log_pos (by exact_mod_cast hpr.one_lt)).ne']
        · rw [zero_mul]
  have e := V19.summation_by_parts b kernel (N-2)
  simp_rw [h] at e
  unfold delta
  rw [ht, ← e]
  simp only [b, sub_mul, sum_sub_distrib, X, one_div, inv_mul_eq_div, sum_div]

private theorem removed (hn : 1 < N) (hy : n ≤ N-2) (q : ℕ) :
    |thetaAP n q N - ∑ i ∈ range n, term N q (i+1)| ≤ log N := by
  let s := (Icc 1 n).filter fun p => p ≡ N [MOD q] ∧ p.Prime
  let t := (Icc 1 n).filter fun p => p ∈ Sift.pool N ∧ p ≡ N [MOD q]
  have sub : t ⊆ s := by
    intro p hp
    obtain ⟨ha,hb,hc⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨ha,hc,(mem_filter.mp (mem_filter.mp hb).1).2⟩
  rw [thetaAP, Nat.floor_natCast, shift]
  unfold term
  rw [← sum_filter, ← sum_sdiff_eq_sub sub]
  have he : s \ t ⊆ N.primeFactors.filter (fun p => p ≤ N-2 ∧ p ≡ N [MOD q]) := by
    intro p hp
    obtain ⟨hm,ho⟩ := mem_sdiff.mp hp
    obtain ⟨ha,hb,hc⟩ := mem_filter.mp hm
    have hl := (mem_Icc.mp ha).2.trans hy
    refine mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hc,?_,by omega⟩,hl,hb⟩
    exact by_contra fun hd => ho (mem_filter.mpr ⟨ha,mem_filter.mpr
      ⟨mem_filter.mpr ⟨mem_range.mpr (by omega),hc⟩,by omega,hd⟩,hb⟩)
  have ht := (H02.thetaAP_sub_logAP hn q).2
  rw [H02.thetaAP_sub_logAP_eq hn] at ht
  have pos : ∀ p ∈ N.primeFactors.filter (fun p => p ≤ N-2 ∧ p ≡ N [MOD q]), 0 ≤ log p :=
    fun _ hp => log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).one_le)
  rw [abs_of_nonneg (sum_nonneg fun p hp => pos p (he hp))]
  exact (sum_le_sum_of_subset_of_nonneg he (fun p hp _ => pos p hp)).trans ht

def err (N n q : ℕ) : ℝ := psiAP n q N - (n:ℝ) / q.totient

private theorem crude (hn : 1 < N) (hy : n ≤ N-2) (hq : 1 ≤ q) :
    |err N n q| ≤ 3 * (1 + log N) * tau q * ((N:ℝ) / q) := by
  have hq0 : (0:ℝ) < q := by exact_mod_cast (show 0 < q from hq)
  have hl : 0 ≤ log N := log_nonneg (by exact_mod_cast hn.le)
  have ht : 1 ≤ tau q :=
    (one_le_div (Nat.cast_pos.mpr (Nat.totient_pos.mpr hq) : 0 < (q.totient : ℝ))).mpr
      (Nat.cast_le.mpr (Nat.totient_le q)) |>.trans (H07.totient_bound hq)
  have hm : (n:ℝ) / q.totient ≤ tau q * ((N : ℝ) / q) := by
    calc
      _ ≤ (N : ℝ) / q.totient := div_le_div_of_nonneg_right
        (Nat.cast_le.mpr (hy.trans (Nat.sub_le N 2))) (by positivity)
      _ = ((q : ℝ) / q.totient) * ((N : ℝ) / q) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (H07.totient_bound hq) (by positivity)
  have hp : 0 ≤ psiAP n q N := sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg
  have hs : psiAP n q N ≤ psiAP (x N) q N := by
    simp only [psiAP, x, Nat.floor_natCast]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (Icc_subset_Icc le_rfl hy))
      (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
  unfold err
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg hp, abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)/q.totient)]
  refine (add_le_add (hs.trans (H08.psiAP_le hn hq)) hm).trans ?_
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (by nlinarith only [hl,ht]) (by positivity)

def PrefixBV (N : ℕ) : Prop := ∀ n ≤ N-2,
  (∑ q ∈ slice N, |err N n q|) ≤ (N:ℝ) / (1 + log N)^135

theorem prefix_bv : ∀ᶠ N : ℕ in atTop, PrefixBV N := by
  obtain ⟨B,_,K,h⟩ := LeanLab.PNTPort.BVMax.bombieriVinogradovMax 136 (by norm_num)
  filter_upwards [Wider51.level B, Distribution51.absorb K, eventually_ge_atTop (2:ℕ)]
    with N hq hk hn n hy
  let a := fun q : ℕ => if q.Coprime N then N else 1
  have ha : ∀ q, (a q).Coprime q := by
    intro q
    unfold a
    split
    · exact Nat.Coprime.symm (by assumption)
    exact Nat.coprime_one_left _
  have hny : (n:ℝ) ≤ N := Nat.cast_le.mpr (hy.trans (Nat.sub_le N 2))
  refine le_trans ?_ ((h N (by exact_mod_cast hn) a ha (fun _ => (n:ℝ))
    (fun _ => ⟨Nat.cast_nonneg _,hny⟩)).trans hk)
  have hsub : slice N ⊆ Icc 1 ⌊Real.sqrt N / log N ^ B⌋₊ :=
    (filter_subset _ _).trans (Icc_subset_Icc le_rfl hq)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => abs_nonneg _)
  exact le_of_eq (sum_congr rfl fun q hq => by simp only [err,a,ite_eq_left (mem_filter.mp hq).2]; rfl)

private theorem weighted (hn : 1 < N) (hy : n ≤ N-2) (hb : PrefixBV N)
    (hc : ∀ q ∈ slice N, |c q| ≤ 54 * tau q ^ 3) :
    (∑ q ∈ slice N, |c q| * |err N n q|) ≤ √8748 * N / (1+log N)^3 := by
  have hl : 0 < log N := log_pos (by exact_mod_cast hn)
  have hs : slice N ⊆ Icc 1 N :=
    (filter_subset _ _).trans (Icc_subset_Icc le_rfl (Wider51.limit_le hn.le))
  have hm : (∑ q ∈ slice N, tau q ^ 7 / q) ≤ (1 + log N) ^ 128 := by
    refine le_trans ?_ (G20.divisor_moment N 7)
    exact sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => by unfold tau; positivity
  have hsq : (∑ q ∈ slice N, |c q| ^ 2 * |err N n q|) ≤ 8748 * N * (1+log N)^129 := by
    rw [show 129 = 128 + 1 from rfl, pow_succ', ← mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hm (by positivity))
    rw [mul_sum]
    refine sum_le_sum fun q hq => ?_
    refine (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hc q hq) 2)
      (crude hn hy (mem_Icc.mp (hs hq)).1) (abs_nonneg _) (sq_nonneg _)).trans_eq ?_
    ring
  refine le_of_sq_le_sq ?_ (by positivity)
  refine (H09.cauchy (slice N) c (err N n)).trans ?_
  refine (mul_le_mul hsq (hb n hy) (sum_nonneg fun _ _ => abs_nonneg _) (by positivity)).trans_eq ?_
  rw [show 135 = 129 + 3 * 2 from rfl, pow_add, pow_mul, div_pow, mul_pow,
    sq_sqrt (by norm_num)]
  field_simp

private theorem theta_weighted (hn : threshold ≤ N) (hy : n ≤ N-2) (hb : PrefixBV N)
    (hc : ∀ q ∈ slice N, |c q| ≤ 54 * tau q ^ 3) :
    (∑ q ∈ slice N, |c q| * |E N n q|) ≤ √8748 * N / (1+log N)^3 + H N / 10^150 := by
  have hy' : (n:ℝ) ≤ N := Nat.cast_le.mpr (hy.trans (Nat.sub_le _ _))
  have hp := Wider51.combined (s := slice N) hn (filter_subset _ _) hc
    (fun _ => N) (fun _ => n) (fun _ _ => hy')
  refine le_trans ?_ (add_le_add (weighted (above hn) hy hb hc) hp)
  rw [sum_mul, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun q _ => ?_
  rw [← mul_add, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  rw [E, abs_sub_comm]
  refine (abs_sub_le _ (psiAP n q N) _).trans (add_le_add (abs_sub_comm _ _).le ?_)
  exact (abs_sub_le _ (thetaAP n q N) _).trans (add_le_add le_rfl (removed (above hn) hy q))

/-- Reduction to prefix distribution for the von Mangoldt function. -/
theorem of_prefix_bv (hn : threshold ≤ N) (hb : PrefixBV N)
    (hc : ∀ q ∈ slice N, |c q| ≤ 54 * tau q ^ 3) :
    (∑ q ∈ slice N, |c q| * |realAP N q - X N / q.totient|) ≤
      2 * (√8748 * N / (1+log N)^3 + H N / 10^150) := by
  have hl : 0 < log N := log_pos (by exact_mod_cast (show 1 < N from above hn))
  have hh := P13.hpos (above hn)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (delta_mass N) (by positivity))
  rw [sum_mul]
  simp_rw [abel]
  refine le_trans (sum_le_sum (s := slice N) fun q _ =>
    mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (abs_nonneg (c q))) ?_
  simp only [mul_sum, abs_mul, abs_of_nonneg (delta_pos _ _)]
  rw [sum_comm]
  refine sum_le_sum fun i hi => ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
    (theta_weighted hn (mem_range.mp hi) hb hc) (delta_pos N i))
  rw [mul_sum]
  exact sum_congr rfl fun q _ => by ring

/-- The count is unweighted in the prime variable. The coefficients may vary with N. -/
theorem realAP_bv : ∀ᶠ N : ℕ in atTop, ∀ c : ℕ → ℝ,
    (∀ q ∈ slice N, 0 ≤ c q ∧ c q ≤ 54 * tau q ^ 3) →
    (∑ q ∈ slice N, c q * |realAP N q - X N / q.totient|) ≤
      2 * (√8748 * N / (1+log N)^3 + H N / 10^150) := by
  filter_upwards [prefix_bv, eventually_ge_atTop threshold] with N hb hn c hc
  have hc' : ∀ q ∈ slice N, |c q| ≤ 54 * tau q ^ 3 :=
    fun q h => (abs_of_nonneg (hc q h).1).le.trans (hc q h).2
  exact le_trans (le_of_eq (sum_congr rfl fun q hq => by rw [abs_of_nonneg (hc q hq).1]))
    (of_prefix_bv hn hb hc')

private theorem budget (hn : threshold ≤ N) :
    2 * (√8748 * N / (1+log N)^3 + H N / 10^150) ≤ H N / 10^149 := by
  have hl : 0 < log N := by linarith only [K15.huge hn]
  have hr : √(8748 : ℝ) ≤ 94 := by rw [Real.sqrt_le_iff]; norm_num
  have ht : √(8748 : ℝ) * 10^150 ≤ CN N * log N := by
    have ht := mul_le_mul_of_nonneg_right (Sector.cn N).le hl.le
    linarith only [ht, hr, K15.huge hn]
  have hh := mul_le_mul_of_nonneg_right ht (sq_nonneg (log N))
  have hcn : 0 ≤ CN N := by linarith only [Sector.cn N]
  have hhh := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl.le
    (show log N ≤ 1 + log N by linarith) 3) hcn
  have h1 : √8748 * N / (1+log N)^3 ≤ H N / 10^150 := by
    unfold H
    field_simp
    linarith only [mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg N : (0:ℝ) ≤ N),
      mul_le_mul_of_nonneg_right hhh (Nat.cast_nonneg N : (0:ℝ) ≤ N)]
  linarith only [h1, P13.hpos (above hn)]

theorem realAP_small : ∀ᶠ N : ℕ in atTop, ∀ c : ℕ → ℝ,
    (∀ q ∈ slice N, 0 ≤ c q ∧ c q ≤ 54 * tau q ^ 3) →
    (∑ q ∈ slice N, c q * |realAP N q - X N / q.totient|) ≤ H N / 10^149 := by
  filter_upwards [realAP_bv, eventually_ge_atTop threshold] with N h hn c hc
  exact (h c hc).trans (budget hn)

/-- Changing the common main term costs exactly one multiple of the signed density. -/
theorem signed_transfer : ∀ᶠ N : ℕ in atTop, ∀ (c : ℕ → ℝ) (M : ℝ),
    (∀ q ∈ slice N, |c q| ≤ 54 * tau q ^ 3) →
    |(∑ q ∈ slice N, c q * (realAP N q - M / q.totient)) -
      (X N - M) * (∑ q ∈ slice N, c q / q.totient)| ≤ H N / 10^149 := by
  filter_upwards [prefix_bv, eventually_ge_atTop threshold] with N hb hn c M hc
  rw [mul_sum, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ ((of_prefix_bv hn hb hc).trans (budget hn)))
  refine sum_le_sum fun q _ => le_of_eq ?_
  rw [← abs_mul]
  congr 1
  ring

end Article169.T09
