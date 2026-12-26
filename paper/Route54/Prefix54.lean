import Wider51

/-! Maximal distribution at every initial segment of the actual prime pool.
The moment argument adapts H08 and I19 to a variable endpoint. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
open scoped Classical
namespace Article169.Prefix54
open Finset Real Weighted F20 Filter Wider51 H08
open ArithmeticFunction hiding log id
variable {N q m : ℕ} {c : ℕ → ℝ} {s : Finset ℕ}

def err (N m q : ℕ) := |psiAP m q N - (m:ℝ) / q.totient|

theorem smaller (hm : m ≤ N-2) (q : ℕ) : psiAP m q N ≤ psiAP (x N) q N := by
  simp only [psiAP,x,Nat.floor_natCast]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (Icc_subset_Icc le_rfl hm))
    (fun _ _ _ => vonMangoldt_nonneg)

theorem psiAP_error_sharp (hm0 : m ≤ N-2) (hn : 1 < N) (hq : 1 ≤ q) :
    |F20.psiAP m q N - (m:ℝ) / q.totient| ≤
      (1 + log N) * tau q * ((N : ℝ) / q) := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q from hq)
  have hL : 0 ≤ log N := log_nonneg (by exact_mod_cast hn.le)
  have ht : 1 ≤ tau q :=
    (one_le_div (Nat.cast_pos.mpr (Nat.totient_pos.mpr hq) : 0 < (q.totient : ℝ))).mpr
      (Nat.cast_le.mpr (Nat.totient_le q)) |>.trans (div_totient_le_tau hq)
  have hm : (m:ℝ) / q.totient ≤ tau q * ((N : ℝ) / q) := by
    calc
      _ ≤ (N : ℝ) / q.totient := div_le_div_of_nonneg_right
        (Nat.cast_le.mpr (hm0.trans (Nat.sub_le N 2))) (Nat.cast_nonneg _)
      _ = ((q : ℝ) / q.totient) * ((N : ℝ) / q) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (div_totient_le_tau hq) (by positivity)
  have hp : 0 ≤ F20.psiAP m q N := sum_nonneg fun _ _ => vonMangoldt_nonneg
  have hx : 0 ≤ (m:ℝ) / q.totient := by positivity
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg hp, abs_of_nonneg hx, add_mul, one_mul, add_mul, add_comm (tau q * _)]
  exact add_le_add (((smaller hm0 q).trans (H08.psiAP_le hn hq)).trans (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_right hL ht) (by positivity))) hm

theorem psiAP_error_le (hm0 : m ≤ N-2) (hn : 1 < N) (hq : 1 ≤ q) (hqn : q ≤ N) :
    |F20.psiAP m q N - (m:ℝ) / q.totient| ≤
      3 * (1 + log N) * tau q * ((N : ℝ) / q) := by
  have hL : 0 ≤ log N := log_nonneg (by exact_mod_cast hn.le)
  have ht : 0 ≤ tau q := Nat.cast_nonneg _
  have hr : 1 ≤ (N : ℝ) / q :=
    (one_le_div (by exact_mod_cast (show 0 < q from hq) : (0 : ℝ) < q)).mpr (Nat.cast_le.mpr hqn)
  exact (psiAP_error_sharp hm0 hn hq).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (by positivity) (by norm_num)) ht)
    (zero_le_one.trans hr))

theorem second_moment (hy : m ≤ N-2) (hn : 1 < N) (hs : s ⊆ Icc 1 N)
    (hc : ∀ q ∈ s, |c q| ≤ 54 * tau q ^ 3) :
    (∑ q ∈ s, |c q| ^ 2 * err N m q) ≤ 8748 * N * (1 + log N) ^ 129 := by
  have hl : 0 < log N := log_pos (by exact_mod_cast hn)
  have hm : (∑ q ∈ s, tau q ^ 7 / q) ≤ (1 + log N) ^ 128 := by
    refine le_trans ?_ (G20.divisor_moment N 7)
    exact sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => by unfold tau; positivity
  calc
    _ ≤ 8748 * N * (1 + log N) * ∑ q ∈ s, tau q ^ 7 / q := by
      rw [mul_sum]
      refine sum_le_sum fun q hq => ?_
      obtain ⟨h₁,h₂⟩ := mem_Icc.mp (hs hq)
      unfold err
      refine (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hc q hq) 2)
        (psiAP_error_le hy hn h₁ h₂) (abs_nonneg _) (sq_nonneg _)).trans_eq ?_
      ring
    _ ≤ 8748 * N * (1 + log N) * (1 + log N) ^ 128 :=
      mul_le_mul_of_nonneg_left hm (by positivity)
    _ = _ := by rw [mul_assoc, ← pow_succ']

/-- Cauchy transfers the slice estimate to the sum of absolute weighted errors. -/
theorem weighted_bv (hy : m ≤ N-2) (hn : 1 < N) (hs : s ⊆ Icc 1 N)
    (hc : ∀ q ∈ s, |c q| ≤ 54 * tau q ^ 3)
    (hb : (∑ q ∈ s, err N m q) ≤ (N : ℝ) / (1 + log N)^135) :
    (∑ q ∈ s, |c q| * err N m q) ≤ √8748 * N / (1 + log N)^3 := by
  have hl : 0 < log N := log_pos (by exact_mod_cast hn)
  refine le_of_sq_le_sq ?_ (by positivity)
  refine (H09.cauchy s c (fun q => psiAP m q N - (m:ℝ) / q.totient)).trans ?_
  refine (mul_le_mul (second_moment hy hn hs hc) hb
    (sum_nonneg fun _ _ => abs_nonneg _) (by positivity)).trans_eq ?_
  rw [show 135 = 129 + 3 * 2 from rfl, pow_add, pow_mul, div_pow, mul_pow,
    sq_sqrt (by norm_num)]
  field_simp


def Uniform (N : ℕ) : Prop := ∀ m : ℕ, m ≤ N-2 →
  (∑ q ∈ slice N, err N m q) ≤ (N : ℝ) / (1 + log N)^135

theorem abs_of_bv (hy : m ≤ N-2) (hn : threshold ≤ N)
    (hc : ∀ q ∈ Icc 1 (capN N), |c q| ≤ 54 * tau q ^ 3) (hb : Uniform N) :
    (∑ q ∈ (Icc 1 (capN N)).filter (fun q => q.Coprime N), |c q| * err N m q) ≤
      H N / 10^140 := by
  have hl : 0 < log N := by linarith only [K15.huge hn]
  have hs : (Icc 1 (capN N)).filter (fun q => q.Coprime N) ⊆ Icc 1 N := by
    intro q hq
    obtain ⟨ha,hb'⟩ := mem_Icc.mp (mem_filter.mp hq).1
    exact mem_Icc.mpr ⟨ha, hb'.trans (limit_le (Nat.le_of_lt (above hn)))⟩
  refine (weighted_bv hy (above hn) hs (fun q hq => hc q (mem_filter.mp hq).1) (hb m hy)).trans ?_
  have hr : √(8748 : ℝ) ≤ 94 := by
    rw [Real.sqrt_le_iff]
    norm_num
  have ht : √(8748 : ℝ) * 10^140 ≤ CN N * log N := by
    have ht := mul_le_mul_of_nonneg_right (Sector.cn N).le hl.le
    linarith only [ht, hr, K15.huge hn]
  have hh := mul_le_mul_of_nonneg_right ht (sq_nonneg (log N))
  have hcn : 0 ≤ CN N := by linarith only [Sector.cn N]
  have hhh := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl.le
    (show log N ≤ 1 + log N by linarith) 3) hcn
  unfold H
  field_simp
  linarith only [mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg N : (0:ℝ) ≤ N),
    mul_le_mul_of_nonneg_right hhh (Nat.cast_nonneg N : (0:ℝ) ≤ N)]
theorem eventual : ∀ᶠ N : ℕ in atTop, Uniform N := by
  obtain ⟨B,_,K,h⟩ := LeanLab.PNTPort.BVMax.bombieriVinogradovMax 136 (by norm_num)
  filter_upwards [level B, Distribution51.absorb K, eventually_ge_atTop (2:ℕ)] with N hq hk hn m hm
  let a := fun q : ℕ => if q.Coprime N then N else 1
  have ha : ∀ q, (a q).Coprime q := by
    intro q
    unfold a
    split
    · exact Nat.Coprime.symm (by assumption)
    exact Nat.coprime_one_left _
  have hy : 0 ≤ (m:ℝ) ∧ (m:ℝ) ≤ (N:ℝ) :=
    ⟨Nat.cast_nonneg _,Nat.cast_le.mpr (hm.trans (Nat.sub_le _ _))⟩
  refine le_trans ?_ ((h N (by exact_mod_cast hn) a ha (fun _ => (m:ℝ)) (fun _ => hy)).trans hk)
  let f := fun q : ℕ => |psiAP ((m:ℝ)) q (a q) - (m:ℝ) / q.totient|
  have hsub : slice N ⊆ Icc 1 ⌊Real.sqrt N / log N ^ B⌋₊ :=
    (filter_subset _ _).trans (Icc_subset_Icc le_rfl hq)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f:=f) hsub fun q _ _ => abs_nonneg _)
  exact le_of_eq (sum_congr rfl fun q hq => by
    simp only [err,f,a,ite_eq_left (mem_filter.mp hq).2])

end Article169.Prefix54
