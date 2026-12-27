import Single80

/-! A quantitative test of the *same* constants as in Siegel-Walfisz at
exponent eight. The unconditional existence of a pair of constants does
not assert the numerical comparison at the bottom of the interval. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 2500000
open scoped Classical
namespace Article169.Scale80
open Real Filter A78N12 LeanLab.PNTPort
variable {N m : ℕ} {c K : ℝ}

def SW (c K : ℝ) : Prop :=
  ∀ x : ℝ, 2 ≤ x → ∀ q a : ℕ, 1 ≤ q → a.Coprime q → (q:ℝ) ≤ log x ^ 8 →
    |F20.psiAP x q a - x / q.totient| ≤ K * x * exp (-(c * √(log x)))

theorem existence : ∃ c K : ℝ, 0 < c ∧ 0 ≤ K ∧ SW c K := by
  obtain ⟨c,hc,K,h⟩ := PsiChi.siegelWalfisz 8 (by norm_num)
  refine ⟨c,max K 0,hc,le_max_right _ _,?_⟩
  intro x hx q a hq ha hl
  have hm : (q:ℝ) ≤ log x ^ (8:ℝ) := by simpa using hl
  have hb := h x hx q a hq ha hm
  rw [neg_mul] at hb
  exact hb.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)) (exp_pos _).le)

def scale (c K : ℝ) := K * (Nat.factorial 20:ℝ) * 10^30 / (0.053 * c^20)

theorem tail (hc : 0 < c) (hK : 0 ≤ K) (hl : 0 < log m) (hb : scale c K ≤ log m) :
    K * m * exp (-(c * √(log m))) ≤ Single80.tolerance m := by
  have ht := pow_div_factorial_le_exp (c * √(log m)) (by positivity) 20
  rw [mul_pow,show (√(log m))^20 = log m ^ 10 by
    rw [show 20=2*10 by decide,pow_mul,sq_sqrt hl.le]] at ht
  have hfact : (0:ℝ) < Nat.factorial 20 := by exact_mod_cast Nat.factorial_pos _
  have hi := one_div_le_one_div_of_le (by positivity) ht
  rw [one_div] at hi
  rw [exp_neg]
  refine (mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ K * m)).trans ?_
  unfold scale at hb
  unfold Single80.tolerance
  have hm : 0 < (m:ℝ) := by
    by_contra! hh
    rw [le_antisymm hh (Nat.cast_nonneg _),log_zero] at hl
    exact lt_irrefl _ hl
  rw [div_le_iff₀ (by positivity)] at hb
  field_simp
  linarith only [hb]

theorem test (hn : threshold ≤ N) (hc : 0 < c) (hK : 0 ≤ K) (h : SW c K)
    (hb : scale c K ≤ 0.99999 * log N) : Single80.Test N := by
  intro k _ hk q hq
  obtain ⟨hx,hl,_⟩ := Small80.at_node hn hk
  obtain ⟨hq,hbq⟩ := Finset.mem_filter.mp hq
  obtain ⟨hs,ha⟩ := Finset.mem_filter.mp hq
  have hq8 : (q:ℝ) ≤ log (node N k) ^ 8 := by
    refine hbq.trans ?_
    unfold Large80.bound
    rw [pow_succ' _ 7]
    exact mul_le_mul_of_nonneg_right (by linarith only [hl]) (by positivity)
  exact (h (node N k) hx q N (Finset.mem_Icc.mp hs).1 ha.symm hq8).trans
    (tail hc hK (by linarith only [hl]) (hb.trans (A80N05.node_log hn hk)))

theorem eventual : ∀ᶠ N : ℕ in atTop, Single80.Test N := by
  obtain ⟨c,K,hc,hK,h⟩ := existence
  have hh : Tendsto (fun N : ℕ => log N) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop threshold,hh.eventually
    (eventually_ge_atTop (scale c K / 0.99999))] with N hn hl
  exact test hn hc hK h (by change scale c K / 0.99999 ≤ log N at hl; rw [mul_comm]; exact (div_le_iff₀ (by norm_num)).mp hl)

theorem exact_start (hc : 0 < c) (hK : 0 ≤ K) (h : SW c K)
    (hb : scale c K ≤ 0.99999 * E 6 14000) :
    ∀ N : ℕ, Even N → threshold ≤ N →
      Joint.Pooled N 1.699998 ∧ Budget64.rowFee N ≤ 1.699998 := by
  intro N he hn
  exact Single80.pooled hn he (test hn hc hK h
    (hb.trans (mul_le_mul_of_nonneg_left (Level79.tower hn) (by norm_num))))

#print axioms eventual
#print axioms exact_start
end Article169.Scale80
