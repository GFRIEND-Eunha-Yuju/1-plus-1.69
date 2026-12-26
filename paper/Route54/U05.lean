import Route54.T04
import Route54.T05
import Route54.T10
import Route54.Sharp54

/-! Absorb the base-modulus discrepancy with a logarithmic coefficient bound. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000
open scoped Classical
namespace Article169.Ux05
open Finset Filter Real Sift Kernel53 Wider51 Chebyshev
open GoldbachBelowTwo.Sieve GoldbachBelowTwo.Lower170 GoldbachBelowTwo.Lower170.Decomp
attribute [local irreducible] Mertens52.start Mertens52.eps
variable {N : ℕ}

def cost (N : ℕ) := (1 + log N)^2

theorem beta_bound (hn : threshold ≤ N) (he : Even N) {D : ℝ}
    (hw : T04.width N shifted D ≤ (N : ℝ)^(0.4999 : ℝ)) :
    |T04.beta false N shifted D| ≤ 2 * cost N := by
  let w := coeff false N shifted D
  let s := (modulus (small N shifted)).divisors.filter fun q => w q ≠ 0
  have hs : s ⊆ Icc 1 N := by
    intro q hq
    obtain ⟨hm, ha⟩ := mem_filter.mp hq
    have hl := (T04.weights hn he (by norm_num [shifted] : 0 < shifted) false hm ha).2
    exact mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hm,
      (Nat.le_floor (hl.le.trans hw)).trans (limit_le (by have := above hn; omega))⟩
  have hb : |wDensity (small N shifted) gShift w| ≤ cost N := by
    unfold wDensity
    have hdrop : (∑ q ∈ s, w q * gMul gShift q) =
        ∑ q ∈ (modulus (small N shifted)).divisors, w q * gMul gShift q :=
      sum_subset (filter_subset _ _) fun q hq ho => by
        rw [show w q = 0 from Classical.byContradiction fun h => ho (mem_filter.mpr ⟨hq,h⟩), zero_mul]
    unfold modulus at hdrop
    rw [← hdrop]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine le_trans ?_ ((sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ =>
      by unfold G20.tau; positivity)).trans (G20.divisor_moment N 1))
    refine sum_le_sum fun q hq => ?_
    have hpos := (mem_Icc.mp (hs hq)).1
    have hp : 0 < (q:ℝ) := by exact_mod_cast (show 0 < q from hpos)
    have hf := (T05.coeff_support (mem_filter.mp hq).2).2.1
    rw [abs_mul, S09.gMul_gShift hf, abs_of_nonneg (by positivity : 0 ≤ 1 / (q.totient:ℝ)),
      pow_one]
    refine (mul_le_of_le_one_left (by positivity) (T05.coeff_abs _ _ _ _ _)).trans ?_
    rw [le_div_iff₀ hp, mul_comm, mul_one_div]
    exact H08.div_totient_le_tau hpos
  have ht := T10.density_factor hn he (by norm_num [ordinary,shifted] : ordinary ≤ shifted) false D
  have hc : 1 ≤ cost N := one_le_pow₀ (by linarith only [Sector.at_tower hn])
  have ht' : (1:ℝ)/10^10000 ≤ 1 := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1)
    (one_le_pow₀ (by norm_num)) |>.trans (by norm_num)
  unfold T04.beta
  exact (abs_sub _ _).trans ((add_le_add (ht.trans (ht'.trans hc)) hb).trans_eq (two_mul _).symm)

private theorem powers (hn : threshold ≤ N) :
    cost N * (psi N - theta N + log N) ≤ Sector.tiny N := by
  have h := Sector.at_tower hn
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have hp := zero_lt_one.trans hN
  have hl := log_pos hN
  have hs : 1 ≤ √(N:ℝ) := le_sqrt_of_sq_le (by simpa using hN.le)
  have hu : psi N - theta N + log N ≤ 3 * √(N:ℝ) * log N := by
    linarith only [psi_sub_theta_le hN.le, mul_le_mul_of_nonneg_right hs hl.le]
  unfold cost
  refine (mul_le_mul_of_nonneg_left hu (sq_nonneg _)).trans ?_
  rw [Sector.tiny, sqrt_eq_rpow]
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_mul (by positivity) (by positivity), log_pow, log_mul (by positivity) hl.ne',
    log_mul (by norm_num) (by positivity), log_rpow hp, log_div hp.ne' (by positivity), log_pow]
  norm_num only [Nat.cast_ofNat]
  linarith only [h, Sector.log_cut h, log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3),
    log_le_log hl (show log N ≤ 1 + log N by linarith)]

private theorem prefix_bound (hn : threshold ≤ N) (hb : Prefix54.Uniform N)
    {m : ℕ} (hm : m ≤ N-2) :
    cost N * |Pool54.poolLog N m 1 - (m:ℝ) / Nat.totient 1| ≤ 2 * Sector.tiny N := by
  have hN : (1:ℝ) ≤ N := by exact_mod_cast (show 1 < N from above hn).le
  have h1 : 1 ∈ Wider51.slice N := by
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl, Nat.le_floor ?_⟩, Nat.coprime_one_left _⟩
    rw [Nat.cast_one]
    exact Real.one_le_rpow hN (by norm_num)
  have hb' := (single_le_sum (f := Prefix54.err N m) (fun _ _ => abs_nonneg _) h1).trans (hb m hm)
  have hl : 1 ≤ 1 + log N := by linarith only [Sector.at_tower hn]
  have hp : 0 < 1 + log N := zero_lt_one.trans_le hl
  have hc : 0 ≤ cost N := sq_nonneg _
  have hψ : cost N * Prefix54.err N m 1 ≤ Sector.tiny N := by
    refine (mul_le_mul_of_nonneg_left hb' hc).trans ?_
    unfold cost Sector.tiny
    rw [← mul_div_assoc, le_div_iff₀ (by positivity), div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    calc
      _ = (N:ℝ) * (1 + log N)^(2+12 : ℕ) := by rw [pow_add]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hl (by decide)) (Nat.cast_nonneg _)
  have ht := Pool54.thetaAP_sub_logAP hm (above hn) 1
  have hθ := F20.powers_le (Nat.cast_le.mpr (hm.trans (Nat.sub_le _ _)) :
    (m:ℝ) ≤ N) 1 N
  have he : |Pool54.poolLog N m 1 - F20.psiAP m 1 N| ≤ psi N - theta N + log N := by
    rw [abs_sub_comm]
    refine (abs_sub_le _ (F20.thetaAP m 1 N) _).trans (add_le_add hθ ?_)
    rw [abs_of_nonneg ht.1]; exact ht.2
  rw [two_mul]
  refine (mul_le_mul_of_nonneg_left (abs_sub_le _ (F20.psiAP m 1 N) _) hc).trans ?_
  rw [mul_add]
  exact add_le_add ((mul_le_mul_of_nonneg_left he hc).trans (powers hn)) hψ

private theorem mass_gap (hn : threshold ≤ N) : |Abel54.mass N - T04.mass N| ≤ 4 := by
  have h4 : 4 ≤ N := by
    have := above hn
    have hN := Sector.at_tower hn
    by_contra! hh
    have h := log_le_sub_one_of_pos (show (0:ℝ) < N by positivity)
    have h' : (N:ℝ) < 4 := by exact_mod_cast hh
    linarith
  have hx (n : ℕ) : ∑ i ∈ range n, T09.kernel i = T04.mass n := by
    induction n with
    | zero => simp [T04.mass]
    | succ n ih =>
      rw [sum_range_succ, ih, T04.mass, T04.mass, sum_Icc_succ_top (Nat.succ_pos n)]
      simp [T09.kernel, T04.f, one_div]
  have hf (n : ℕ) : |T04.f n| ≤ 2 := by
    have hl := log_le_log (by norm_num : (0:ℝ) < 2) (le_max_left 2 (n:ℝ))
    have ht : 0 < log (max 2 (n:ℝ)) := by linarith [log_two_gt_d9]
    rw [T04.f, abs_of_pos (by positivity), div_le_iff₀ ht]
    linarith [log_two_gt_d9]
  rw [Sharp54.mass_eq h4, T09.X, hx]
  generalize hn' : N - 2 = n
  have he : N = n+1+1 := by omega
  rw [he, T04.mass, T04.mass, sum_Icc_succ_top (Nat.succ_pos (n+1)),
    sum_Icc_succ_top (Nat.succ_pos n), add_assoc, sub_add_cancel_left, abs_neg]
  exact (abs_add_le _ _).trans ((add_le_add (hf _) (hf _)).trans (by norm_num))

/-- At modulus one, the prefix estimate absorbs the two logarithmic factors. -/
theorem base_error (hn : threshold ≤ N) (hb : Prefix54.Uniform N) :
    cost N * |T04.err (realAP N) (T04.mass N) 1| ≤ 8 * Sector.tiny N := by
  have hc : 0 ≤ cost N := sq_nonneg _
  have hcost : cost N ≤ Sector.tiny N :=
    (le_mul_of_one_le_right hc (show 1 ≤ psi N - theta N + log N by
      linarith only [Sector.at_tower hn, theta_le_psi (N:ℝ)])).trans (powers hn)
  have ht := hc.trans hcost
  have ha : cost N * |realAP N 1 - Abel54.mass N / Nat.totient 1| ≤
      2 * (2 * Sector.tiny N) := by
    rw [Abel54.deviation]
    refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) hc).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (Abel54.small_mass N) (by positivity))
    rw [mul_sum, sum_mul]
    refine sum_le_sum fun m hm => ?_
    rw [abs_mul, abs_of_nonneg (Abel54.pos hm), mul_left_comm]
    exact mul_le_mul_of_nonneg_left (prefix_bound hn hb (Abel54.cut_bounds hm).2)
      (Abel54.pos hm)
  simp only [Nat.totient_one, Nat.cast_one, div_one] at ha
  simp only [T04.err, Nat.totient_one, Nat.cast_one, div_one]
  refine (mul_le_mul_of_nonneg_left (abs_sub_le _ (Abel54.mass N) _) hc).trans ?_
  rw [mul_add]
  linarith only [ha, mul_le_mul_of_nonneg_left (mass_gap hn) hc, hcost]

/-- The actual shifted lower test pays a negligible base-modulus error. -/
theorem tiny : ∀ᶠ N : ℕ in atTop, Even N →
    |T04.beta false N shifted ((N:ℝ)^(0.49:ℝ)) *
      T04.err (Kernel53.realAP N) (T04.mass N) 1| ≤ H N / 10^50 := by
  filter_upwards [T04.support, Prefix54.eventual, eventually_ge_atTop threshold]
    with N hs hb hn he
  have hN : (1:ℝ) ≤ N := by exact_mod_cast (show 1 < N from above hn).le
  have hw := hs 1 shifted ((N:ℝ)^(0.49:ℝ)) (by
    rw [Nat.cast_one, one_mul]
    exact max_le (Real.rpow_le_rpow_of_exponent_le hN (by norm_num [shifted])) le_rfl)
  rw [Nat.cast_one, one_mul] at hw
  rw [abs_mul]
  refine (mul_le_mul_of_nonneg_right (beta_bound hn he hw) (abs_nonneg _)).trans ?_
  rw [mul_assoc]
  linarith only [base_error hn hb, Sector.tiny_bound hn, P13.hpos (above hn)]

end Article169.Ux05
