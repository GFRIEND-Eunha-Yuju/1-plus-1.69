import Power79

/-! Remove the lower bound on the modulus when the secondary term
decays sufficiently rapidly, or when the modulus and N are not coprime. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
open scoped Classical
namespace Article169.Decay79
open Finset Real Wider51 Modal79 Power79 A78N12
variable {N m d : ℕ} {β σ : ℝ}

theorem zero (hn : threshold ≤ N) (he : Even N)
    (h : ∀ k ∈ Nodes78.indices N, discrepancy N d (fun _ ↦ 0) (node N k) ≤ 0.0285 * N / log N) :
    Joint.Pooled N 1.699998 ∧ Budget64.rowFee N ≤ 1.699998 := by
  obtain ⟨p,hp,hpr⟩ := Nat.exists_infinite_primes (10^20)
  apply Power79.pooled hn he hpr.squarefree hp (by norm_num : (1:ℝ)/2 ≤ 1) le_rfl
    (by norm_num : |(0:ℝ)| ≤ 1)
  intro k hk
  simpa only [discrepancy,target,value,zero_mul,Bias79.bias,zero_div,ite_self] using h k hk

theorem comparison (hn : threshold ≤ N) (he : Even N) (hd : 0 < d) (hm : m ≤ N)
    (hβ : 1/2 ≤ β) (hs : |σ| ≤ 1) :
    discrepancy N d (fun _ ↦ 0) m ≤ discrepancy N d (value β σ) m +
      0.648042 * (N:ℝ)^β * log N / d.totient := by
  have hp : 0 < β := by linarith
  have hv : |value β σ m| ≤ 2 * (N:ℝ)^β := by
    rw [value,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (m:ℝ)^β / β)]
    refine (mul_le_of_le_one_left (by positivity) hs).trans ?_
    rw [div_le_iff₀ hp]
    linarith only [rpow_le_rpow (Nat.cast_nonneg m) (Nat.cast_le.mpr hm : (m:ℝ) ≤ N) hp.le,
      mul_le_mul_of_nonneg_right hβ (by positivity : 0 ≤ (N:ℝ)^β)]
  have point (q : ℕ) :
      |F20.psiAP m q N - target d (fun _ ↦ 0) m q| ≤
      |F20.psiAP m q N - target d (value β σ) m q| +
        (if d ∣ q then 2 * (N:ℝ)^β * (q.totient:ℝ)⁻¹ else 0) := by
    refine (abs_sub_le (F20.psiAP m q N) (target d (value β σ) m q) _).trans (add_le_add le_rfl ?_)
    unfold target Bias79.bias
    by_cases h : d ∣ q
    · simp only [h,ite_true,zero_div,add_zero,add_sub_cancel_left,abs_div,
        abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) q.totient),← div_eq_mul_inv]
      exact div_le_div_of_nonneg_right hv (Nat.cast_nonneg _)
    simp [h]
  unfold discrepancy
  refine (sum_le_sum (s:=slice N) (fun q _ ↦ point q)).trans ?_
  rw [sum_add_distrib,← sum_filter,← mul_sum]
  refine add_le_add le_rfl ?_
  exact (mul_le_mul_of_nonneg_left (multiple_phi hn he hd)
    (by positivity : 0 ≤ 2 * (N:ℝ)^β)).trans_eq (by ring)

def Decays (N d : ℕ) (β : ℝ) :=
  log (10000 * log N ^ 2 / d.totient) ≤ (1-β) * log N

theorem small (hn : threshold ≤ N) (hd : 0 < d) (hc : Decays N d β) :
    0.648042 * (N:ℝ)^β * log N / d.totient ≤ 0.000065 * N / log N := by
  have hp : 0 < log N := by linarith only [Sector.at_tower hn]
  have hx : 0 < (N:ℝ) := Nat.cast_pos.mpr (zero_lt_one.trans (above hn))
  have ht : 0 < (d.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hd)
  unfold Decays at hc
  rw [log_le_iff_le_exp (by positivity),mul_comm (1-β),← rpow_def_of_pos hx,
    rpow_sub hx,rpow_one] at hc
  rw [div_le_div_iff₀ ht (by positivity)] at hc
  rw [div_le_div_iff₀ ht hp]
  linarith only [hc,mul_nonneg hx.le ht.le]

theorem pooled (hn : threshold ≤ N) (he : Even N) (hd : 0 < d)
    (hβ : 1/2 ≤ β) (hb : β ≤ 1) (hs : |σ| ≤ 1)
    (hc : (Squarefree d ∧ 10^20 ≤ d) ∨ ¬ d.Coprime N ∨ Decays N d β)
    (h : ∀ k ∈ Nodes78.indices N, discrepancy N d (value β σ) (node N k) ≤ 0.028435 * N / log N) :
    Joint.Pooled N 1.699998 ∧ Budget64.rowFee N ≤ 1.699998 := by
  have hl : 0 < log N := by linarith only [Sector.at_tower hn]
  have hle : 0.028435 * N / log N ≤ 0.0285 * N / log N :=
    div_le_div_of_nonneg_right (by linarith only [Nat.cast_nonneg (α:=ℝ) N]) hl.le
  rcases hc with ⟨hf,hg⟩|hnc|hc
  · exact Power79.pooled hn he hf hg hβ hb hs (fun k hk ↦ (h k hk).trans hle)
  · apply zero (d:=d) hn he
    intro k hk
    refine le_trans (le_of_eq ?_) ((h k hk).trans hle)
    refine sum_congr rfl fun q hq ↦ ?_
    have hnd : ¬ d ∣ q := fun hdq ↦ hnc (Nat.Coprime.of_dvd_left hdq (mem_filter.mp hq).2)
    simp only [target,Bias79.bias,hnd,ite_false]
  apply zero (d:=d) hn he
  intro k hk
  have hm : node N k ≤ N := (min_le_left _ _).trans (Nat.sub_le _ _)
  exact (comparison hn he hd hm hβ hs).trans ((add_le_add (h k hk)
    (small hn hd hc)).trans_eq (by ring))

#print axioms zero
#print axioms comparison
#print axioms small
#print axioms pooled
end Article169.Decay79
