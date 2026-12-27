import Conductor79

/-! A term of the exact form σ m^β / β is admissible at every node.
We cap it between nodes to retain the integer Lipschitz condition at zero. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000
open scoped Classical
namespace Article169.Power79
open Real Finset A78N12 Modal79
variable {N a c k d : ℕ} {β σ : ℝ}

def value (β σ : ℝ) (m : ℕ) := σ * ((m:ℝ)^β / β)
def cutValue (β : ℝ) (m : ℕ) := min (m:ℝ) ((m:ℝ)^β / β)

theorem step (hβ : 1/2 ≤ β) (hb : β ≤ 1) (ha : a ≤ c) :
    |cutValue β c - cutValue β a| ≤ (c:ℝ) - a := by
  have hp : 0 < β := by linarith
  have hc : (a:ℝ) ≤ c := Nat.cast_le.mpr ha
  unfold cutValue
  have hm := div_le_div_of_nonneg_right (rpow_le_rpow (Nat.cast_nonneg _) hc hp.le) hp.le
  rw [abs_of_nonneg (sub_nonneg.mpr (min_le_min hc hm))]
  by_cases hz : a = 0
  · subst a
    simp only [Nat.cast_zero, Real.zero_rpow hp.ne', zero_div,min_self,sub_zero]
    exact min_le_left _ _
  rcases hc.eq_or_lt with h|h
  · rw [h,sub_self,sub_self]
  have h1 : (1:ℝ) ≤ a := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hz
  obtain ⟨x,hx,hder⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t^β)
    (fun t ↦ β * t^(β-1)) h (by fun_prop) fun t ht ↦
      Real.hasDerivAt_rpow_const (Or.inl (by linarith only [h1,ht.1]))
  have hh := mul_le_mul_of_nonneg_left (rpow_le_one_of_one_le_of_nonpos
    (h1.trans hx.1.le) (sub_nonpos.mpr hb)) hp.le
  rw [hder,mul_one,div_le_iff₀ (sub_pos.mpr h)] at hh
  have ht : (c:ℝ)^β / β - (a:ℝ)^β / β ≤ (c:ℝ)-a := by
    rw [← sub_div, div_le_iff₀ hp,mul_comm]
    exact hh
  rcases min_choice (a:ℝ) ((a:ℝ)^β / β) with hx|hx
  · rw [hx]; exact le_trans (sub_le_sub (min_le_left _ _) le_rfl) le_rfl
  · rw [hx]
    exact (sub_le_sub (min_le_right _ _) le_rfl).trans ht

theorem profile (hβ : 1/2 ≤ β) (hb : β ≤ 1) (hs : |σ| ≤ 1) (N : ℕ) :
    Nodal79.Profile N (fun m ↦ σ * cutValue β m) := by
  have h0 : 0 < β := by linarith
  constructor
  · intro m _
    have hp : 0 ≤ cutValue β m := le_min (Nat.cast_nonneg _) (by positivity)
    rw [abs_mul,abs_of_nonneg hp]
    exact (mul_le_of_le_one_left hp hs).trans (min_le_left _ _)
  intro a c ha _
  rw [← mul_sub,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) hs).trans (step hβ hb ha)

theorem uncut (hβ : 1/2 ≤ β) (hb : β ≤ 1) (hm : 9 ≤ a) :
    cutValue β a = (a:ℝ)^β / β := by
  have h0 : 0 < β := by linarith
  have ha : (9:ℝ) ≤ a := by exact_mod_cast hm
  have hp : 0 < (a:ℝ) := by linarith
  have hl : 2 ≤ log a := by
    rw [le_log_iff_exp_le hp,show (2:ℝ) = 1+1 by norm_num,exp_add]
    exact (mul_self_le_mul_self (exp_pos _).le exp_one_lt_three.le).trans (by linarith)
  have h1 := log_le_sub_one_of_pos (inv_pos.mpr h0)
  rw [log_inv] at h1
  have h2 : β⁻¹ - 1 ≤ 2*(1-β) := by
    field_simp
    nlinarith only [mul_nonneg (sub_nonneg.mpr hβ) (sub_nonneg.mpr hb)]
  apply min_eq_right
  rw [← Real.log_le_log_iff (by positivity) hp,Real.log_div (by positivity) h0.ne',Real.log_rpow hp]
  linarith only [h1,h2,mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hb)]

theorem node_large (hn : threshold ≤ N) (hk : k ≠ 0) : 9 ≤ node N k := by
  have hl := Sector.at_tower hn
  have hp : 0 < log N := by linarith only [hl]
  have hN : 0 < (N:ℝ) := Nat.cast_pos.mpr (zero_lt_one.trans (above hn))
  have he := pow_div_factorial_le_exp (log N) hp.le 3
  rw [exp_log hN] at he
  norm_num [Nat.factorial] at he
  have hh : 3 ≤ mesh N := by
    rw [mesh,le_div_iff₀ (by positivity),Real.le_sqrt (by positivity) (by positivity)]
    linarith only [he,mul_le_mul_of_nonneg_right hl (sq_nonneg (log N)),sq_nonneg (log N)]
  apply le_min
  · have hn' : 11 ≤ N := by
      have : (11:ℝ) ≤ N := by linarith only [log_le_sub_one_of_pos hN,hl]
      exact_mod_cast this
    omega
  apply Nat.le_floor
  have ht : (1:ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk
  have hd := hh.trans (le_mul_of_one_le_left (by linarith : 0 ≤ mesh N) ht)
  push_cast
  nlinarith only [hd]

theorem locate (hn : threshold ≤ N) (he : Even N) (hd : Squarefree d) (hx : 10^20 ≤ d)
    (hβ : 1/2 ≤ β) (hb : β ≤ 1) (hs : |σ| ≤ 1) (h : ¬ Joint.Pooled N 1.699998) :
    ∃ k ∈ Nodes78.indices N, 0.0285 * N / log N < discrepancy N d (value β σ) (node N k) := by
  obtain ⟨k,hk,ht⟩ := Conductor79.locate hn he hd hx (profile hβ hb hs N) h
  refine ⟨k,hk,?_⟩
  have hv : cutValue β (node N k) = (node N k:ℝ)^β / β := by
    by_cases hz : k = 0
    · have hp : 0 < β := by linarith
      simp [node,hz,cutValue,Real.zero_rpow hp.ne']
    exact uncut hβ hb (node_large hn hz)
  simpa only [discrepancy,target,value,hv] using ht

theorem pooled (hn : threshold ≤ N) (he : Even N) (hd : Squarefree d) (hx : 10^20 ≤ d)
    (hβ : 1/2 ≤ β) (hb : β ≤ 1) (hs : |σ| ≤ 1)
    (h : ∀ k ∈ Nodes78.indices N, discrepancy N d (value β σ) (node N k) ≤ 0.0285 * N / log N) :
    Joint.Pooled N 1.699998 ∧ Budget64.rowFee N ≤ 1.699998 := by
  have hj : Joint.Pooled N 1.699998 := by
    by_contra hh
    obtain ⟨k,hk,ht⟩ := locate hn he hd hx hβ hb hs hh
    exact not_lt_of_ge (h k hk) ht
  exact ⟨hj,(Budget64.exact_rows hn _).mp hj⟩

#print axioms profile
#print axioms uncut
#print axioms locate
#print axioms pooled
end Article169.Power79
