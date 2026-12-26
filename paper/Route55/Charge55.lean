import Route55.Prime55
import Route55.L04
import Route55.L01

/-! A single weighted error allowance for every low prime label together. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 24576
set_option maxHeartbeats 4500000
open scoped Classical
namespace Article169.Charge55
open Finset Real Sift Thin Kernel53 Ideal53 V20 Ux17 Prime55
variable {N d : ℕ} {D : ℕ → ℝ}

theorem inside (hn : threshold ≤ N) : G19.late N ⊆ Wider51.slice N := by
  intro d hd
  obtain ⟨hp,hc,_,hu⟩ := facts hn hd
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.one_le,Nat.le_floor ?_⟩,hc⟩
  have hN : (1:ℝ) ≤ N := by exact_mod_cast (show 1 < N from above hn).le
  exact hu.le.trans (rpow_le_rpow_of_exponent_le hN (by norm_num))

def totalErr (N : ℕ) := ∑ m ∈ Wider51.slice N, |Ux17.E N m|

theorem tails (hn : threshold ≤ N) (hu : admissible N D) (up : Bool) :
    (∑ d ∈ G19.late N, |test up N d ordinary (D d) (realAP N) -
      center up N d ordinary (D d)|) ≤ totalErr N := by
  let P := (modulus (small N ordinary)).divisors
  let w (x : ℕ × ℕ) := Kernel53.coeff up N ordinary (D x.1) x.2
  let F := fun x : ℕ × ℕ => Nat.lcm x.1 x.2
  let R := (pairs N).filter fun x => w x ≠ 0
  have hi : Set.InjOn F (↑R : Set (ℕ × ℕ)) := (inj hn).mono (filter_subset _ _)
  have ho : 0 < ordinary := by norm_num [ordinary]
  have hsub : R.image F ⊆ Wider51.slice N := by
    intro m hm
    obtain ⟨⟨d,q⟩,hx,rfl⟩ := mem_image.mp hm
    obtain ⟨htq,hw⟩ := mem_filter.mp hx
    obtain ⟨ht,hq⟩ := mem_product.mp htq
    obtain ⟨hd,hc,_,_⟩ := facts hn ht
    have hq' := (Nat.mem_divisors.mp hq).1
    have hpc : (modulus (small N ordinary)).Coprime N :=
      (Sift.coprime (mem_powerset.mpr (Subset.refl _))).symm
    have hqc := Nat.Coprime.of_dvd_left hq' hpc
    change Nat.lcm d q ∈ _
    rw [(Prime55.coprime hn ht hq').lcm_eq_mul]
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hd.pos (Nat.pos_of_mem_divisors hq),
      Nat.le_floor ?_⟩,hc.mul_left hqc⟩
    rw [Nat.cast_mul]
    have hqle := (T17.coeff_bounds (D := D d) hn ho up hq).2 hw
    exact (mul_le_mul_of_nonneg_left hqle.le (Nat.cast_nonneg _)).trans (width_le hn (hu d ht))
  calc
    _ ≤ ∑ x ∈ G19.late N ×ˢ P, |w x * Ux17.E N (F x)| := by
      rw [sum_product]
      refine sum_le_sum fun d hd => ?_
      rw [test_eq (facts hn hd).2.2.1]
      exact abs_sum_le_sum_abs _ _
    _ = ∑ x ∈ R, |w x * Ux17.E N (F x)| := by
      symm
      refine sum_subset (filter_subset _ _) fun x h hx => ?_
      rw [show w x = 0 from not_ne_iff.mp (fun ne => hx (mem_filter.mpr ⟨h,ne⟩)),zero_mul,abs_zero]
    _ ≤ ∑ m ∈ R.image F, |Ux17.E N m| := by
      rw [sum_image hi]
      refine sum_le_sum fun x hx => ?_
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (T17.coeff_bounds (D := D x.1) hn ho up
        (mem_product.mp (mem_filter.mp hx).1).2).1
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => abs_nonneg _

def excess (N : ℕ) (D : ℕ → ℝ) (d : ℕ) :=
  |test true N d ordinary (D d) (realAP N) - price true N d ordinary (D d) (T09.X N)|

theorem error (hn : threshold ≤ N) (he : Even N) (hu : admissible N D) :
    ∑ d ∈ G19.late N, excess N D d ≤ 3 * totalErr N := by
  have h := tails hn hu true
  have hs : (∑ d ∈ G19.late N, |Ux17.E N d|) ≤ totalErr N :=
    sum_le_sum_of_subset_of_nonneg (inside hn) fun _ _ _ => abs_nonneg _
  refine le_trans ?_ (show _ ≤ 3*totalErr N from
    (add_le_add h (mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ) ≤ 2))).trans (by linarith))
  rw [mul_sum,← sum_add_distrib]
  refine sum_le_sum fun d _ => ?_
  refine (abs_sub_le _ (center true N d ordinary (D d)) _).trans (add_le_add le_rfl ?_)
  rw [center,T04.center,add_sub_cancel_left,abs_mul]
  exact mul_le_mul_of_nonneg_right (BL04.beta hn he _) (abs_nonneg _)

def scalar (N : ℕ) (D : ℝ) :=
  T09.X N * (Q11.density (small N ordinary) * Kernel53.factor true N ordinary D)

theorem pointwise (hn : threshold ≤ N) (he : Even N) (hd : d ∈ G19.late N) (D : ℕ → ℝ) :
    S14.count N d ≤ scalar N (D d) / ((d:ℝ)-1) + excess N D d := by
  rw [count_eq]
  refine (Test53.tests hn he (by norm_num [ordinary] : 0 < ordinary) d (D d)).2.trans ?_
  have hv := (abs_le.mp (le_refl (excess N D d))).2
  unfold excess at *
  rw [price, Nat.totient_prime (facts hn hd).1,Nat.cast_sub (facts hn hd).1.one_le,Nat.cast_one,
    div_mul_eq_mul_div] at hv ⊢
  unfold scalar
  linarith only [hv]

end Article169.Charge55
