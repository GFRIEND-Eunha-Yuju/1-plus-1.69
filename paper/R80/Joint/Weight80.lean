import Small80

/-! An explicit average for d/φ(d), using the squarefree expansion and
the quantitative reciprocal-totient series, with no asymptotic constant. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000
open scoped Classical
namespace Article169.Weight80
open Finset LeanLab.PNTPort.BV

theorem count {d Q : ℕ} (hd : 0 < d) :
    (((Icc 1 Q).filter (fun m => d ∣ m)).card : ℝ) ≤ (Q:ℝ) / d := by
  let s := (Icc 1 Q).filter fun m => d ∣ m
  have back {m : ℕ} (hm : m ∈ s) : m/d*d = m := Nat.div_mul_cancel (mem_filter.mp hm).2
  have inj : Set.InjOn (fun m : ℕ => m/d) ↑s := by
    intro a ha b hb he
    exact (back ha).symm.trans ((congrArg (· * d) he).trans (back hb))
  have hi : s.image (fun m => m/d) ⊆ Icc 1 (Q/d) := by
    intro a ha
    obtain ⟨m,hm,rfl⟩ := mem_image.mp ha
    have h := mem_Icc.mp (mem_filter.mp hm).1
    have hd' := Nat.le_of_dvd h.1 (mem_filter.mp hm).2
    exact mem_Icc.mpr ⟨Nat.div_pos hd' hd,Nat.div_le_div_right h.2⟩
  have hh := card_le_card hi
  rw [card_image_of_injOn inj,Nat.card_Icc,Nat.add_sub_cancel] at hh
  apply (le_div_iff₀ (Nat.cast_pos.mpr hd)).mpr
  exact_mod_cast (Nat.le_div_iff_mul_le hd).mp hh

theorem mean (Q : ℕ) :
    ∑ m ∈ Icc 1 Q, (m:ℝ) * (m.totient:ℝ)⁻¹ ≤ 4 * Q := by
  have he (m : ℕ) (hm : m ∈ Icc 1 Q) :
      (m:ℝ) * (m.totient:ℝ)⁻¹ =
        (1:ℝ) * ∑ d ∈ (Icc 1 Q).filter (fun d => True ∧ d ∣ m), sqfTot d := by
    obtain ⟨h1,h2⟩ := mem_Icc.mp hm
    have h0 : m ≠ 0 := Nat.ne_of_gt h1
    have hs : (Icc 1 Q).filter (fun d => True ∧ d ∣ m) = m.divisors := by
      ext d
      simp only [mem_filter,mem_Icc,Nat.mem_divisors,true_and]
      exact ⟨fun h => ⟨h.2,h0⟩, fun h =>
        ⟨⟨Nat.pos_of_dvd_of_pos h.1 h1,(Nat.le_of_dvd h1 h.1).trans h2⟩,h.1⟩⟩
    rw [hs,← one_div,inv_totient_eq h0,← mul_assoc,mul_one_div_cancel (by positivity : (m:ℝ) ≠ 0)]
  rw [sum_congr rfl he,sum_swap_filter (Icc 1 Q) (Icc 1 Q) (fun _ => True)
    (fun d m => d ∣ m) (fun _ => 1) sqfTot,filter_true]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (sum_inv_mul_totient_le Q) (Nat.cast_nonneg Q))
  rw [sum_mul]
  refine sum_le_sum fun d hd => ?_
  rw [sum_const,nsmul_eq_mul,mul_one]
  exact (mul_le_mul_of_nonneg_left (count (mem_Icc.mp hd).1) (sqfTot_nonneg d)).trans_eq (by ring)

#print axioms mean
end Article169.Weight80
