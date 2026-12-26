import Route59.Shift59
import Route59.P08
import Route59.P17

/-! Isolate exactly one first-band divisor with the first three moments.
Both inequalities hold on actual complements. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 5200000
open scoped Classical
namespace Article169.Window59
open Finset Filter Base59 Shift59 Anchor57
open private Article169.BN16.length_le from Route58.N16
variable {N : ℕ}

theorem upper_first (hn : threshold ≤ N) (he : Even N) :
    J12a.bandCount N 0 ≤ 2.433071199945 * H N + 3 * Charge55.totalErr N := by
  have hc : (0:ℝ) ≤ (BE15.budget 0:ℝ) := by
    exact_mod_cast (by decide +kernel : (0:ℚ) ≤ BE15.budget 0)
  have ht : (12.902353:ℝ) * (BE15.budget 0:ℝ) ≤ 2.433071199945 := by
    have h : (12902353:ℚ)/10^6 * BE15.budget 0 ≤ 2433071199945/10^12 := by decide +kernel
    have r := (Rat.cast_le (K := ℝ)).mpr h
    push_cast at r
    linarith only [r]
  refine (Integrated56.price hn he (by decide : 0 < 16)).trans (add_le_add ?_ le_rfl)
  refine (mul_le_mul_of_nonneg_right (Integrated56.product hn he) hc).trans ?_
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right ht (P13.hpos (above hn)).le

theorem isolate (hn : threshold ≤ N) :
    ((Base59.single N).card:ℝ) + 2 *
      (∑ p ∈ V20.survivors N, ((start N p).card.choose 2:ℝ)) ≤
      J12a.bandCount N 0 + 3 * Base58.triples N := by
  have hs : Base59.single N ⊆ (V20.survivors N).filter (fun p => (start N p).card = 1) := by
    intro p hp
    obtain ⟨hm,hk⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨(mem_inter.mp hm).1,hk⟩
  refine le_trans (add_le_add (Nat.cast_le.mpr (card_le_card hs)) le_rfl) ?_
  rw [← sum_boole,← BM13.count,Base58.triples,mul_sum,mul_sum,
    ← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun p hp => ?_
  have hu : (start N p).card ≤ 11 := by
    rw [BN01.card hn hp]
    exact List.count_le_length.trans (Article169.BN16.length_le hp)
  have h : ∀ k : Fin 12, (if k.val = 1 then 1 else 0) + 2 * k.val.choose 2 ≤
      k.val + 3 * k.val.choose 3 := by decide +kernel
  have hm := h ⟨_,Nat.lt_succ_of_le hu⟩
  dsimp only at hm
  split_ifs at hm ⊢ <;> exact_mod_cast hm

theorem upper (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    ((Base59.single N).card:ℝ) < 2.0692325365 * H N := by
  linarith only [isolate hn,upper_first hn he,BP08.explicit_lower hn he,BP17.explicit000 hn he,
    Band55.small_error hn hb,P13.hpos (above hn)]

theorem charge (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    0.5775 * ((Band59.short N).card:ℝ) + shiftedNet N 0.2945 < 1.19498178983 * H N := by
  have h : shiftedNet N 0.2945 ≤ 0.5775 * ((long N).card:ℝ) := by
    rw [shiftedNet,mul_comm,← nsmul_eq_mul,← sum_const]
    refine sum_le_sum fun p hp => ?_
    have hv := (mem_inter.mp (mem_filter.mp (mem_filter.mp hp).1).1).1
    linarith only [BN14.upper hn hv]
  have hc : ((Band59.short N).card:ℝ) + ((long N).card:ℝ) = ((Base59.single N).card:ℝ) := by
    rw [← Nat.cast_add]
    unfold Band59.short long
    simp only [← not_lt]
    exact_mod_cast card_filter_add_card_filter_not (s := Base59.single N)
      (fun p => (N-p).primeFactorsList.length < 3)
  linarith only [upper hn he hb,hc,h,P13.hpos (above hn)]

theorem eventual : ∀ᶠ N : ℕ in atTop, Even N →
    (1.92328131229 * H N < ((Base59.single N).card:ℝ) ∧
      ((Base59.single N).card:ℝ) < 2.0692325365 * H N) ∧
    (0.729741328058 * H N < 0.5775 * ((Band59.short N).card:ℝ) + shiftedNet N 0.2945 ∧
      0.5775 * ((Band59.short N).card:ℝ) + shiftedNet N 0.2945 < 1.19498178983 * H N) := by
  filter_upwards [Prefix54.eventual,eventually_ge_atTop threshold] with N hb hn he
  exact ⟨⟨Shift59.card hn he hb,upper hn he hb⟩,Shift59.residual hn he hb,charge hn he hb⟩

end Article169.Window59
