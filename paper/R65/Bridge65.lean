import Ledger65

/-! The former three bounds imply the new pointwise payment condition.
The saved angular fee pays even the last unit of the 181-unit rounding cost. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 3500000
open scoped Classical
namespace Article169.Bridge65
open Tables Angle Pricing Finset
variable {N : ℕ}

theorem scale {e : ℝ} (h : Joint.Groups N e) :
    Credit65.Groups N (64/75*e) := by
  have hs : (3:ℝ)/4*(64/75*e) = 16/25*e := by ring
  refine ⟨fun i hi hj => ?_,fun i hi => ?_⟩
  · rw [hs]
    exact h.1 i hi (by omega)
  · rw [hs,Top.feeAP,← U20.charge_ap]
    exact h.2 i hi

theorem from_groups (hn : threshold ≤ N) {er ea eb : ℝ}
    (hr : Joint.Pooled N er) (ha : Joint.Groups N ea) (hb : Upper N eb)
    (he : 1/10^98 ≤ ea) (hf : er+ea+eb+1/10^98 ≤ 1/25000) :
    Ledger65.Paid N := by
  have hp := P13.hpos (above hn)
  have hx : (R-18*er)*H N ≤ Budget64.S N := by
    rw [← le_div_iff₀ hp]
    have hs := (Budget64.exact_rows hn er).mp hr
    unfold Budget64.rowFee at hs
    linarith only [hs]
  have ht := Ledger65.invariant N false
  unfold Sharp54.bill at ht
  unfold Ledger65.Paid
  linarith only [ht,hx,Credit65.angular hn (scale ha), Pricing.to_upper hn hb,
    mul_le_mul_of_nonneg_right he hp.le, mul_le_mul_of_nonneg_right hf hp.le,
    J07a.credit_nonneg N,V17.saving_nonneg N,hp]

theorem from_joint (h : Joint46) :
    ∀ n : ℕ, Even n → threshold ≤ n → Ledger65.Paid n := by
  intro n he hn
  obtain ⟨_,_,_,hr,ha,hb,hmin,ht⟩ := h n he hn
  exact from_groups hn hr ha hb hmin ht

theorem from_analytic (h : Analytic46) :
    ∀ n : ℕ, Even n → threshold ≤ n → Ledger65.Paid n :=
  from_joint (toJoint46 h)

#print axioms scale
#print axioms from_groups
#print axioms from_joint
#print axioms from_analytic
end Article169.Bridge65
