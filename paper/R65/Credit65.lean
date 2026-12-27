import Rows64

/-! Refund the four vanishing ranks in the angular budget.
Use both nonnegative credits and allow transfer across the three analytic estimates. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 32768
open scoped Classical
namespace Article169.Credit65
open Tables Sift Angle Pricing Finset
variable {N : ℕ} {e : ℝ}

/-- The five surviving ranks and the nineteen nonzero tariff slots can
each use three quarters of the normalized angular fee. -/
def Groups (N : ℕ) (e : ℝ) : Prop :=
  (∀ i : ℕ, 3 ≤ i → i < 8 → reduced N (charge N) i ≤ (p i + 3/4*e) * H N) ∧
  (∀ i : ℕ, i < 19 → Top.feeAP N i ≤ (a i + 3/4*e) * H N)

theorem relax (he : 0 ≤ e) (hn : threshold ≤ N) (h : Joint.Groups N e) :
    Groups N e := by
  have hl (x : ℝ) : (x + 16/25*e) * H N ≤ (x + 3/4*e) * H N :=
    mul_le_mul_of_nonneg_right (by linarith only [he]) (P13.hpos (above hn)).le
  refine ⟨fun i hi hj => (h.1 i hi (by omega)).trans (hl _), fun i hi => ?_⟩
  rw [Top.feeAP,← U20.charge_ap]
  exact (h.2 i hi).trans (hl _)

theorem angular (hn : threshold ≤ N) (h : Groups N e) :
    Top.total N ≤ (P + A + 18*e) * H N := by
  have h₁ := sum_le_sum (s := Ico 3 8) fun i hi =>
    h.1 i (mem_Ico.mp hi).1 (mem_Ico.mp hi).2
  have h₂ := sum_le_sum (s := range 19) fun i hi => h.2 i (mem_range.mp hi)
  have hs : ∑ i ∈ Ico 3 8, p i ≤ P := by
    rw [← p_sum]
    refine sum_le_sum_of_subset_of_nonneg (fun i hi => mem_range.mpr ?_)
      (fun i _ _ => ?_)
    · have := mem_Ico.mp hi
      omega
    · unfold p
      positivity
  have ha : ∑ i ∈ range 19, a i ≤ A := by
    rw [← a_sum]
    exact sum_le_sum_of_subset_of_nonneg (range_mono (by decide))
      (fun i _ _ => by unfold a; positivity)
  have hv : ∑ i ∈ Ico 3 8, reduced N (charge N) i =
      ∑ i ∈ Ico 3 11, reduced N (charge N) i := by
    refine sum_subset (fun i hi => mem_Ico.mpr ⟨(mem_Ico.mp hi).1,
      (mem_Ico.mp hi).2.trans (by decide)⟩) (fun i hi ho => ?_)
    simp only [mem_Ico] at hi ho
    exact Five.vanish N (by omega) (by omega)
  rw [← sum_mul,sum_add_distrib,sum_const, nsmul_eq_mul,
    show (Ico 3 8 : Finset ℕ).card = 5 by decide,Nat.cast_ofNat] at h₁
  rw [← sum_mul,sum_add_distrib,sum_const, nsmul_eq_mul,card_range,Nat.cast_ofNat] at h₂
  rw [Top.total,← hv]
  have hp := (P13.hpos (above hn)).le
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_right hs hp,mul_le_mul_of_nonneg_right ha hp]

/-- All terms are in the units of S, before division by eighteen. -/
def debit (N : ℕ) (six : Bool) :=
  Rows64.deficit N six + (Top.total N - (P+A)*H N) +
  18 * ((OffDiagonal.count N:ℝ) - badCost * H N) - J07a.credit N - V17.saving N

def cap (six : Bool) : ℝ := 18 * (1/25000 - R64A15.feeR six) - 181 / 10^100

theorem caps : 0.00649919354727 ≤ cap false ∧ 0.00002427418002 ≤ cap true := by
  norm_num [cap,R64A15.feeR]

/-- A quantitative pointwise lower bound, with no analytic assumptions. -/
theorem balance (hn : threshold ≤ N) (six : Bool) :
    (3439258:ℝ)/10^12 * H N + (cap six * H N - debit N six) / 18 < (D b170 N:ℝ) := by
  refine lt_of_lt_of_le ?_ (Sharp54.account hn)
  have hr := Rows64.signed_bound N six
  unfold Budget64.S at hr
  unfold cap debit
  linarith only [hr,mul_lt_mul_of_pos_right margin.1 (P13.hpos (above hn))]

theorem count (hn : threshold ≤ N) (six : Bool) (h : debit N six ≤ cap six * H N) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  linarith only [balance hn six,h]

theorem grouped (hn : threshold ≤ N) (six : Bool) {b : ℝ}
    (ha : Groups N e) (he : Upper N b)
    (hd : Rows64.deficit N six + 18 * (e + b) * H N ≤
      cap six * H N + J07a.credit N + V17.saving N) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  apply count hn six
  unfold debit
  linarith only [angular hn ha,to_upper hn he,hd]

theorem standard (hn : threshold ≤ N)
    (h : Rows64.deficit N false ≤ 0.00613919354727 * H N)
    (ha : Groups N (1/10^5)) (he : Upper N (1/10^5)) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  apply grouped hn false ha he
  linarith only [h,mul_le_mul_of_nonneg_right caps.1 (P13.hpos (above hn)).le,
    J07a.credit_nonneg N,V17.saving_nonneg N]

theorem narrow (hn : threshold ≤ N)
    (h : Rows64.deficit N true ≤ 0.00000267418002 * H N)
    (ha : Groups N 0.0000006) (he : Upper N 0.0000006) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  apply grouped hn true ha he
  linarith only [h,mul_le_mul_of_nonneg_right caps.2 (P13.hpos (above hn)).le,
    J07a.credit_nonneg N,V17.saving_nonneg N]

#print axioms relax
#print axioms angular
#print axioms caps
#print axioms balance
#print axioms count
#print axioms grouped
#print axioms standard
#print axioms narrow
end Article169.Credit65
