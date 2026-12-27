import Peak66
import Tail66
import R66A11
import R66A14
import R66A18

/-! The last three row credits are part of Tail66.moments. Their combined
lower bound is used once. The unconditional results stop at the residual
equations. The printed count and exponent require a separate estimate. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
open scoped Classical
namespace Article169.Strong66
open Finset Filter Sift Charge55
variable {N : ℕ}

theorem net (hn : threshold ≤ N) (he : Even N) :
    7.903411362219 * H N - 333.4652934 * totalErr N ≤
      BP16.refund N - Base58.weighted N := by
  rw [R64A01.price hn]
  linarith only [Tail66.moments hn, Tail66.reserved hn he, R66A08.anchor hn he,
    R66A08.pair01 hn he, R66A08.pair02 hn he,
    Rect64.pair11 hn he, Rect64.pair12 hn he, Rect64.pair22 hn he,
    R66A10.explicit000 hn he, R66A10.explicit_all hn he,
    BQ14.side_explicit hn he, Fine66.tri01 hn he, Fine66.tri10 hn he,
    Fine66.cube1 hn he, Fine66.tri12 hn he, Fine66.tri20 hn he,
    Fine66.tri21 hn he, P13.hpos (above hn)]

theorem raw (hn : threshold ≤ N) (he : Even N) :
    63.549675117916 * H N + 232.190749692 * (H N / Real.log N) +
      5.3207547 * Third58.refund N - 447.9181236 * totalErr N <
        sumAP N (small N ordinary) (Joint.combined N) := by
  rw [← BP16.ledger hn]
  linarith only [R66A01.root_with_error hn he, R66A03.singles_upper_H hn he,
    net hn he, R66A10.explicit000 hn he, P13.hpos (above hn)]

theorem full (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    63.549675117915 * H N + 232.190749692 * (H N / Real.log N) +
      5.3207547 * Third58.refund N < sumAP N (small N ordinary) (Joint.combined N) := by
  linarith only [raw hn he,Band55.small_error hn hb,P13.hpos (above hn)]

theorem lower (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    63.549675117915 * H N < sumAP N (small N ordinary) (Joint.combined N) := by
  have h : 0 ≤ Third58.refund N := sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  have hl : 0 < Real.log N := by linarith only [K15.huge hn]
  linarith only [full hn he hb,h,div_pos (P13.hpos (above hn)) hl]

theorem pooled (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    Joint.Pooled N 1.710929119554 := by
  refine ⟨(small N ordinary).card, ?_⟩
  rw [Joint.full_lower]
  unfold R
  linarith only [lower hn he hb,P13.hpos (above hn)]

theorem eventual : ∀ᶠ N : ℕ in atTop, Even N →
    63.549675117915 * H N + 232.190749692 * (H N / Real.log N) +
      5.3207547 * Third58.refund N < sumAP N (small N ordinary) (Joint.combined N) ∧
    Joint.Pooled N 1.710929119554 := by
  filter_upwards [Prefix54.eventual, eventually_ge_atTop threshold] with N hb hn he
  exact ⟨full hn he hb,pooled hn he hb⟩

open Peak66 (pending)

/-- This pointwise implication uses no separate distribution hypothesis. -/
theorem paid (hn : threshold ≤ N) (he : Even N)
    (h : pending N + 447.9181236 * totalErr N ≤ 63.549613211253 * H N) :
    Ledger65.Paid N := by
  have hi := Ledger65.invariant N false
  unfold Budget64.S at hi
  unfold Ledger65.Paid
  unfold pending at h
  linarith only [h, hi, raw hn he, mul_lt_mul_of_pos_right margin.2 (P13.hpos (above hn)),
    P13.hpos (above hn)]

theorem paid_of_uniform (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N)
    (h : pending N ≤ 63.549613211252 * H N) : Ledger65.Paid N := by
  apply paid hn he
  linarith only [h,Band55.small_error hn hb,P13.hpos (above hn)]

theorem count (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N)
    (h : pending N ≤ 63.549613211252 * H N) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) :=
  Ledger65.count hn (paid_of_uniform hn he hb h)

theorem eventual_count (h : ∀ᶠ N : ℕ in atTop, Even N →
    pending N ≤ 63.549613211252 * H N) :
    ∀ᶠ N : ℕ in atTop, Even N → (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  filter_upwards [h,Prefix54.eventual,eventually_ge_atTop threshold] with N hh hb hn he
  exact count hn he hb (hh he)

def Estimate : Prop := ∀ N : ℕ, Even N → threshold ≤ N →
  pending N + 447.9181236 * totalErr N ≤ 63.549613211253 * H N

theorem statement (h : Estimate) : Statement312 :=
  Ledger65.statement fun N he hn ↦ paid hn he (h N he hn)

/-- The price that remains when using the independent upper sieve. -/
def savings (N : ℕ) : ℝ :=
  J07a.credit N + V17.saving N + R66A18.netCredit N +
  0.7539307 * R64A09.diagonal N + 5.3207547 * Third58.refund N +
  232.190749692 * (H N / Real.log N)

theorem upper (hn : threshold ≤ N) (he : Even N) :
    pending N + savings N ≤ 185.18223946793 * H N + 769 * totalErr N := by
  unfold Peak66.pending savings Sharp54.bill
  linarith only [R66A18.net_error hn he]

theorem pay_with_savings (hn : threshold ≤ N) (he : Even N)
    (h : 121.632626256677 * H N + 1216.9181236 * totalErr N ≤ savings N) :
    Ledger65.Paid N := by
  apply paid hn he
  linarith only [h, upper hn he]

/-- One may choose the method independently for each even integer. -/
def Relief (N : ℕ) : Prop :=
  pending N ≤ 63.549613211252 * H N ∨
  121.632626256678 * H N ≤ savings N ∨
  R66A11.rankWeight N 3 + R66A11.rankWeight N 4 ≤ 0.604020796653908 * H N ∨
  0.344648006303328800768060 * H N ≤
    (0.4725 + 100/1149) * ((Band59.short N).card : ℝ) + R66A14.remainder N ∨
  Finish64.Relief N

theorem count_of_relief (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N)
    (h : Relief N) : (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  rcases h with h|h|h|h|h
  · exact count hn he hb h
  · apply Ledger65.count hn
    apply pay_with_savings hn he
    linarith only [h,Band55.small_error hn hb,P13.hpos (above hn)]
  · exact R66A11.count_of_weight hn he hb h
  · exact R66A14.count_of_payment hn he hb h
  · exact Finish64.count hn he hb h

/-- Any failure of the count must meet all of these necessary conditions. -/
theorem obstruction (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N)
    (h : (D b170 N:ℝ) ≤ (3439258:ℝ)/10^12 * H N) :
    63.549613211252 * H N < pending N ∧
    savings N < 121.632626256678 * H N ∧
    0.604020796653908 * H N < R66A11.rankWeight N 3 + R66A11.rankWeight N 4 ∧
    (0.4725 + 100/1149) * ((Band59.short N).card : ℝ) + R66A14.remainder N <
      0.344648006303328800768060 * H N ∧ ¬ Finish64.Relief N := by
  have hx : ¬ Relief N := fun k ↦ h.not_gt (count_of_relief hn he hb k)
  unfold Relief at hx
  push Not at hx
  exact hx

def Printed : Prop := ∀ N : ℕ, Even N → threshold ≤ N →
  (pending N + 447.9181236 * totalErr N ≤ 63.549613211253 * H N) ∨
  (Explicit64.Cut N ∧ Relief N)

theorem printed_count (h : Printed) : Statement312 := by
  intro N he hn
  rcases h N he hn with ha|⟨hc,hr⟩
  · exact Ledger65.count hn (paid hn he ha)
  · exact count_of_relief hn he (Explicit64.from_cut hn hc) hr

theorem printed_integer (h : Printed) (N : ℕ) (he : Even N) (hn : E 7 14000 ≤ N) :
    ∃ p r q : ℕ, p.Prime ∧ (r = 1 ∨ r.Prime) ∧ q.Prime ∧
      N = p + r*q ∧ r^500000 ≤ q^349999 :=
  integer_conclusion (printed_count h) N he hn

#print axioms raw
#print axioms eventual
#print axioms paid
#print axioms obstruction
#print axioms printed_integer
end Article169.Strong66
