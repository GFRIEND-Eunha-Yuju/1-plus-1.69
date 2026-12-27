import Fine66Bounds
import Pool66
import R66A01
import R66A03
import R66A08
import R66A10

/-! A lower bound for the full, signed, variable-cutoff sieve. We keep
the positive logarithmic correction, the actual refund and the distribution
error visible before passing to sufficiently large even integers. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
open scoped Classical
namespace Article169.Peak66
open Finset Filter Sift Charge55
variable {N : ℕ}

theorem net (hn : threshold ≤ N) (he : Even N) :
    7.673836516245 * H N - 328.6559034 * totalErr N ≤
      BP16.refund N - Base58.weighted N := by
  rw [R64A01.price hn]
  linarith only [Fine66.moments hn, R66A08.anchor hn he,
    R66A08.pair01 hn he, R66A08.pair02 hn he,
    Rect64.pair11 hn he, Rect64.pair12 hn he, Rect64.pair22 hn he,
    R66A10.explicit000 hn he, R66A10.explicit_all hn he,
    BQ14.side_explicit hn he, Fine66.tri01 hn he, Fine66.tri10 hn he,
    Fine66.cube1 hn he, Fine66.tri12 hn he, Fine66.tri20 hn he,
    Fine66.tri21 hn he, P13.hpos (above hn)]

theorem raw (hn : threshold ≤ N) (he : Even N) :
    63.320100271942 * H N + 232.190749692 * (H N / Real.log N) +
      5.3207547 * Third58.refund N - 443.1087336 * totalErr N <
        sumAP N (small N ordinary) (Joint.combined N) := by
  rw [← BP16.ledger hn]
  linarith only [R66A01.root_with_error hn he, R66A03.singles_upper_H hn he,
    net hn he, R66A10.explicit000 hn he, P13.hpos (above hn)]

theorem full (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    63.320100271941 * H N + 232.190749692 * (H N / Real.log N) +
      5.3207547 * Third58.refund N < sumAP N (small N ordinary) (Joint.combined N) := by
  linarith only [raw hn he,Band55.small_error hn hb,P13.hpos (above hn)]

theorem lower (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    63.320100271941 * H N < sumAP N (small N ordinary) (Joint.combined N) := by
  have h : 0 ≤ Third58.refund N := sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  have hl : 0 < Real.log N := by linarith only [K15.huge hn]
  linarith only [full hn he hb,h,div_pos (P13.hpos (above hn)) hl]

theorem pooled (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    Joint.Pooled N 1.723683277664 := by
  refine ⟨(small N ordinary).card, ?_⟩
  rw [Joint.full_lower]
  unfold R
  linarith only [lower hn he hb,P13.hpos (above hn)]

theorem eventual : ∀ᶠ N : ℕ in atTop, Even N →
    63.320100271941 * H N + 232.190749692 * (H N / Real.log N) +
      5.3207547 * Third58.refund N < sumAP N (small N ordinary) (Joint.combined N) ∧
    Joint.Pooled N 1.723683277664 := by
  filter_upwards [Prefix54.eventual, eventually_ge_atTop threshold] with N hb hn he
  exact ⟨full hn he hb,pooled hn he hb⟩

/-- The amount still to be bounded, after the two positive corrections. -/
def pending (N : ℕ) : ℝ :=
  Sharp54.bill N - 5.3207547 * Third58.refund N - 232.190749692 * (H N / Real.log N)

/-- This pointwise implication uses no separate distribution hypothesis. -/
theorem paid (hn : threshold ≤ N) (he : Even N)
    (h : pending N + 443.1087336 * totalErr N ≤ 63.320038365279 * H N) :
    Ledger65.Paid N := by
  have hi := Ledger65.invariant N false
  unfold Budget64.S at hi
  unfold Ledger65.Paid
  unfold pending at h
  linarith only [h, hi, raw hn he, mul_lt_mul_of_pos_right margin.2 (P13.hpos (above hn)),
    P13.hpos (above hn)]

theorem paid_of_uniform (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N)
    (h : pending N ≤ 63.320038365278 * H N) : Ledger65.Paid N := by
  apply paid hn he
  linarith only [h,Band55.small_error hn hb,P13.hpos (above hn)]

theorem count (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N)
    (h : pending N ≤ 63.320038365278 * H N) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) :=
  Ledger65.count hn (paid_of_uniform hn he hb h)

theorem eventual_count (h : ∀ᶠ N : ℕ in atTop, Even N →
    pending N ≤ 63.320038365278 * H N) :
    ∀ᶠ N : ℕ in atTop, Even N → (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  filter_upwards [h,Prefix54.eventual,eventually_ge_atTop threshold] with N hh hb hn he
  exact count hn he hb (hh he)

def Estimate : Prop := ∀ N : ℕ, Even N → threshold ≤ N →
  pending N + 443.1087336 * totalErr N ≤ 63.320038365279 * H N

theorem statement (h : Estimate) : Statement312 :=
  Ledger65.statement fun N he hn ↦ paid hn he (h N he hn)

#print axioms raw
#print axioms eventual
#print axioms paid
#print axioms statement
end Article169.Peak66

