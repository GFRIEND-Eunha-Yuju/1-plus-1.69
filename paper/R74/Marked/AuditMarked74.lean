import R74MarkedGrid

/-! An independent check of the quantifiers and the distinction between
the standalone refund and the gain in the joint ledger. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 65536
open scoped Classical
namespace Article169.AuditMarked74
open Finset Filter Sift Charge55 R74RefundCredit

def Floor (f : ℕ → ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, Even n → c * H n ≤ f n

theorem floor_iff_gap :
    Floor Third58.refund ↔ Floor (fun N ↦ Base58.triples N - exactThree N) := by
  constructor
  · rintro ⟨c, hc, h⟩
    refine ⟨11 / 8 * c, by positivity, ?_⟩
    filter_upwards [h, eventually_ge_atTop threshold] with N hN hn he
    linarith only [(bounds hn).2.1, hN he]
  · rintro ⟨c, hc, h⟩
    refine ⟨c / 4, by positivity, ?_⟩
    filter_upwards [h, eventually_ge_atTop threshold] with N hN hn he
    linarith only [(bounds hn).1, hN he]

theorem floor_iff_fourth :
    Floor Third58.refund ↔ Floor Quartic70.fourth := by
  constructor
  · rintro ⟨c, hc, h⟩
    refine ⟨c, hc, ?_⟩
    filter_upwards [h, eventually_ge_atTop threshold] with N hN hn he
    exact (hN he).trans (bounds hn).2.2
  · rintro ⟨c, hc, h⟩
    refine ⟨4 / 11 * c, by positivity, ?_⟩
    filter_upwards [h, eventually_ge_atTop threshold] with N hN hn he
    linarith only [fourth_floor hn, hN he]

theorem recovered_floor : Floor recovered := by
  refine ⟨0.0059109393707741, by norm_num, ?_⟩
  filter_upwards [eventually_ge_atTop threshold] with N hn he
  exact (positive_credit hn he).le

/-- Abstract histograms can still saturate the first three moments with
zero refund and zero fourth moment. This is a limitation of these data. -/
theorem saturated {N : ℕ} (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    ∃ w : Fin 4 → ℕ,
      (∀ k : ℕ, k ≤ 3 → (∑ i : Fin 4, w i * i.val.choose k) = R64A01.moment N k) ∧
      (w 3 : ℝ) = Base58.triples N ∧
      0.00749985724538 * H N < (w 3 : ℝ) ∧
      (∑ i : Fin 4, w i * i.val.choose 4) = 0 ∧
      (∑ i : Fin 4, w i * (i.val - 1).choose 3) = 0 := by
  obtain ⟨w, hw, hz⟩ := R64A01.countermodel hn he hb
  have h3 := hw 3 (by decide)
  norm_num [Fin.sum_univ_succ, Nat.choose] at h3
  have e : (w 3 : ℝ) = Base58.triples N := by
    rw [h3]
    simp [R64A01.moment, Base58.triples]
  refine ⟨w, hw, e, ?_, ?_, hz⟩
  · linarith only [e, R71A13.triples hn he, Band55.small_error hn hb, P13.hpos (above hn)]
  · exact sum_eq_zero fun i _ ↦ by rw [Nat.choose_eq_zero_of_lt i.isLt, mul_zero]

example {N : ℕ} (hn : threshold ≤ N) (he : Even N) :
    Quartic70.fourth N ≤ 0.001812725960232 * H N + 3.9 * totalErr N :=
  R74Quartic.bound hn he

example {N : ℕ} (hn : threshold ≤ N) (he : Even N) :
    0.0016401155718475640172 * H N ≤
      11.4294179 * (cap N - Quartic70.fourth N) :=
  R74RefundPooled.joint_credit hn he

example : ∀ᶠ N : ℕ in atTop, Even N →
    Joint.Pooled N 1.70943624297772586 ∧ Budget64.rowFee N ≤ 1.70943624297772586 :=
  R74RefundPooled.eventual

end Article169.AuditMarked74

open Article169 Filter

example : ∀ᶠ N : ℕ in atTop, Even N →
    Joint.Pooled N 1.7094362074748683 ∧ Budget64.rowFee N ≤ 1.7094362074748683 :=
  R74MarkedGrid.eventual

#print axioms Article169.R74Marked.den_pos
#print axioms Article169.R74Marked.cover_nonneg
#print axioms Article169.R74Marked.reciprocal
#print axioms Article169.R74Marked.mark
#print axioms Article169.R74Quartic.layer
#print axioms Article169.R74Quartic.cover_sum
#print axioms Article169.R74Quartic.factor
#print axioms Article169.R74Quartic.integrated
#print axioms Article169.R74Quartic.price
#print axioms Article169.R74Quartic.bound
#print axioms Article169.R74RefundCredit.bounds
#print axioms Article169.R74RefundCredit.fourth_floor
#print axioms Article169.R74RefundCredit.pos_iff_fourth
#print axioms Article169.R74RefundCredit.pos_iff_triples
#print axioms Article169.R74RefundCredit.triples_floor
#print axioms Article169.R74RefundCredit.recovered_lower
#print axioms Article169.R74RefundCredit.positive_credit
#print axioms Article169.R74RefundCredit.refund_upper
#print axioms Article169.R74RefundPooled.joint_credit
#print axioms Article169.R74RefundPooled.net
#print axioms Article169.R74RefundPooled.shared
#print axioms Article169.R74RefundPooled.raw
#print axioms Article169.R74RefundPooled.lower
#print axioms Article169.R74RefundPooled.pooled
#print axioms Article169.R74RefundPooled.eventual
#print axioms Article169.R74RefundPooled.gap
#print axioms Article169.R74RefundPooled.count_of_bill
#print axioms Article169.R74MarkedGrid.shared
#print axioms Article169.R74MarkedGrid.raw
#print axioms Article169.R74MarkedGrid.lower
#print axioms Article169.R74MarkedGrid.pooled
#print axioms Article169.R74MarkedGrid.eventual
#print axioms Article169.R74MarkedGrid.gap
#print axioms Article169.R74MarkedGrid.count_of_bill
#print axioms Article169.AuditMarked74.floor_iff_gap
#print axioms Article169.AuditMarked74.floor_iff_fourth
#print axioms Article169.AuditMarked74.recovered_floor
#print axioms Article169.AuditMarked74.saturated
