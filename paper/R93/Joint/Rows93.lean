import A93N02
import A93N03
import A93N09
import A93N10

/-! Pointwise combination of the signed 00 remainder, the wide triple
bound, the exact multiplicity correction, and the nineteen prime charges. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 7000000
open scoped Classical
namespace Article169.Rows93
open Finset Real Sift Angle Tables Pricing
open Budget64 (rowFee edgeFee)
open A93N10 (defect hits)
variable {N : ℕ}

theorem signed (hn : threshold ≤ N) (he : Even N) :
    66.841549769099939179 * H N + 66.841549769249988389 * (H N / log N) +
      23.3191542 * A78N17.plus00 N + A93N09.gain N < Budget64.S N := by
  have hs : 0 ≤ B76N17.singleErr N := sum_nonneg fun _ _ => abs_nonneg _
  have h := A93N09.signed hn he
  unfold A86N17.saved at h
  unfold A93N09.gain
  linarith only [h,A86N17.rest_nn hn,hs,A79N17.singleCredit_nonneg N,
    A86N17.pairCredit_nonneg N,A93N03.slack hn he,A93N03.pure_slack hn he,
    P13.hpos (above hn),div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)]

def gain (N : ℕ) := A93N03.gain N + A93N09.gain N

theorem gain_pos (hn : threshold ≤ N) (he : Even N) : 0 < gain N :=
  add_pos_of_pos_of_nonneg (A93N03.gain_pos hn) (A93N09.gain_nn hn he)

theorem lower (hn : threshold ≤ N) (he : Even N) :
    (R - 18 * Pooled92.fee N) * H N + gain N < Budget64.S N := by
  have hp := P13.hpos (above hn)
  have h : (R - 18 * Pooled92.fee N) * H N =
      (R - 18 * 1.528047395792079529) * H N + Pooled92.saved N := by
    unfold Pooled92.fee
    field_simp [hp.ne']
    ring
  rw [h]
  unfold R Pooled92.saved gain A93N03.gain
  linarith only [signed hn he,hp]

def fee (N : ℕ) := Pooled92.fee N - gain N / H N / 18

theorem rows (hn : threshold ≤ N) (he : Even N) :
    Joint.Pooled N (fee N) ∧ rowFee N < fee N ∧ fee N < 1.528047194487815277 := by
  have hp := P13.hpos (above hn)
  have h : R - 18 * Pooled92.fee N < (Budget64.S N - gain N) / H N := by
    rw [lt_div_iff₀ hp]
    linarith only [lower hn he]
  rw [sub_div] at h
  have hs : rowFee N < fee N := by
    unfold rowFee fee
    linarith only [h]
  refine ⟨(Budget64.exact_rows hn _).mpr hs.le,hs,?_⟩
  have h1 : 0.000003623476756568 ≤ gain N / H N := by
    rw [le_div_iff₀ hp]
    unfold gain A93N03.gain
    linarith only [A93N09.gain_nn hn he,div_nonneg hp.le (log_natCast_nonneg N)]
  have h2 : 0 ≤ Pooled92.saved N := add_nonneg
    (mul_nonneg (by norm_num) (div_nonneg hp.le (log_natCast_nonneg N)))
    (mul_nonneg (by norm_num) (A78N17.plus_nonneg N))
  unfold fee Pooled92.fee
  linarith only [h1,div_nonneg h2 hp.le]

def cap (N : ℕ) := Pooled92.cap N + gain N +
  18 * (((hits N).card:ℝ) + 2.5e-100 * H N - defect N)

theorem strict (hn : threshold ≤ N) (he : Even N) :
    Pooled92.cap N + 0.000003623476756568 * H N < cap N := by
  unfold cap gain A93N03.gain
  have hp := P13.hpos (above hn)
  linarith only [A93N09.gain_nn hn he,div_nonneg hp.le (log_natCast_nonneg N),hp,
    (A93N10.defect_bounds hn).2,Nat.cast_nonneg (α:=ℝ) (hits N).card]

theorem margin (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N + (cap N - Top.total N) / 18 < (D b170 N:ℝ) := by
  have hp := P13.hpos (above hn)
  have ht := Ledger65.invariant N false
  unfold Sharp54.bill at ht
  have hu := Pricing.to_upper hn ((Budget64.exact_edge hn _).mpr (le_refl (edgeFee N)))
  have heq : edgeFee N * H N = Pooled92.estimate N * H N + defect N - (hits N).card := by
    rw [A93N10.edge_exact hn,add_mul,div_mul_cancel₀ _ hp.ne',add_sub_assoc]
  unfold cap Pooled92.cap Pooled92.room
  linarith only [ht,lower hn he,hu,heq,Ledger65.balance hn false,hp]

def ranks (N : ℕ) := ∑ i ∈ Ico 3 8, reduced N (charge N) i
def limit (N : ℕ) := cap N + R70A11.refund N - 1.346819149488740 * H N

theorem ranked (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N + (limit N - ranks N) / 18 < (D b170 N:ℝ) := by
  unfold limit ranks
  linarith only [margin hn he,A93N02.total_upper hn he]

#print axioms rows
#print axioms strict
#print axioms ranked
end Article169.Rows93
