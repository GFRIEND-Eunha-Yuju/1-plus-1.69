import Margin92

/-! Exact accounting for the two fees in Budget64 and the remaining
angular inequalities. No assertion that the remaining budget is positive. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 5000000
open scoped Classical
namespace Article169.Pooled92
open Real Finset Sift Angle Tables
open Budget64 (rowFee edgeFee balance price)
open Frontier92 (obstruction)
open A90N13 (leftover)
variable {N : ℕ}

def saved (N : ℕ) := 66.841536565540872863 * (H N / log N) +
  23.3191542 * A78N17.plus00 N

def fee (N : ℕ) := 1.528047395792079529 - saved N / H N / 18

theorem rows (hn : threshold ≤ N) (he : Even N) :
    Joint.Pooled N (fee N) ∧ rowFee N < fee N := by
  have hp := P13.hpos (above hn)
  have h : 66.841546145623182611 < (Budget64.S N - saved N) / H N := by
    rw [lt_div_iff₀ hp]
    unfold saved
    linarith only [A92N11.signed hn he]
  rw [sub_div] at h
  have hs : rowFee N < fee N := by
    unfold fee rowFee R
    linarith only [h]
  exact ⟨(Budget64.exact_rows hn _).mpr hs.le,hs⟩

def estimate (N : ℕ) :=
  (obstruction N / 8 - ((leftover N).card:ℝ)) / H N - price

theorem estimate_bounds (hn : threshold ≤ N) (he : Even N) :
    estimate N - 6.41e-21 ≤ edgeFee N ∧ edgeFee N ≤ estimate N + 2.5e-100 := by
  have hp := P13.hpos (above hn)
  have hs := congrArg (Nat.cast (R:=ℝ)) (A90N13.bad_split N)
  rw [Nat.cast_add] at hs
  obtain ⟨hl,hu⟩ := Frontier92.pinpoint hn he
  unfold edgeFee estimate
  constructor
  · rw [le_sub_iff_add_le,le_div_iff₀ hp]
    simp only [sub_mul,add_mul,div_mul_cancel₀ _ hp.ne']
    linarith only [hs,hu]
  · rw [sub_le_iff_le_add,div_le_iff₀ hp]
    simp only [sub_mul,add_mul,div_mul_cancel₀ _ hp.ne']
    linarith only [hs,hl]

def room (N : ℕ) := 1/25000 - 1/10^98 - fee N - (estimate N + 2.5e-100)

theorem more (hn : threshold ≤ N) (he : Even N) :
    room N < balance N := by
  unfold room balance
  linarith only [(rows hn he).2,(estimate_bounds hn he).2]

theorem grouped (hn : threshold ≤ N) (he : Even N)
    (ha : 1/10^98 ≤ room N) (hg : Joint.Groups N (room N)) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  apply Joint.from_groups hn (rows hn he).1 hg
    ((Budget64.exact_edge hn _).mpr (estimate_bounds hn he).2) ha
  unfold room
  linarith

theorem exclusion (hn : threshold ≤ N) (he : Even N)
    (hd : (D b170 N:ℝ) ≤ (3439258:ℝ)/10^12 * H N) :
    room N < 1/10^98 ∨ ¬ Joint.Groups N (room N) := by
  rcases lt_or_ge (room N) (1/10^98) with h|h
  · exact .inl h
  exact .inr fun hg => (grouped hn he h hg).not_ge hd

open Pricing

/-- A single signed sum. The tariff credits can pay across all groups. -/
def cap (N : ℕ) := (P + A + 18 * room N) * H N + J07a.credit N + V17.saving N

theorem margin (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N + (cap N - Top.total N) / 18 < (D b170 N:ℝ) := by
  have hp := P13.hpos (above hn)
  have hx : (R - 18 * fee N) * H N < Budget64.S N := by
    rw [← lt_div_iff₀ hp]
    have hs := (rows hn he).2
    unfold rowFee at hs
    linarith only [hs]
  have ht := Ledger65.invariant N false
  unfold Sharp54.bill at ht
  have hu := Pricing.to_upper hn ((Budget64.exact_edge hn _).mpr (estimate_bounds hn he).2)
  unfold cap room
  linarith only [ht,hx,hu,Ledger65.balance hn false,hp]

theorem total (hn : threshold ≤ N) (he : Even N)
    (h : Top.total N ≤ cap N) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  linarith only [margin hn he,h]

theorem reduced (hn : threshold ≤ N) (he : Even N)
    (h : Credit65.Groups N (room N)) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  apply total hn he
  unfold cap
  linarith only [Credit65.angular hn h,J07a.credit_nonneg N,V17.saving_nonneg N]

theorem statement (h : ∀ N : ℕ, Even N → threshold ≤ N → Top.total N ≤ cap N) :
    Statement312 :=
  fun N he hn => total hn he (h N he hn)

#print axioms margin
#print axioms total
#print axioms reduced
#print axioms statement

#print axioms rows
#print axioms estimate_bounds
#print axioms more
#print axioms grouped
#print axioms exclusion
end Article169.Pooled92
