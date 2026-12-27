import Recovery67
import R66A12
import R66A13

/-! Pointwise lower estimate with the distribution error left in place.
The routes in Sufficient may be chosen independently for each N. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 6000000
open scoped Classical
namespace Article169.Finish67
open Finset Filter Sift Base59 Charge55
open private Article169.Recovery67.active_extra from Recovery67
variable {N : ℕ}

def spill (N : ℕ) := ∑ p ∈ Base57.clean N \ (active N 3 ∪ active N 4), Recovery67.extra N p

theorem spill_nonneg (hn : threshold ≤ N) : 0 ≤ spill N :=
  sum_nonneg fun _ hp ↦ Recovery67.nonnegative hn (mem_sdiff.mp hp).1

def charge (N : ℕ) := R66A11.rankWeight N 3 + R66A11.rankWeight N 4 - spill N

theorem raw (hn : threshold ≤ N) (he : Even N) :
    0.605701175911909 * H N - 196.8 * totalErr N - charge N <
      ((Band59.short N).card:ℝ) := by
  have h : 0.605701175911909 * H N - 196.8 * totalErr N +
      (∑ p ∈ Base57.clean N, Recovery67.extra N p) < ((BQ19.positive N).card:ℝ) := by
    have hc := Recovery67.clean hn he
    rw [BP14.cleanTriples] at hc
    simp only [Recovery67.extra,sum_sub_distrib,← mul_sum]
    linarith only [hc,R66A11.clean_lower hn he,R66A11.accounting N,
      AnchorPrice57.scale hn he,P13.hpos (above hn)]
  have hd : Disjoint (active N 3) (active N 4) := by
    refine disjoint_left.mpr fun p hp hq ↦ ?_
    have h3 := (mem_filter.mp hp).2
    have h4 := (mem_filter.mp hq).2
    omega
  have hs (j : ℕ) : active N j ⊆ Base57.clean N := fun _ hp ↦
    (mem_filter.mp (mem_filter.mp (R64A06.active_positive hp)).1).1
  rw [charge,spill,sum_sdiff_eq_sub (union_subset (hs 3) (hs 4)),sum_union hd,
    Article169.Recovery67.active_extra hn,Article169.Recovery67.active_extra hn]
  linarith only [h,BQ19.support_card hn]

theorem short (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    0.605701175911908 * H N - charge N < ((Band59.short N).card:ℝ) := by
  linarith only [raw hn he,Band55.small_error hn hb,P13.hpos (above hn)]

theorem count (hn : threshold ≤ N) (he : Even N) {b : ℝ}
    (hb : Band59.index ≤ b)
    (h : charge N + 196.8 * totalErr N ≤ 0.605697736653909 * H N) :
    (3439258:ℝ)/10^12 * H N < (D b N:ℝ) := by
  exact lt_of_lt_of_le (by linarith only [h,raw hn he])
    (Nat.cast_le.mpr (Band59.lower_count hn hb))

theorem eventual : ∀ᶠ N : ℕ in atTop, Even N →
    0.605701175911908 * H N - charge N < ((Band59.short N).card:ℝ) ∧
    ((Band59.short N).card:ℝ) ≤ (D b170 N:ℝ) ∧
    ((Band59.short N).card:ℝ) ≤ (D 0.11731845 N:ℝ) := by
  filter_upwards [Prefix54.eventual,eventually_ge_atTop threshold] with N hb hn he
  exact ⟨short hn he hb, Nat.cast_le.mpr (Band59.lower_count hn (by norm_num [Band59.index,b170])),
    Nat.cast_le.mpr (Band59.lower_count hn le_rfl)⟩

def Relief (N : ℕ) : Prop :=
  charge N ≤ 0.605697736653908 * H N ∨
  R66A12.cost N ≤ 0.1633820514108474245 * H N + BP19.tailLoss N +
    BP19.clippedLoss N 3 + BP19.clippedLoss N 4 ∨
  R66A13.rows N (R66A13.price N) + (∑ p ∈ active N 4, R66A13.net N p) ≤
    0.1633820514108474245 * H N + R66A13.credit N ∨
  R66A15.low N ≤ 0.082611999048811199231940 * H N + R66A15.surplus N +
    (0.4725 + 100/1149) * ((Band59.short N).card:ℝ) ∨
  Strong66.Relief N

theorem count_of_relief (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N)
    (h : Relief N) : (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  rcases h with h|h|h|h|h
  · exact lt_of_lt_of_le (by linarith only [h,short hn he hb])
      (Nat.cast_le.mpr (Band59.lower_count hn (by norm_num [Band59.index,b170])))
  · linarith only [h,R66A12.balance hn he hb]
  · exact R66A13.count hn he hb h
  · exact R66A15.count_of_balance hn he hb h
  · exact Strong66.count_of_relief hn he hb h

def Sufficient (N : ℕ) : Prop :=
  charge N + 196.8 * totalErr N ≤ 0.605697736653909 * H N ∨
  Peak66.pending N + 447.9181236 * totalErr N ≤ 63.549613211253 * H N ∨
  (Explicit64.Cut N ∧ Relief N)

theorem point (hn : threshold ≤ N) (he : Even N) (h : Sufficient N) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  rcases h with h|h|⟨hc,hr⟩
  · exact count hn he (by norm_num [Band59.index,b170]) h
  · exact Ledger65.count hn (Strong66.paid hn he h)
  · exact count_of_relief hn he (Explicit64.from_cut hn hc) hr

theorem eventual_count (h : ∀ᶠ N : ℕ in atTop, Even N → Relief N) :
    ∀ᶠ N : ℕ in atTop, Even N → (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  filter_upwards [h,Prefix54.eventual,eventually_ge_atTop threshold] with N hh hb hn he
  exact count_of_relief hn he hb (hh he)

def Printed : Prop := ∀ N : ℕ, Even N → threshold ≤ N → Sufficient N

theorem printed_count (h : Printed) : Statement312 :=
  fun N he hn ↦ point hn he (h N he hn)

theorem printed_integer (h : Printed) (N : ℕ) (he : Even N) (hn : E 7 14000 ≤ N) :
    ∃ p r q : ℕ, p.Prime ∧ (r = 1 ∨ r.Prime) ∧ q.Prime ∧
      N = p + r*q ∧ r^500000 ≤ q^349999 :=
  integer_conclusion (printed_count h) N he hn

#print axioms raw
#print axioms eventual
#print axioms printed_integer
end Article169.Finish67

