import Route55.Single55
import Route55.Double55
import Route55.D01
import Route55.D17
import Route55.D15
import Route55.L11
import Route55.D10
import Route55.D04
import Route55.D16
import Route52.J11a

/-! A positive lower bound for the full signed ordinary sieve. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 6000000
open scoped Classical
namespace Article169.Positive55
open Finset Sift Filter Tables Charge55
variable {N : ℕ}


theorem point {p : ℕ} (hp : p ∈ V20.survivors N) :
    Duo55.value (V20.low N (N-p)) ≤ Tables.units (V20.low N (N-p)) := by
  obtain ⟨hp',hr⟩ := mem_filter.mp hp
  obtain ⟨ha,hb⟩ := mem_filter.mp (mem_filter.mp hp').1
  have hm := Nat.sub_lt (hb.pos.trans (mem_range.mp ha)) hb.pos
  let s := V20.low N (N-p)
  have hi : ∀ i ∈ s, i < 16 := fun _ h => of_decide_eq_true (List.mem_filter.mp h).2
  by_cases h : s.length ≤ 8
  · exact BD01.short s h hi
  have hs : s.Pairwise (· ≤ ·) :=
    (List.pairwise_insertionSort (· ≤ ·) _).sublist List.filter_sublist
  exact BD16.long s hs (by omega) hi (BD16.low_cost hm hr) BD17.nine

theorem ordinary_lower (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    (0.99999999 * 12.89 * 0.993224 - 3/10^139) * H N ≤ ((V20.survivors N).card : ℝ) := by
  have h := Pair54.numeric hn he hb le_rfl (by norm_num [ordinary,shifted] : ordinary ≤ shifted)
    (BL11.density hn he)
    (Four54.at_parameter hn (v:=0.993224) (s:=5.6301) (by norm_num [ordinary]) (by norm_num)
      (by norm_num [ordinary]) (by linarith only [Ux07.ordinary_bound])) (by norm_num) (by norm_num)
  rw [Book52.sift,J11a.rough_eq hn] at h
  exact h

theorem lower (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    34.85502293 * H N < sumAP N (small N ordinary) (Joint.combined N) := by
  refine lt_of_lt_of_le ?_ (BD04.ledger hn fun _ hp => point hp)
  linarith only [ordinary_lower hn he hb,
    BD15.singles_of_density hn he (by norm_num) (BD10.density hn he),Double55.bound hn he,
    Band55.small_error hn hb,P13.hpos (above hn)]

theorem pooled (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    Joint.Pooled N 3.305077 := by
  refine ⟨(small N ordinary).card,?_⟩
  rw [Joint.full_lower]
  unfold R
  linarith only [lower hn he hb,P13.hpos (above hn)]

theorem eventual : ∀ᶠ N : ℕ in atTop, Even N →
    34.85502293 * H N < sumAP N (small N ordinary) (Joint.combined N) ∧
    0 < sumAP N (small N ordinary) (Joint.combined N) ∧ Joint.Pooled N 3.305077 := by
  filter_upwards [Prefix54.eventual,eventually_ge_atTop threshold] with N hb hn he
  have h := lower hn he hb
  exact ⟨h,by linarith only [h,P13.hpos (above hn)],pooled hn he hb⟩

theorem count (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N)
    (h : Sharp54.bill N ≤ 34.85496102 * H N) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  unfold Sharp54.bill at h
  exact lt_of_lt_of_le (by linarith only [h,lower hn he hb,P13.hpos (above hn)])
    (Sharp54.account hn)

theorem eventual_count : ∀ᶠ N : ℕ in atTop, Even N →
    Sharp54.bill N ≤ 34.85496102 * H N → (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  filter_upwards [Prefix54.eventual,eventually_ge_atTop threshold] with N hb hn he
  exact count hn he hb

end Article169.Positive55
