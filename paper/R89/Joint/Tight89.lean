import B89N05
import B89N10
import B89N12
import B89N14
import B89N15
/-! Couple the improved triangular price and the signed three/four-factor
estimate. The three alternative bounds on the same zero sector are
combined by a minimum, so no refund is paid twice. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 32768
open scoped Classical
namespace Article169.Tight89
open Finset Real
open Close86 (gap)
open A88N14 (unusedError)
open A88N10 (target)
open B89N15 (retained)
open B89N05.Triangle (zero_bill central)
open B89N10 (threeThree angular pool osc)
open Cut87 (bill)
variable {N : ℕ}

def floorPrice (N : ℕ) : ℝ :=
  min (0.397422462 * H N)
    (min (0.397501190616559035 * H N - angular N)
      (0.1987505953082795175 * H N + pool N (osc N)/2) - 0.039 * (threeThree N).card)

def margin (N : ℕ) := 0.397422462 * H N - floorPrice N

theorem margin_nn (N : ℕ) : 0 ≤ margin N := sub_nonneg.mpr (min_le_left _ _)

theorem zero (hn : threshold ≤ N) (he : Even N) :
    bill N (target N) + margin N ≤ 0.397422462 * H N := by
  have h : bill N (target N) ≤ floorPrice N :=
    le_min (zero_bill hn he) (le_sub_iff_add_le.mpr (B89N10.zero_bands hn he))
  unfold margin
  linarith only [h]

def credit (N : ℕ) := margin N + retained N

theorem credit_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ credit N :=
  add_nonneg (margin_nn N) (B89N15.retained_nn hn he)

theorem left (hn : threshold ≤ N) (he : Even N) :
    Close87.left N + credit N ≤ 0.869770537145486861 * H N := by
  unfold credit
  linarith only [B89N15.joint hn he,Reduce88.separate hn he,central hn he,zero hn he]

theorem net (hn : threshold ≤ N) (he : Even N) :
    Close87.net N + credit N ≤ 0.803026554259086861 * H N := by
  have hx : Panel87.remaining N \ C86N04.four N ⊆ A88N04.three N := by
    intro p hp
    obtain ⟨hr,hf⟩ := mem_sdiff.mp hp
    obtain ⟨hl,hu,h⟩ := Panel87.shape hn hr
    refine mem_filter.mpr ⟨hr,?_⟩
    rcases h with h|⟨hb,h|h⟩
    · exact h.2.1
    · exact h
    exact (hf (mem_filter.mpr ⟨mem_filter.mpr ⟨hl,by omega⟩,hb,h.1⟩)).elim
  have hv : bill N (Panel87.remaining N \ C86N04.four N) ≤ bill N (A88N04.three N) :=
    sum_le_sum_of_subset_of_nonneg hx fun p hp _ =>
      (mem_filter.mp (Panel87.shape hn (mem_filter.mp hp).1).1).2.le
  unfold Close87.net credit
  linarith only [B89N15.joint hn he,hv,Cut87.cut N (Panel87.remaining N) (C86N04.four N)
    (filter_subset _ _),zero hn he]

def extra (N : ℕ) :=
  max 0 (max (0.05041641087 * H N - 0.108 * A86N11.countPairs N)
    (0.077794654455294163 * H N + B89N14.rebate N - 0.178 * A86N11.countPairs N))

theorem extra_nn (N : ℕ) : 0 ≤ extra N := le_max_left _ _

theorem lower (hn : threshold ≤ N) (he : Even N) :
    0.30959053326 * H N + unusedError N + extra N < Close87.left N + 0.178 * gap N := by
  unfold extra
  rw [add_max,add_max,max_lt_iff,max_lt_iff]
  exact ⟨by linarith only [B89N12.flat hn he],by linarith only [B89N12.slope hn he],
    by linarith only [B89N14.direct hn he]⟩

def receipts (N : ℕ) := credit N + unusedError N + extra N

theorem refund (hn : threshold ≤ N) (he : Even N) :
    receipts N < 0.560180003885486861 * H N + 0.178 * gap N := by
  unfold receipts
  linarith only [left hn he,lower hn he]

theorem panel (hn : threshold ≤ N) (he : Even N) :
    0.2329065503736 * H N + unusedError N + extra N < Close87.net N + 0.178 * gap N := by
  linarith only [lower hn he,B89N05.paid hn he]

theorem triples (hn : threshold ≤ N) (he : Even N) :
    0.1686550553736 * H N + extra N <
      Bill88.net N (A88N04.three N) + 0.178 * gap N := by
  unfold Bill88.net Bill88.reserve
  linarith only [lower hn he,Reduce88.separate hn he,central hn he,A88N04.quartic hn he]

theorem survivor (hn : threshold ≤ N) (he : Even N) :
    0.091366186588897784 * H N + extra N <
      Bill88.net N (Reduce88.survivor N) + 0.178 * gap N := by
  have h := triples hn he
  unfold Bill88.net at h ⊢
  linarith only [h,Reduce88.remove_prefix hn he]

def due (N : ℕ) := 500 * extra N / 89 + ((B89N05.composites N).card:ℝ) / 2 + 2 * A78N17.plus00 N

theorem due_nn (N : ℕ) : 0 ≤ due N :=
  add_nonneg (add_nonneg (div_nonneg (mul_nonneg (by norm_num) (extra_nn N)) (by norm_num)) (by positivity))
    (mul_nonneg (by norm_num) (A78N17.plus_nonneg N))

theorem density (hn : threshold ≤ N) (he : Even N) :
    0.516366706237087089 * H N + due N < ((Reduce88.survivor N).card:ℝ) + gap N ∧
    0.950573834241032123 * H N + due N < ((A88N04.three N).card:ℝ) + gap N := by
  have hs : A88N04.three N ⊆ Panel87.remaining N := filter_subset _ _
  have ht : Reduce88.survivor N ⊆ Panel87.remaining N := Subset.trans sdiff_subset hs
  have h := triples hn he
  have h' := survivor hn he
  unfold Bill88.net at h h'
  unfold due
  constructor
  · linarith only [h',B89N05.reserve_floor hn he,B89N05.paid_composites hn,
      Reduce88.subset_price hn ht,P13.hpos (above hn)]
  · linarith only [h,B89N05.reserve_floor hn he,B89N05.paid_composites hn,
      Reduce88.subset_price hn hs,P13.hpos (above hn)]

#print axioms density
#print axioms zero
#print axioms net
#print axioms left
#print axioms refund
#print axioms survivor
end Article169.Tight89
