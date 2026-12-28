import Gap99
import A99N05
import A99N16

/-! A joint bound for switched triples and the angular strip at b170. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 5000000
open scoped Classical
namespace Article169.A100N05
open Finset Real Sift Charge55 Angle Tables Pricing
open A99N05 (central rank clipped tailCost otherSaving)
open B95N20 (outside triples excess)
open Square94 (part)
variable {N : ℕ}

/-- Outside rows not occupied by a central rank-three prime. -/
def unused (N : ℕ) := outside N \ (central N).image (fun q ↦ N-q)

theorem exact_partition (hn : threshold ≤ N) :
    ((unused N).card:ℝ) + (central N).card = (outside N).card := by
  have hi : Set.InjOn (fun q : ℕ ↦ N-q) (central N) := by
    intro x hx y hy h
    have a := (A99N05.prime_left (mem_filter.mp hx).1).2.1
    have b := (A99N05.prime_left (mem_filter.mp hy).1).2.1
    change N-x = N-y at h
    omega
  have hs : (central N).image (fun q ↦ N-q) ⊆ outside N := by
    intro m hm
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hm
    exact A99N05.switched hn hq
  have h := card_sdiff_add_card_eq_card hs
  rw [card_image_of_injOn hi] at h
  exact_mod_cast h

def extra (N : ℕ) := ((unused N).card:ℝ) + A96N10.lost N +
  (B95N20.saving N - A97N05.freed * H N)

theorem extra_floor (hn : threshold ≤ N) (he : Even N) :
    ((unused N).card:ℝ) + A96N10.rebate N + A97N05.price * A94N20.densitySave N +
      B95N20.returned N ≤ extra N := by
  unfold extra
  linarith only [A96N10.rebate_le hn,A97N05.saving_floor hn he]

theorem extra_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ extra N := by
  have h := A96N10.rebate_le hn
  unfold A96N10.rebate at h
  unfold extra
  linarith only [h,A97N05.guaranteed hn he,Nat.cast_nonneg (α:=ℝ) (unused N).card,
    Nat.cast_nonneg (α:=ℝ) (A96N10.bad3 N).card,Nat.cast_nonneg (α:=ℝ) (A96N10.bad4 N).card]

theorem switched (hn : threshold ≤ N) (he : Even N) :
    ((central N).card:ℝ) + extra N < A99N05.room N := by
  have h := A97N05.sharp3 hn he
  unfold B95N20.credit A97N05.C3 at h
  have e : excess N (outside N) + excess N (part N 3) = excess N (triples N) :=
    sum_sdiff (B95N20.inside hn)
  unfold extra A99N05.room
  linarith only [h,exact_partition hn,A96N10.refund_lower hn,e]

/-- Keep the inner-strip improvement before paying for the 18 bad-pair rows. -/
theorem two (hn : threshold ≤ N) (he : Even N) :
    2 * (((A95N02.far N).card:ℝ) + (B b170 N:ℝ) + B95N09.refund N) +
      B95N09.stripBonus N <
      (5.706844817370738595393040715321582 + 5e-150) * H N := by
  unfold B95N09.refund
  linarith only [A95N02.account hn,A93N10.bad_exact hn,(A93N10.defect_bounds hn).2,
    B95N09.mass_split hn he]

/-- Preserve the logarithmic coefficient and the constant term separately
until the 18 angular rows have been paid. -/
def logGain (N : ℕ) := 0.000001501969729532472984 * (H N / log N)

theorem pooled (hn : threshold ≤ N) (he : Even N) :
    (65.495297844795855819472984 - 1e-100) * H N + logGain N + A98N14.returned N + A99N13.gain N <
      18 * (D12 N:ℝ) + Rows93.ranks N := by
  have hs := A99N03.signed_full hn he
  have ht := V17.total_bound hn
  rw [A94N13.total_eq,A94N13.fees] at ht
  have hp := J07a.pooled_upper N
  change (Budget64.S N + J07a.credit N - loss N (W N)) / 18 - (B b170 N:ℝ) ≤ _ at hp
  unfold A94N09.Pool.gain A95N09.Pool.uplift A93N09.gain A94N09.scale at hs
  rw [P01.split b170,Nat.cast_add]
  unfold logGain A98N14.returned A99N13.gain A99N13.diagonal A94N09.scale
  linarith only [hp,ht,A99N13.fees hn he,hs]

def budget (N : ℕ) :=
  13.078370235976527829650812706004776414247 * H N + logGain N +
    A98N14.credit N + A99N13.gain N + 9 * B95N09.stripBonus N

theorem rank3 (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N +
    (budget N - A99N13.tailDebt N - reduced N (charge N) 3) / 18 < (D b170 N:ℝ) := by
  have h := pooled hn he
  rw [P01.split b170,Nat.cast_add,A99N13.rank_eq] at h
  unfold budget A98N14.credit
  linarith only [h,two hn he,P13.hpos (above hn)]

theorem budget_gain (N : ℕ) :
    13.078370235976527824715195143899014414248 * H N + A98N14.credit N + A99N13.gain N +
      4.935617562105761999999e-18 * H N + logGain N ≤ budget N := by
  unfold budget B95N09.stripBonus
  linarith only [le_max_left (0:ℝ) (0.000395427962301061878 * H N +
    B95N09.innerVol * A94N20.densitySave N - B95N09.stripPay N - B95N09.edgeSaving N)]

#print axioms pooled
#print axioms switched
#print axioms rank3

/-- Keep signed central weights, including their negative part below t.
This retains the full debit and only subtracts t on actual switched rows. -/
def shifted (N : ℕ) (t : ℝ) := ∑ q ∈ rank N,
  (V17.positive N (N-q) - A99N05.debit N q - if q ∈ central N then t else 0)

theorem shifted_le (N : ℕ) (t : ℝ) : shifted N t ≤ clipped N t := by
  refine sum_le_sum fun q _ ↦ ?_
  by_cases h : q ∈ central N
  · simp only [ite_eq_left h]
    linarith only [le_max_left (V17.positive N (N-q) - t) 0]
  · simp [h]

theorem shift_eq (N : ℕ) (t : ℝ) :
    reduced N (charge N) 3 - V17.saving N =
      shifted N t + t * (central N).card - otherSaving N := by
  have e : (∑ q ∈ rank N, if q ∈ central N then t else 0) = t * (central N).card := by
    rw [← sum_filter]
    have hf : (rank N).filter (fun q ↦ q ∈ central N) = central N := by
      ext q
      exact mem_filter.trans ⟨And.right,fun h ↦ ⟨(mem_filter.mp h).1,h⟩⟩
    rw [hf,sum_const,nsmul_eq_mul,mul_comm]
  have hr : Rows93.ranks N = reduced N (charge N) 3 + tailCost N :=
    (add_sum_erase (Ico 3 8) (reduced N (charge N)) (by decide : 3 ∈ Ico (3:ℕ) 8)).symm
  rw [shifted,sum_sub_distrib,e]
  linarith only [hr,A99N05.split N]

def allowance (N : ℕ) (t : ℝ) :=
  budget N - V17.saving N + otherSaving N - t * (A99N05.room N - extra N)

def demand (N : ℕ) (t : ℝ) := shifted N t + A99N13.tailDebt N

theorem joint (hn : threshold ≤ N) (he : Even N) (t : ℝ) (ht : 0 ≤ t) :
    (3439258:ℝ)/10^12 * H N + (allowance N t - demand N t) / 18 < (D b170 N:ℝ) := by
  unfold allowance demand
  linarith only [rank3 hn he,shift_eq N t,mul_le_mul_of_nonneg_left (switched hn he).le ht]

/-- Each positive switch price preserves the strip refund AND the remaining
triple refunds. Compare against the R99 clipped estimate in rank-three units. -/
def previous (N : ℕ) (t : ℝ) :=
  13.078370235976527824715195143899014414248 * H N + A98N14.credit N + A99N13.gain N -
    V17.saving N + otherSaving N - t * A99N05.room N - clipped N t - A99N13.tailDebt N

theorem simultaneous (hn : threshold ≤ N) (he : Even N) (t : ℝ) (ht : 0 ≤ t) :
    previous N t + 4.935617562105761999999e-18 * H N + logGain N + 9 * B95N09.stripBonus N +
      t * (((unused N).card:ℝ) + A96N10.rebate N + A97N05.price * A94N20.densitySave N +
        B95N20.returned N) ≤ allowance N t - demand N t := by
  unfold previous allowance demand budget
  linarith only [shifted_le N t,mul_le_mul_of_nonneg_left (extra_floor hn he) ht]

theorem improved (hn : threshold ≤ N) (he : Even N) (t : ℝ) (ht : 0 ≤ t) :
    previous N t < allowance N t - demand N t := by
  have hs : 0 ≤ B95N09.stripBonus N := le_max_left _ _
  have hl : 0 ≤ logGain N := mul_nonneg (by norm_num)
    (div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N))
  unfold previous allowance demand budget
  linarith only [hl,shifted_le N t,mul_nonneg ht (extra_nn hn he),hs,P13.hpos (above hn)]

theorem article (h : ∀ N : ℕ, Even N → threshold ≤ N →
    ∃ t : ℝ, 0 ≤ t ∧ demand N t ≤ allowance N t) : Statement312 := by
  intro N he hn
  obtain ⟨t,ht,hb⟩ := h N he hn
  linarith only [joint hn he t ht,hb]

#print axioms simultaneous
#print axioms improved
#print axioms joint
#print axioms article

/-- Triple products whose complement is itself composite are disjoint
from the central prime rows, independently of the tariff table. -/
def compositeRows (N : ℕ) := (outside N).filter fun m ↦ ¬ (N-m).Prime

theorem composite_sub (N : ℕ) : compositeRows N ⊆ unused N := by
  intro m hm
  obtain ⟨ho,hc⟩ := mem_filter.mp hm
  refine mem_sdiff.mpr ⟨ho,?_⟩
  intro hi
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hi
  obtain ⟨hp,hl,_⟩ := A99N05.prime_left (mem_filter.mp hq).1
  exact hc (by rwa [Nat.sub_sub_self hl.le])

def returns3 (N : ℕ) :=
  ((compositeRows N).card:ℝ) + A96N10.lost N + (B95N20.saving N - A97N05.freed * H N) +
    excess N (triples N) + A96N10.extra N

theorem joint3 (hn : threshold ≤ N) (he : Even N) :
    ((central N).card:ℝ) + (part N 3).card + returns3 N <
      5.469455512045672216471619377130963931672572 * H N := by
  have h := switched hn he
  unfold extra A99N05.room at h
  unfold returns3
  linarith only [h,Nat.cast_le (α:=ℝ) |>.mpr (card_le_card (composite_sub N))]

/-- Either lower estimate for the same squarefree shell is available. -/
def shell (N : ℕ) :=
  max (Composite94.saved N + A94N19.gain N / 2)
    (A95N11.rate * (CN N / log N) * A95N19.area N + Composite94.saved N +
      A97N11.best N + A97N11.shellBest N / 2 - 5 * (H N / 10^98) - 6.9467771127926388861498 * H N)

theorem shell_lower (hn : threshold ≤ N) (he : Even N) :
    6.9467771127926388861498 * H N + shell N ≤ ((Square94.simple N).card:ℝ) := by
  rw [shell,add_max,max_le_iff]
  exact ⟨by linarith only [Square94.count hn he],by linarith only [A99N16.to_simple hn he]⟩

def shellReturn (N : ℕ) :=
  shell N + (A93N10.hits N).card + (A95N18.supplement N).card + returns3 N +
    A97N05.rebate N 3 A97N05.v4 + A97N05.rebate N 4 A97N05.v5

theorem joint_shell (hn : threshold ≤ N) (he : Even N) :
    ((central N).card:ℝ) + shellReturn N +
      (6.9467771127926388861498 - 6.074561571008271182646455370101467899395251) * H N <
      (D b170 N:ℝ) + (A95N02.near N).card + (A95N02.far N).card := by
  have h := Nat.cast_le (α:=ℝ) |>.mpr (A95N18.exact_split hn)
  push_cast at h
  have hp : ((A95N02.near N).card:ℝ) + (A95N02.far N).card = (part N 2).card := by
    exact_mod_cast card_sdiff_add_card_eq_card
      (show A95N02.far N ⊆ part N 2 from filter_subset _ _)
  unfold shellReturn
  linarith only [h,hp,Pair95.split hn,joint3 hn he,shell_lower hn he,A97N05.four hn he,
    A97N05.five hn he,High95.six hn he,P13.hpos (above hn)]

/-- Price 18 cancels the far count exactly against the two-prime estimate.
The shell pays for part 3. Neither count occurs in the remaining demand. -/
def nearDemand (N : ℕ) := demand N 18 + 18 * (A95N02.near N).card

def nearBudget (N : ℕ) :=
  28.778188081451146492711016044178354225132482 * H N + logGain N +
    A98N14.returned N - V17.saving N + otherSaving N + A99N13.gain N +
    9 * B95N09.stripBonus N + 18 * (B95N09.refund N + shellReturn N)

theorem near_margin (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N + (nearBudget N - nearDemand N) / 36 < (D b170 N:ℝ) := by
  have h := rank3 hn he
  unfold budget A98N14.credit at h
  unfold nearBudget nearDemand demand
  linarith only [h,shift_eq N 18,joint_shell hn he]

theorem near_article (h : ∀ N : ℕ, Even N → threshold ≤ N →
    nearDemand N ≤ nearBudget N) : Statement312 := by
  intro N he hn
  linarith only [near_margin hn he,h N he hn]

#print axioms joint_shell
#print axioms near_margin
#print axioms near_article

/-- Exact cost of switching. The improvement over clipping cannot by itself
turn a failing unshifted test into a passing one. -/
theorem switch_cost (N : ℕ) (t : ℝ) :
    allowance N t - demand N t =
      budget N - A99N13.tailDebt N - reduced N (charge N) 3 -
        t * (A99N05.room N - extra N - (central N).card) := by
  unfold allowance demand
  linarith only [shift_eq N t]

theorem switch_strict (hn : threshold ≤ N) (he : Even N) {t : ℝ} (ht : 0 < t) :
    allowance N t - demand N t <
      budget N - A99N13.tailDebt N - reduced N (charge N) 3 := by
  rw [switch_cost]
  exact sub_lt_self _ (mul_pos ht (by linarith only [switched hn he]))

theorem criterion_iff (hn : threshold ≤ N) (he : Even N) :
    (∃ t : ℝ, 0 ≤ t ∧ demand N t ≤ allowance N t) ↔
      A99N13.tailDebt N + reduced N (charge N) 3 ≤ budget N := by
  constructor
  · rintro ⟨t,ht,h⟩
    have hp : 0 ≤ A99N05.room N - extra N - (central N).card := by
      linarith only [switched hn he]
    linarith only [switch_cost N t,h,mul_nonneg ht hp]
  · intro h
    exact ⟨0,le_rfl,by linarith only [switch_cost N 0,h]⟩

#print axioms switch_strict
#print axioms criterion_iff
end Article169.A100N05
