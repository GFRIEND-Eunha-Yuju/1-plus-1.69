import A101N09

/-! Extra rank-six and rank-seven sectors under the *same* three tariffs.
All prices here are in units of 10⁻⁷ before conversion to real numbers.
The old sectors are disjoint from each new sector. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 400000
set_option maxHeartbeats 18000000
open scoped Classical
namespace Article169.A102N09
open Finset Real Tables Angle Pricing
open A99N04 (cost lowKey)
open A101N09 (inc fullRows rowsAt remCost bill)
open private Article169.M67.transpose from Article169.M67
open private Article169.A94N13.live_le from A94N13
variable {N p i k : ℕ}

/-- The least label is k. For k=2 require two or four copies of label 3. -/
def fresh (i k : ℕ) (s : List ℕ) : Prop :=
  k ∈ s ∧ (k = 3 ∨ (if i = 6 then 2 else 4) ≤ s.count 3)

def grid (i k : ℕ) :=
  (X01.enum Z18.lowerPrice i 18384000 k).filter fun s =>
    decide (18384000 ≤ (s.map (Z18.upperPrice i)).sum ∧
      k ∈ s ∧ (k = 3 ∨ (if i = 6 then 2 else 4) ≤ s.count 3))

def prize (i k : ℕ) (s : List ℕ) : ℕ :=
  if k = 3 then [0,58867928,105283016,183584903,272830190,349245285].getD (s.count 3) 0
  else if i = 6 then [0,0,69056601,195283020,341886794].getD (s.count 3) 0
  else [0,0,0,0,55471702,200377365].getD (s.count 3) 0

def floorUnits (i k : ℕ) : ℕ :=
  if k = 3 then 58867928 else if i = 6 then 69056601 else 55471702

def checkRow (i k : ℕ) (s : List ℕ) : Bool :=
  let t := lowKey s
  decide (floorUnits i k ≤ prize i k s ∧
    max (A99N04.eval t) 0 + (prize i k s : ℤ) ≤ (((t.map A101N09.fee).sum : ℕ) : ℤ))

set_option maxHeartbeats 800000000 in
theorem six3 : (grid 6 3).all (checkRow 6 3) = true := by decide +kernel

set_option maxHeartbeats 800000000 in
theorem six2 : (grid 6 2).all (checkRow 6 2) = true := by decide +kernel

set_option maxHeartbeats 800000000 in
theorem seven2 : (grid 7 2).all (checkRow 7 2) = true := by decide +kernel

#print axioms six3
#print axioms six2
#print axioms seven2

def tier (s : List ℕ) := if 2 ∈ s then 2 else 3

def selected (i : ℕ) (s : List ℕ) : Prop :=
  (i = 6 ∨ tier s = 2) ∧ (∀ j ∈ s, tier s ≤ j) ∧ fresh i (tier s) s

def added (N i : ℕ) := (fullRows N i).filter fun p => selected i (marks N (N-p))

def outside (N i : ℕ) := (fullRows N i \ rowsAt N i) \ added N i

def bonus (N i p : ℕ) : ℝ :=
  let s := marks N (N-p)
  (prize i (tier s) s : ℝ) / 10^7

def earned (N i : ℕ) := ∑ p ∈ added N i, bonus N i p

def remainder (N i : ℕ) := ∑ p ∈ outside N i, cost N p

def clipped (N i : ℕ) := ∑ p ∈ outside N i, max (cost N p - inc N p) 0

def paid (N i : ℕ) :=
  (∑ p ∈ added N i, cost N p) + ∑ p ∈ outside N i, min (cost N p) (inc N p)

lemma tier_cases (s : List ℕ) : tier s = 2 ∨ tier s = 3 := by
  unfold tier
  split <;> simp

lemma new_sub (N i : ℕ) : added N i ⊆ fullRows N i \ rowsAt N i := by
  intro p hp
  obtain ⟨hf,hc,_,hm,_⟩ := mem_filter.mp hp
  refine mem_sdiff.mpr ⟨hf,fun ho => ?_⟩
  have hl := (mem_filter.mp ho).2 _ hm
  have ht := tier_cases (marks N (N-p))
  unfold A101N09.start at hl
  split at hl <;> omega

/-- Every rank-six row left outside the combined sectors has a mark below 3. -/
theorem six_outside (hp : p ∈ outside N 6) :
    ∃ j ∈ marks N (N-p), j < 3 := by
  obtain ⟨hr,ha⟩ := mem_sdiff.mp hp
  obtain ⟨hf,ho⟩ := mem_sdiff.mp hr
  by_contra! hm
  have ht : tier (marks N (N-p)) = 3 :=
    ite_eq_right (fun h => by have := hm 2 h; omega)
  have h3 : 3 ∈ marks N (N-p) := by
    by_contra h
    apply ho
    refine mem_filter.mpr ⟨hf,fun j hj => ?_⟩
    have hl := hm j hj
    have hne : j ≠ 3 := by rintro rfl; contradiction
    change 4 ≤ j
    omega
  exact ha (mem_filter.mpr ⟨hf,Or.inl rfl,by rw [ht]; exact hm,
    by rw [ht]; exact ⟨h3,Or.inl rfl⟩⟩)

/-- The remaining rows with all marks at least 2 have fewer than the
specified number of marks at 3. -/
theorem few_threes (hi : i = 6 ∨ i = 7) (hp : p ∈ outside N i)
    (hl : ∀ j ∈ marks N (N-p), 2 ≤ j) :
    2 ∈ marks N (N-p) ∧ (marks N (N-p)).count 3 < if i = 6 then 2 else 4 := by
  obtain ⟨hr,ha⟩ := mem_sdiff.mp hp
  obtain ⟨hf,ho⟩ := mem_sdiff.mp hr
  have h2 : 2 ∈ marks N (N-p) := by
    by_contra h
    have h3 (j : ℕ) (hj : j ∈ marks N (N-p)) : 3 ≤ j := by
      have hne : j ≠ 2 := by rintro rfl; contradiction
      have := hl j hj
      omega
    rcases hi with rfl|rfl
    · obtain ⟨j,hj,hlt⟩ := six_outside hp
      exact hlt.not_ge (h3 j hj)
    · exact ho (mem_filter.mpr ⟨hf,h3⟩)
  have ht : tier (marks N (N-p)) = 2 := ite_eq_left h2
  refine ⟨h2,lt_of_not_ge fun hc => ha (mem_filter.mpr ⟨hf,Or.inr ht,?_,?_⟩)⟩
  · rw [ht]; exact hl
  · rw [ht]; exact ⟨h2,Or.inr hc⟩

lemma word_price (hn : threshold ≤ N) (hi : i = 6 ∨ i = 7) (hp : p ∈ added N i) :
    (if i = 6 then (5.8867928:ℝ) else 5.5471702) ≤ bonus N i p ∧
    cost N p + bonus N i p ≤ inc N p := by
  obtain ⟨hf,ha,hmin,hfresh⟩ := mem_filter.mp hp
  obtain ⟨hl,hr⟩ := mem_filter.mp hf
  let s := marks N (N-p)
  let b := tier s
  have ht : b = 2 ∨ b = 3 := tier_cases s
  have hc : (grid i b).all (checkRow i b) = true := by
    rcases hi with rfl|rfl
    · rcases ht with h|h
      · rw [h]; exact six2
      · rw [h]; exact six3
    · have hb : b = 2 := ha.resolve_left (by decide)
      rw [hb]; exact seven2
  obtain ⟨hs,he,hb,hc',hu⟩ := Z18.labels_iff.mp ((Z18.live_labels_iff hn hl).mpr hr)
  have hg : s ∈ grid i b := List.mem_filter.mpr
    ⟨X01.mem_enum hs he (fun j hj => ⟨hmin j hj,hb j hj⟩) hc' Z18.lower_mono,
      decide_eq_true ⟨hu,hfresh⟩⟩
  have hw : floorUnits i b ≤ prize i b s ∧
      max (units (V20.low N (N-p))) 0 + (prize i b s : ℤ) ≤
        ((((V20.low N (N-p)).map A101N09.fee).sum : ℕ) : ℤ) := by
    rw [units,Article169.M67.transpose]
    exact of_decide_eq_true (List.all_eq_true.mp hc _ hg)
  change _ ≤ (prize i b s:ℝ) / 10^7 ∧ cost N p + (prize i b s:ℝ) / 10^7 ≤ _
  constructor
  · have h := Nat.cast_le (α:=ℝ) |>.mpr hw.1
    unfold floorUnits at h
    split_ifs at h ⊢ <;> norm_num only [Nat.cast_ofNat] at h <;> linarith only [h]
  · have h := Int.cast_le (R:=ℝ) |>.mpr hw.2
    rw [Int.cast_add,Int.cast_max,Int.cast_zero,Int.cast_natCast,Int.cast_natCast] at h
    have hpay : 0 ≤ pay (charge N) (N-p) := sum_nonneg fun j _ => charge_nonneg N j _
    rw [cost,W,ite_eq_left (mem_filter.mp hl).2.1,V20.units_low,A101N09.inc_eq hn hl,max_def]
    split <;> linarith only [h,hpay,le_max_left (units (V20.low N (N-p)):ℝ) 0,
      le_max_right (units (V20.low N (N-p)):ℝ) 0]

lemma inc_nn (N p : ℕ) : 0 ≤ inc N p :=
  sum_nonneg fun _ _ => ite_nonneg (by unfold A101N09.rate; positivity) le_rfl

lemma cost_nn (N p : ℕ) : 0 ≤ cost N p := le_max_right _ _

theorem comparison (N i : ℕ) :
    clipped N i ≤ remainder N i ∧
    remainder N i + (∑ p ∈ added N i, cost N p) = remCost N i ∧
    clipped N i + paid N i = remCost N i ∧ 0 ≤ paid N i := by
  have hs : remainder N i + (∑ p ∈ added N i, cost N p) = remCost N i :=
    sum_sdiff (f:=cost N) (new_sub N i)
  have hc : clipped N i + (∑ p ∈ outside N i, min (cost N p) (inc N p)) = remainder N i := by
    unfold clipped remainder
    rw [← sum_add_distrib]
    refine sum_congr rfl fun p _ => ?_
    rcases le_total (cost N p) (inc N p) with h|h
    · rw [min_eq_left h,max_eq_right (sub_nonpos.mpr h),zero_add]
    · rw [min_eq_right h,max_eq_left (sub_nonneg.mpr h),sub_add_cancel]
  have hp : 0 ≤ ∑ p ∈ outside N i, min (cost N p) (inc N p) :=
    sum_nonneg fun p _ => le_min (cost_nn N p) (inc_nn N p)
  unfold paid
  exact ⟨by linarith only [hc,hp],hs,by linarith only [hs,hc],
    add_nonneg (sum_nonneg fun p _ => cost_nn N p) hp⟩

/-- All overpayments on the two ranks are usable simultaneously,
including the cost-zero rows. -/
def spare (N i : ℕ) := ∑ p ∈ fullRows N i, max (inc N p - cost N p) 0

theorem prize_bound (hn : threshold ≤ N) (hi : i = 6 ∨ i = 7) :
    (if i = 6 then (5.8867928:ℝ) else 5.5471702) * (added N i).card ≤ earned N i ∧
    earned N i ≤ spare N i := by
  constructor
  · rw [mul_comm,← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun p hp => (word_price hn hi hp).1
  · refine le_trans (sum_le_sum (g:=fun p => max (inc N p - cost N p) 0)
      fun p hp => ?_) (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => le_max_right _ _)
    exact le_max_of_le_left (le_sub_iff_add_le'.mpr (word_price hn hi hp).2)

lemma old_price (hn : threshold ≤ N) (hi : i = 6 ∨ i = 7) (hp : p ∈ rowsAt N i) :
    cost N p ≤ inc N p := by
  rcases hi with rfl|rfl
  · exact A101N09.local_price hn hp A101N09.six
  · exact A101N09.local_price hn hp A101N09.seven

/-- On every old or newly covered row the clipped cost vanishes. -/
theorem clipped_full (hn : threshold ≤ N) (hi : i = 6 ∨ i = 7) :
    clipped N i = ∑ p ∈ fullRows N i, max (cost N p - inc N p) 0 := by
  refine sum_subset (sdiff_subset.trans sdiff_subset) fun p hp ho => ?_
  refine max_eq_right (sub_nonpos.mpr ?_)
  by_cases h : p ∈ rowsAt N i
  · exact old_price hn hi h
  have ha : p ∈ added N i := by
    by_contra hn'
    exact ho (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hp,h⟩,hn'⟩)
  have hc := word_price hn hi ha
  have hz : 0 ≤ bonus N i p := by unfold bonus; dsimp; positivity
  linarith only [hc.2,hz]

theorem accounting (hn : threshold ≤ N) (hi : i = 6 ∨ i = 7) :
    reduced N (charge N) i + spare N i =
    clipped N i + ∑ p ∈ fullRows N i, inc N p := by
  rw [clipped_full hn hi]
  change (∑ p ∈ fullRows N i, cost N p) + (∑ p ∈ fullRows N i, max (inc N p - cost N p) 0) = _
  rw [← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun p _ => ?_
  rcases le_total (cost N p) (inc N p) with h|h
  · rw [max_eq_left (sub_nonneg.mpr h),max_eq_right (sub_nonpos.mpr h)]
    ring
  · rw [max_eq_right (sub_nonpos.mpr h),max_eq_left (sub_nonneg.mpr h)]
    ring

open Sift Charge55 GoldbachBelowTwo.Sieve
open C89N02 (term)
open R70A12 (wide)

/-- Other ranks do not spend the tariffs assigned to them. -/
def other (N : ℕ) := ∑ p ∈ live N \ (fullRows N 6 ∪ fullRows N 7), inc N p

def difference (N : ℕ) := ∑ q ∈ G19.late N,
    A101N09.rate (level N q) * (S14.count N q - (U20.fiber N q).card)

def refund (N : ℕ) := spare N 6 + spare N 7 + other N + difference N

theorem refund_floor (hn : threshold ≤ N) :
    5.8867928 * (added N 6).card + 5.5471702 * (added N 7).card ≤ refund N := by
  have ho : 0 ≤ other N := sum_nonneg fun _ _ => inc_nn _ _
  have hd : 0 ≤ difference N := sum_nonneg fun q _ => mul_nonneg
    (by unfold A101N09.rate; positivity) (sub_nonneg.mpr (Article169.A94N13.live_le N q))
  have h6 := prize_bound hn (i:=6) (Or.inl rfl)
  have h7 := prize_bound hn (i:=7) (Or.inr rfl)
  norm_num at h6 h7
  unfold refund
  linarith only [ho,hd,h6.1,h6.2,h7.1,h7.2]

theorem shared_bill (N : ℕ) :
    (∑ p ∈ fullRows N 6, inc N p) + (∑ p ∈ fullRows N 7, inc N p) +
    other N + difference N = bill N (S14.count N) := by
  have hd : Disjoint (fullRows N 6) (fullRows N 7) := by
    refine disjoint_left.mpr fun p hp hq => ?_
    have h := (mem_filter.mp hp).2
    have g := (mem_filter.mp hq).2
    omega
  have hs : fullRows N 6 ∪ fullRows N 7 ⊆ live N :=
    union_subset (filter_subset _ _) (filter_subset _ _)
  rw [← sum_union hd,add_comm _ (other N),other,sum_sdiff hs]
  unfold inc difference bill
  rw [sum_comm,← sum_add_distrib]
  refine sum_congr rfl fun q _ => ?_
  have he : (∑ p ∈ live N, if q ∣ N-p then A101N09.rate (level N q) else 0) =
      A101N09.rate (level N q) * (U20.fiber N q).card := by
    rw [U20.fiber,mul_comm,← nsmul_eq_mul,← sum_const,sum_filter]
  rw [he,mul_sub]
  ring

theorem exact_cost (hn : threshold ≤ N) :
    reduced N (charge N) 6 + reduced N (charge N) 7 + refund N =
    clipped N 6 + clipped N 7 + bill N (S14.count N) := by
  unfold refund
  linarith only [accounting hn (i:=6) (Or.inl rfl),accounting hn (i:=7) (Or.inr rfl),shared_bill N]

/-- The R101 tariff and band masses, retaining the rounding margin. -/
theorem sieve (hn : threshold ≤ N) (he : Even N) :
    bill N (S14.count N) < 16.240365402120074 * H N := by
  have hm : 0 ≤ BE11.base N :=
    mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  have ht : bill N (S14.count N) ≤
      bill N (term N) * BE11.base N + bill N (excess N (wide N)) := by
    unfold bill
    rw [sum_mul,← sum_add_distrib]
    refine sum_le_sum fun q hq => ?_
    rw [mul_assoc,← mul_add]
    exact mul_le_mul_of_nonneg_left (C89N02.upper_test hn he (Prime55.facts hn hq).1)
      (by unfold A101N09.rate; positivity)
  have hl : 0 < log N := by linarith only [K15.huge hn]
  have hc : 0 < CN N := by linarith only [Sector.cn N]
  have hb := (mul_le_mul_of_nonneg_left (R70A12.density hn he) (BL01.mass_nonneg N)).trans
    (mul_le_mul_of_nonneg_right (R66A03.mass_le hn) (by positivity))
  have hh : BE11.base N ≤ (1.000000000001 * 12.902339439024) * H N := by
    refine hb.trans_eq ?_
    unfold H
    ring
  have h := (mul_le_mul_of_nonneg_right (A101N09.mass hn) hm).trans
    (mul_le_mul_of_nonneg_left hh (by norm_num))
  linarith only [ht,h,A101N09.weighted_error hn he,P13.hpos (above hn)]

theorem bound (hn : threshold ≤ N) (he : Even N) :
    reduced N (charge N) 6 + reduced N (charge N) 7 + refund N <
    clipped N 6 + clipped N 7 + 16.240365402120074 * H N := by
  rw [exact_cost hn]
  exact add_lt_add_right (sieve hn he) _

/-- Compare directly with A101N09.bound. All three terms on the left
after the two reduced costs are nonnegative. -/
theorem improves (hn : threshold ≤ N) (he : Even N) :
    reduced N (charge N) 6 + reduced N (charge N) 7 + refund N + paid N 6 + paid N 7 <
    remCost N 6 + remCost N 7 + 16.240365402120074 * H N := by
  linarith only [bound hn he,(comparison N 6).2.2.1,(comparison N 7).2.2.1]

theorem debt (hn : threshold ≤ N) (he : Even N) :
    A99N13.tailDebt N + refund N < reduced N (charge N) 4 + reduced N (charge N) 5 +
      clipped N 6 + clipped N 7 + 15.185103056281393368715195143899014414248 * H N := by
  have h := A99N13.rank_eq N
  unfold Rows93.ranks at h
  rw [show Ico 3 8 = ({3,4,5,6,7} : Finset ℕ) by decide] at h
  norm_num [sum_insert] at h
  linarith only [h,bound hn he]

#print axioms six_outside
#print axioms few_threes
#print axioms comparison
#print axioms refund_floor
#print axioms exact_cost
#print axioms bound
#print axioms improves
#print axioms debt

/-- Selector-only bound. The right side uses the actual costs outside
the enlarged regions, without any incidence subtraction there. -/
theorem sectors (hn : threshold ≤ N) (he : Even N) :
    reduced N (charge N) 6 + reduced N (charge N) 7 +
      5.8867928 * (added N 6).card + 5.5471702 * (added N 7).card <
    remainder N 6 + remainder N 7 + 16.240365402120074 * H N := by
  linarith only [bound hn he,refund_floor hn,(comparison N 6).1,(comparison N 7).1]

theorem refund_nn (hn : threshold ≤ N) : 0 ≤ refund N :=
  (show (0:ℝ) ≤ 5.8867928 * (added N 6).card + 5.5471702 * (added N 7).card by positivity).trans (refund_floor hn)

theorem old_comparison (hn : threshold ≤ N) :
    clipped N 6 + clipped N 7 + 16.240365402120074 * H N - refund N <
      remCost N 6 + remCost N 7 + 16.240368 * H N := by
  linarith only [(comparison N 6).2.2.1,(comparison N 7).2.2.1,
    (comparison N 6).2.2.2,(comparison N 7).2.2.2,refund_nn hn,P13.hpos (above hn)]

#print axioms sectors
#print axioms old_comparison

end Article169.A102N09
