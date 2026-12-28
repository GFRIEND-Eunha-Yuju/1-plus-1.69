import Risk96

/-! R97 task 08. Simultaneous coverage of the two orientations.
Keep a signed weight for the winning full-line estimate. Restrict that
weight to disjoint rectangles before taking any further maxima. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 6500000
open scoped Classical
namespace Article169.A97N08
open Finset Real
open A88N05 (region)
open A94N19 (row screened back)
open Annulus94 (small tall)
open A96N08 (first second line credit supply rough cost units payment paid unpaid
  unused hard slots)
open A96N11 (Block cell partitions offer bid)
open B95N17 (actual)
open C86N05 (rem)
open Composite94 (saved)
abbrev Pt := ℕ × ℕ
variable {N r : ℕ} {S T : Finset ℕ} {P : Finset Block}

section Prices

def price (N : ℕ) (u : Bool) (x : Pt) : ℝ :=
  Annulus94.price N u -
    (if ¬ (rem N x).Prime then Annulus94.pay N u x else 0)

theorem sum_price (N : ℕ) (T : Finset ℕ) (u : Bool) (r : ℕ) :
    row N T (price N u) r = Clip94.score N T u r := by
  unfold row price Clip94.score Annulus94.cost Annulus94.reject
  rw [sum_sub_distrib,← sum_filter,sum_const,nsmul_eq_mul,mul_comm]

/-- Which signed price won on the whole line is fixed before restriction. -/
def quote (N : ℕ) (U : Finset ℕ) (r : ℕ) : Pt → ℝ :=
  if max (Clip94.score N U false r) (Clip94.score N U true r) ≤ 0 then fun _ ↦ 0
  else if Clip94.score N U true r ≤ Clip94.score N U false r then price N false
  else price N true

theorem quote_exact (N : ℕ) (U : Finset ℕ) (r : ℕ) :
    row N U (quote N U r) r = Clip94.choose N U r := by
  unfold quote Clip94.choose
  split
  · rename_i h
    rw [max_eq_left h]
    simp [row]
  · rename_i h
    rw [max_eq_right (le_of_not_ge h)]
    split
    · rename_i h'
      rw [sum_price,max_eq_left h']
    · rename_i h'
      rw [sum_price,max_eq_right (le_of_not_ge h')]

theorem quote_le (N : ℕ) (U T : Finset ℕ) (r : ℕ) :
    row N T (quote N U r) r ≤ Clip94.choose N T r := by
  unfold quote Clip94.choose
  split
  · simp [row]
  split
  · rw [sum_price]
    exact (le_max_left _ _).trans (le_max_right _ _)
  rw [sum_price]
  exact (le_max_right _ _).trans (le_max_right _ _)

def charge (N : ℕ) (U : Finset ℕ) (r : ℕ) (x : Pt) : ℝ :=
  back N x - A95N11.net N x + quote N U r x

theorem charge_full (N : ℕ) (b : Bool) (r : ℕ) :
    row N (second N b) (charge N (second N b) r) r =
      ((rough N b r).card:ℝ) - cost N b r := by
  have h := quote_exact N (second N b) r
  unfold row at h
  simp only [charge,rough,cost,line,A95N11.net,row,sum_add_distrib,sum_sub_distrib,
    sum_boole,sum_const,nsmul_eq_mul,h]
  ring

/-- A full-line choice realizes the earlier credit exactly. -/
def source (N : ℕ) (b : Bool) (r : ℕ) : Pt → ℝ :=
  if ((rough N b r).card:ℝ) - cost N b r ≤ supply N b r then fun x ↦ (units N x : ℝ)
  else charge N (second N b) r

lemma source_full (N : ℕ) (b : Bool) (r : ℕ) :
    row N (second N b) (source N b r) r = credit N b r := by
  unfold source credit
  split
  · rename_i h
    rw [max_eq_left h,supply,Nat.cast_sum]
    rfl
  rename_i h
  rw [max_eq_right (le_of_not_ge h),charge_full]

lemma source_le (hn : threshold ≤ N) (he : Even N) (b : Bool) (T : Finset ℕ) (r : ℕ) :
    row N T (source N b r) r ≤ row N T (back N) r + bid N T r := by
  have h : row N T (A95N11.net N) r ≤ row N T (A96N11.adjusted N) r :=
    sum_le_sum (s:=region {r} T N) fun x _ ↦ le_add_of_nonneg_right (A96N11.extra_pos hn he).le
  unfold source bid
  split
  · refine le_trans ?_ (le_add_of_nonneg_right (sub_nonneg.mpr (h.trans (le_max_left _ _))))
    exact sum_le_sum (s:=region {r} T N) fun x hx ↦
      (Nat.cast_le.mpr (A96N08.units_le N x)).trans (B95N08.returns_le hn hx)
  have hq := (quote_le N (second N b) T r).trans
    (le_max_right (row N T (A96N11.adjusted N) r) _)
  simp only [row,charge,sum_sub_distrib,sum_add_distrib] at hq ⊢
  linarith only [hq]

def oriented (N : ℕ) (b : Bool) (x : Pt) := source N b x.1 x

theorem oriented_row (N : ℕ) (b : Bool) (T : Finset ℕ) (r : ℕ) :
    row N T (oriented N b) r = row N T (source N b r) r := by
  refine sum_congr rfl fun x hx ↦ ?_
  have he : x.1 = r := mem_singleton.mp (mem_product.mp (mem_filter.mp hx).1).1
  unfold oriented
  rw [he]

theorem oriented_full (N : ℕ) (b : Bool) :
    ∑ x ∈ region (first N b) (second N b) N, oriented N b x = payment N b := by
  rw [← A94N19.rows]
  exact sum_congr rfl fun r _ ↦ (oriented_row N b _ r).trans (source_full N b r)

theorem oriented_le (hn : threshold ≤ N) (he : Even N) (b : Bool) (S T : Finset ℕ) :
    ∑ x ∈ region S T N, oriented N b x ≤
      (∑ x ∈ region S T N, back N x) + offer N S T := by
  rw [← A94N19.rows,← A94N19.rows N S T (back N),offer,← sum_add_distrib]
  refine sum_le_sum fun r _ ↦ ?_
  rw [oriented_row]
  exact source_le hn he b T r
end Prices

#print axioms source_full
#print axioms oriented_le

/-- Pull the reversed estimates back to the original truncated products. -/
lemma swap_sum (N : ℕ) (S T : Finset ℕ) (f : Pt → ℝ) :
    ∑ x ∈ region S T N, f x.swap = ∑ x ∈ region T S N, f x := by
  have flip {A B : Finset ℕ} {x : Pt} (h : x ∈ region A B N) :
      x.swap ∈ region B A N := by
    obtain ⟨h,u⟩ := mem_filter.mp h
    obtain ⟨a,b⟩ := mem_product.mp h
    exact mem_filter.mpr ⟨mem_product.mpr ⟨b,a⟩,(Nat.mul_comm x.2 x.1).trans_le u⟩
  exact sum_bij' (fun x _ ↦ x.swap) (fun x _ ↦ x.swap) (fun _ hx ↦ flip hx)
    (fun _ hx ↦ flip hx) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

def raw (N : ℕ) (b : Bool) (B : Block) :=
  ∑ x ∈ cell N B, oriented N b (A96N08.turn b x)

def floorAt (N : ℕ) (x : Pt) := back N x + A96N11.extra N
def base (N : ℕ) (B : Block) := ∑ x ∈ cell N B, floorAt N x
def budget (N : ℕ) (B : Block) := (∑ x ∈ cell N B, back N x) + A96N11.score N B

lemma backwards (N : ℕ) (B : Block) :
    raw N true B = ∑ x ∈ region B.2 B.1 N, oriented N true x :=
  swap_sum N B.1 B.2 (oriented N true)

theorem raw_sum (hp : P ∈ partitions N) (b : Bool) :
    ∑ B ∈ P, raw N b B = payment N b := by
  unfold raw
  rw [A96N11.cell_sum hp]
  cases b
  · exact oriented_full N false
  · exact (swap_sum N (small N) (tall N) (oriented N true)).trans (oriented_full N true)

theorem raw_le (hn : threshold ≤ N) (he : Even N) (b : Bool) (B : Block) :
    raw N b B ≤ budget N B := by
  cases b
  · exact (oriented_le hn he false B.1 B.2).trans (add_le_add le_rfl (le_max_left _ _))
  · rw [backwards]
    have h := oriented_le hn he true B.2 B.1
    rw [A94N19.swapped N B.1 B.2 (back N) (fun x ↦ by
      simp only [back,A90N09.Joint.payment,Prod.fst_swap,Prod.snd_swap,Nat.mul_comm x.2 x.1])] at h
    exact h.trans (add_le_add le_rfl (le_max_right _ _))

theorem base_le (N : ℕ) (B : Block) : base N B ≤ budget N B := by
  unfold base floorAt budget
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_comm]
  refine add_le_add le_rfl (le_trans ?_ (le_max_left _ _))
  rw [A96N11.offer_eq]
  exact le_add_of_nonneg_right (sum_nonneg fun _ _ ↦ le_max_left _ _)

/-- Only excess over the common cellwise baseline competes for a block. -/
def excess (N : ℕ) (b : Bool) (B : Block) := max 0 (raw N b B - base N B)
def side (N : ℕ) (P : Finset Block) (b : Bool) := ∑ B ∈ P, excess N b B
def clash (N : ℕ) (P : Finset Block) :=
  ∑ B ∈ P, min (excess N false B) (excess N true B)
def fee (N : ℕ) (P : Finset Block) := ((P.card:ℝ) - 1) * (H N / 10^98)
def reserve (N : ℕ) := ∑ x ∈ Extent94.box N, floorAt N x
def collect (N : ℕ) (P : Finset Block) :=
  reserve N + side N P false + side N P true - clash N P - fee N P

theorem collect_eq (hp : P ∈ partitions N) :
    collect N P =
      (∑ B ∈ P, (base N B + max (excess N false B) (excess N true B))) - fee N P := by
  unfold collect side clash reserve
  rw [← A96N11.cell_sum hp,← sum_add_distrib,← sum_add_distrib,← sum_sub_distrib]
  apply congrArg (· - fee N P)
  refine sum_congr rfl fun B _ ↦ ?_
  change base N B + _ + _ - _ = _
  linarith only [min_add_max (excess N false B) (excess N true B)]

theorem collect_le (hn : threshold ≤ N) (he : Even N) (hp : P ∈ partitions N) :
    collect N P ≤ saved N + A96N11.best N := by
  have hb : ∀ B : Block, base N B + max (excess N false B) (excess N true B) ≤
      budget N B := by
    intro B
    have hu (b : Bool) : excess N b B ≤ budget N B - base N B :=
      max_le (sub_nonneg.mpr (base_le N B)) (sub_le_sub (raw_le hn he b B) le_rfl)
    exact (le_sub_iff_add_le'.mp (max_le (hu false) (hu true)))
  rw [collect_eq hp]
  refine le_trans (sub_le_sub (sum_le_sum fun B _ ↦ hb B) le_rfl) ?_
  unfold budget
  rw [sum_add_distrib,A96N11.cell_sum hp,add_sub_assoc]
  exact add_le_add le_rfl (A96N11.value_le hp)

/-- No shared cost when at most one orientation has positive excess on each block. -/
theorem disjoint_gain (hn : threshold ≤ N) (he : Even N) (hp : P ∈ partitions N)
    (hd : ∀ B ∈ P, raw N false B ≤ base N B ∨ raw N true B ≤ base N B) :
    reserve N + side N P false + side N P true - fee N P ≤ saved N + A96N11.best N := by
  have hc : clash N P = 0 := by
    refine sum_eq_zero fun B hB ↦ ?_
    unfold excess
    rcases hd B hB with h|h
    · rw [max_eq_left (sub_nonpos.mpr h),min_eq_left (le_max_left _ _)]
    · rw [max_eq_left (sub_nonpos.mpr h),min_eq_right (le_max_left _ _)]
  simpa only [collect,hc,sub_zero] using collect_le hn he hp

theorem direction_le (hp : P ∈ partitions N) (b : Bool) :
    payment N b ≤ reserve N + side N P b := by
  rw [← raw_sum hp b,reserve,← A96N11.cell_sum hp,side,← sum_add_distrib]
  exact sum_le_sum fun B _ ↦ le_add_of_sub_left_le (le_max_right _ _)

#print axioms raw_sum
#print axioms collect_eq
#print axioms collect_le
#print axioms disjoint_gain

/-! Keep the higher precision of the accepted count. This absorbs the
distribution charges of up to 10^70 blocks as well as the repeated-prime tail. -/
def affordable (N : ℕ) := (partitions N).filter fun P ↦ P.card ≤ 10^70
def gross (N : ℕ) (P : Finset Block) :=
  reserve N + side N P false + side N P true - clash N P
def single (N : ℕ) := max (payment N false) (payment N true)
def pool (N : ℕ) :=
  (insert (single N) ((affordable N).image (gross N))).max' (insert_nonempty _ _)

theorem fee_le (hn : threshold ≤ N) (hp : P ∈ affordable N) :
    fee N P ≤ H N / 10^28 := by
  have h : (P.card:ℝ) ≤ 10^70 := by exact_mod_cast (mem_filter.mp hp).2
  have hu := mul_le_mul_of_nonneg_right h (P13.hpos (above hn)).le
  unfold fee
  linarith only [hu,P13.hpos (above hn)]

theorem single_le (hn : threshold ≤ N) : single N ≤ saved N + A96N11.best N := by
  have h := A96N11.supplement_nn N
  unfold A96N11.supplement at h
  exact (max_le (A96N08.payment_le hn false) (A96N08.payment_le hn true)).trans
    (add_le_add le_rfl (sub_nonneg.mp h))

theorem pool_le (hn : threshold ≤ N) (he : Even N) :
    pool N ≤ saved N + A96N11.best N + H N / 10^28 := by
  have h : pool N ∈ insert (single N) ((affordable N).image (gross N)) := max'_mem _ _
  rcases mem_insert.mp h with h|h
  · rw [h]
    exact (single_le hn).trans (le_add_of_nonneg_right
      (div_nonneg (P13.hpos (above hn)).le (by norm_num)))
  obtain ⟨P,hp,h⟩ := mem_image.mp h
  rw [← h]
  have hu := collect_le hn he (mem_filter.mp hp).1
  unfold collect at hu
  unfold gross
  linarith only [hu,fee_le hn hp]

theorem single_pool (N : ℕ) : single N ≤ pool N := le_max' _ _ (mem_insert_self _ _)
theorem gross_le (hp : P ∈ affordable N) : gross N P ≤ pool N :=
  le_max' _ _ (mem_insert_of_mem (mem_image_of_mem _ hp))

/-- Sum of the margins on blocks won strictly by one direction. -/
def swing (N : ℕ) (P : Finset Block) (b : Bool) :=
  ∑ B ∈ P, max 0 (excess N b B - excess N (!b) B)

theorem swing_eq (N : ℕ) (P : Finset Block) (b : Bool) :
    swing N P b = side N P b - clash N P := by
  unfold swing side clash
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun B _ ↦ ?_
  cases b <;> simp only [Bool.not_false,Bool.not_true,min_def,max_def] <;>
    split_ifs <;> linarith

def improvement (N : ℕ) (P : Finset Block) :=
  min (swing N P false) (swing N P true)

theorem improvement_nn (N : ℕ) (P : Finset Block) : 0 ≤ improvement N P :=
  le_min (sum_nonneg fun _ _ ↦ le_max_left _ _) (sum_nonneg fun _ _ ↦ le_max_left _ _)

theorem gains_both (hp : P ∈ affordable N) :
    single N + improvement N P ≤ pool N := by
  have h := (mem_filter.mp hp).1
  refine le_trans ?_ (gross_le hp)
  unfold single improvement gross
  rw [max_add, max_le_iff,swing_eq,swing_eq]
  constructor
  · linarith only [direction_le h false,
      min_le_right (side N P false - clash N P) (side N P true - clash N P)]
  · linarith only [direction_le h true,
      min_le_left (side N P false - clash N P) (side N P true - clash N P)]

theorem strict_gain (hp : P ∈ affordable N)
    (hr : ∃ B ∈ P, excess N true B < excess N false B)
    (hc : ∃ B ∈ P, excess N false B < excess N true B) :
    single N < pool N := by
  obtain ⟨B,hB,hb⟩ := hr
  obtain ⟨C,hC,hc⟩ := hc
  have h : 0 < improvement N P :=
    lt_min (sum_pos' (fun _ _ ↦ le_max_left _ _)
      ⟨B,hB,lt_of_lt_of_le (sub_pos.mpr hb) (le_max_right _ _)⟩)
      (sum_pos' (fun _ _ ↦ le_max_left _ _)
      ⟨C,hC,lt_of_lt_of_le (sub_pos.mpr hc) (le_max_right _ _)⟩)
  exact lt_of_lt_of_le (lt_add_of_pos_right _ h) (gains_both hp)

#print axioms pool_le
#print axioms gains_both
#print axioms strict_gain

/-! The old release already includes the rectangle supplement. Deduct it before
using the improved pool, with the better whole-box orientation as a fallback. -/
def effective (N : ℕ) := max (single N) (pool N - A96N11.supplement N)

theorem effective_le (hn : threshold ≤ N) (he : Even N) :
    effective N + A96N11.supplement N ≤ saved N + A96N11.best N + H N / 10^28 := by
  rw [effective,max_add,max_le_iff,sub_add_cancel]
  refine ⟨?_,pool_le hn he⟩
  have h := max_le (A96N08.payment_le hn false) (A96N08.payment_le hn true)
  unfold single A96N11.supplement
  linarith only [h,P13.hpos (above hn)]

def both (N : ℕ) := hard N false ∩ hard N true
def removed (N : ℕ) (b : Bool) := actual N \ hard N b
def twice (N : ℕ) := removed N false ∩ removed N true
def remainder (N : ℕ) (b : Bool) := payment N b - (removed N b).card

lemma removed_paid (hn : threshold ≤ N) (b : Bool) : removed N b ⊆ paid N b := by
  intro x hx
  obtain ⟨ha,hx⟩ := mem_sdiff.mp hx
  by_contra hp
  exact hx (A96N08.unpaid_sub hn b (mem_sdiff.mpr ⟨ha,hp⟩))

lemma remainder_ge (hn : threshold ≤ N) (b : Bool) : unused N b ≤ remainder N b := by
  have h := Nat.cast_le (α:=ℝ) |>.mpr (card_le_card (removed_paid hn b))
  unfold remainder
  linarith only [h,A96N08.paid_exact N b]

/-- This is the overlap of the two *funding* estimates. It is distinct
from the tuples that were removed in both orientations. -/
def deduction (N : ℕ) := payment N false + payment N true - effective N

theorem deduction_le (hp : P ∈ affordable N) :
    deduction N ≤ reserve N + clash N P + A96N11.supplement N := by
  have h1 := direction_le (mem_filter.mp hp).1 false
  have h2 := direction_le (mem_filter.mp hp).1 true
  have hg := gross_le hp
  have hh : pool N - A96N11.supplement N ≤ effective N := le_max_right _ _
  unfold gross at hg
  unfold deduction
  linarith only [h1,h2,hg,hh]

theorem coverage (N : ℕ) :
    (both N).card + (removed N false).card + (removed N true).card =
      (actual N).card + (twice N).card := by
  have hs : both N ⊆ actual N := inter_subset_left.trans (filter_subset _ _)
  have hu : removed N false ∪ removed N true = actual N \ both N := by
    ext z
    simp only [both,removed,mem_sdiff,mem_inter,mem_union]
    tauto
  have hc := card_union_add_card_inter (removed N false) (removed N true)
  rw [hu] at hc
  have ht := card_sdiff_add_card_eq_card hs
  unfold twice
  omega

/-- Only the intersection is left. Restore the common payment once,
subtract the common removals once, and retain the two unused balances. -/
def joint (N : ℕ) :=
  ((both N).card:ℝ) + deduction N - (twice N).card -
    remainder N false - remainder N true

theorem joint_exact (N : ℕ) : joint N + effective N = (actual N).card := by
  have hc := congrArg (Nat.cast (R:=ℝ)) (coverage N)
  push_cast at hc
  unfold joint deduction remainder
  linarith only [hc]

theorem best_eq (hn : threshold ≤ N) :
    A96N08.best N + single N = (actual N).card := by
  have h₁ := A96N08.residual_eq hn false
  have h₂ := A96N08.residual_eq hn true
  unfold A96N08.best single
  simp only [min_def,max_def]
  split_ifs <;> linarith

theorem joint_le (hn : threshold ≤ N) : joint N ≤ A96N08.best N := by
  have h : single N ≤ effective N := le_max_left _ _
  linarith only [h,joint_exact N,best_eq hn]

theorem joint_gain (hn : threshold ≤ N) (hp : P ∈ affordable N) :
    joint N + max 0 (improvement N P - A96N11.supplement N) ≤ A96N08.best N := by
  rw [add_max,max_le_iff,add_zero]
  have h : pool N - A96N11.supplement N ≤ effective N := le_max_right _ _
  exact ⟨joint_le hn,by linarith only [h,gains_both hp,joint_exact N,best_eq hn]⟩

theorem hard_le (hn : threshold ≤ N) (b : Bool) :
    joint N + unused N b ≤ (hard N b).card := by
  have hc := Nat.cast_le (α:=ℝ) |>.mpr (card_le_card (A96N08.unpaid_sub hn b))
  have hh : A96N08.best N ≤ A96N08.residual N b := by
    cases b
    · exact min_le_left _ _
    · exact min_le_right _ _
  linarith only [hc,hh,joint_le hn,A96N08.residual_exact hn b]

#print axioms coverage
#print axioms joint_exact
#print axioms joint_gain
#print axioms hard_le

def price96 (N : ℕ) := 0.8718115527776867234298808208 * H N +
    A96N08.extra N + Risk96.release N

theorem margin (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N + (price96 N - joint N) < (D b170 N:ℝ) := by
  have hs := Nat.cast_le (α:=ℝ) |>.mpr (A95N18.exact_split hn)
  push_cast at hs
  have hx := congrArg (Nat.cast (R:=ℝ)) (B95N17.exact_count hn)
  rw [Nat.cast_add] at hx
  have hc := congrArg (Nat.cast (R:=ℝ))
    (show (Square94.simple N).card + (Square94.repeated N).card = (Distinct94.accepted N).card
      from card_filter_add_card_filter_not Squarefree)
  rw [Nat.cast_add] at hc
  unfold price96 A96N08.extra Risk96.release
  linarith only [hs,hx,hc,A96N11.many hn he,Square94.tiny hn,B95N17.bad_tiny hn,
    P13.hpos (above hn),effective_le hn he,joint_exact N]

theorem price_floor (hn : threshold ≤ N) (he : Even N) :
    0.872212102526370885993416473891 * H N + A96N08.extra N +
      Risk96.premium N + A96N11.supplement N < price96 N := by
  unfold price96
  linarith only [Risk96.gain hn he]

theorem improves (hn : threshold ≤ N) (b : Bool) :
    Risk96.hardPrice N b - (hard N b).card < price96 N - joint N := by
  unfold Risk96.hardPrice price96
  linarith only [hard_le hn b,P13.hpos (above hn)]

#print axioms margin
#print axioms price_floor
#print axioms improves

/-! Explicit upper bounds with the two excesses and their common part exposed. -/
def leftovers (N : ℕ) := (B95N17.bad N).card + A96N12.positive N + A96N12.recovered N
def other (N : ℕ) := B95N11.bonus N / 2 +
  (A93N10.hits N).card + (A95N18.supplement N).card + leftovers N

theorem other_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ other N := by
  have h1 := B95N11.bonus_nn N
  have h2 := (A96N12.positive_range hn he).1
  have h3 := A96N12.recovered_nn N
  unfold other leftovers
  positivity

theorem joint_upper (hn : threshold ≤ N) (he : Even N) :
    joint N + single N + A96N12.tail N + leftovers N <
      4.5526253787412237193376786 * H N + B95N20.credit N := by
  have h := A96N12.best_gap hn he
  unfold Pair95.quadLimit Pair95.limit Pair95.retained A96N12.spare at h
  have hl : single N ≤ effective N := le_max_left _ _
  unfold leftovers
  linarith only [h,hl,joint_exact N,P13.hpos (above hn)]

lemma combined_le (hp : P ∈ affordable N) :
    gross N P ≤ effective N + A96N11.supplement N := by
  exact (gross_le hp).trans (sub_le_iff_le_add.mp (le_max_right _ _))

lemma reserve_floor (hn : threshold ≤ N) (he : Even N) :
    saved N + 1.2527022538843782146453e-21 * H N ≤ reserve N := by
  have h := mul_le_mul_of_nonneg_right (A96N11.extra_floor hn he)
    (Nat.cast_nonneg (α:=ℝ) (Extent94.box N).card)
  unfold reserve floorAt saved
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_comm]
  refine add_le_add le_rfl ?_
  linarith only [h,A96N11.scale hn,P13.hpos (above hn)]

theorem gap_for_partition (hn : threshold ≤ N) (he : Even N) (hp : P ∈ affordable N) :
    joint N - price96 N + other N + saved N +
      (side N P false + side N P true - clash N P) <
        3.075307217252253865906535077 * H N := by
  have h := Risk96.gap hn he
  unfold Risk96.limit Pair95.quadLimit Pair95.limit Pair95.retained
    Risk96.rebates A96N12.spare at h
  have hc := combined_le hp
  unfold gross at hc
  unfold price96 A96N08.extra other leftovers
  linarith only [h,hc,reserve_floor hn he,joint_exact N,P13.hpos (above hn)]

lemma full_ok (hn : threshold ≤ N) : A96N11.full N ∈ affordable N := by
  refine mem_filter.mpr ⟨A96N11.full_mem hn,?_⟩
  rw [A96N11.full,card_singleton]
  norm_num

theorem gap (hn : threshold ≤ N) (he : Even N) :
    joint N - price96 N + other N + saved N < 3.075307217252253865906535077 * H N := by
  have h := gap_for_partition hn he (full_ok hn)
  have hh (P : Finset Block) : 0 ≤ side N P false + side N P true - clash N P := by
    have h1 : clash N P ≤ side N P false := sum_le_sum fun _ _ ↦ min_le_left _ _
    have h2 : 0 ≤ side N P true := sum_nonneg fun _ _ ↦ le_max_left _ _
    linarith only [h1,h2]
  linarith only [h,hh (A96N11.full N)]

theorem disjoint_gap (hn : threshold ≤ N) (he : Even N) (hp : P ∈ affordable N)
    (hd : ∀ B ∈ P, raw N false B ≤ base N B ∨ raw N true B ≤ base N B) :
    joint N - price96 N + other N + saved N + side N P false + side N P true <
      3.075307217252253865906535077 * H N := by
  have hc : clash N P = 0 := by
    refine sum_eq_zero fun B hB ↦ ?_
    unfold excess
    rcases hd B hB with h|h
    · rw [max_eq_left (sub_nonpos.mpr h),min_eq_left (le_max_left _ _)]
    · rw [max_eq_left (sub_nonpos.mpr h),min_eq_right (le_max_left _ _)]
  linarith only [hc,gap_for_partition hn he hp]

#print axioms joint_upper
#print axioms gap_for_partition
#print axioms gap
#print axioms disjoint_gap

/-! A concrete admissible split at every natural cut, including empty ends. -/
def lowerBlock (N k : ℕ) : Block := ((small N).filter (· ≤ k),tall N)
def upperBlock (N k : ℕ) : Block := ((small N).filter (k < ·),tall N)
def bisect (N k : ℕ) : Finset Block := {lowerBlock N k,upperBlock N k}

theorem bisect_ok (hn : threshold ≤ N) (k : ℕ) : bisect N k ∈ affordable N := by
  let L := (small N).filter (· ≤ k)
  let U := (small N).filter (k < ·)
  have hs := A95N11.small_band hn
  have ht : A88N05.PrimeBand (tall N) N := A88N05.band_above hn (by norm_num)
  have hl : A88N05.PrimeBand L N := by
    refine ⟨fun r hr ↦ hs.point r (mem_filter.mp hr).1,?_⟩
    intro r hr s hs' t ht' hrt hts
    exact mem_filter.mpr ⟨hs.between r (mem_filter.mp hr).1 s (mem_filter.mp hs').1
      t ht' hrt hts,hts.trans (mem_filter.mp hs').2⟩
  have hu : A88N05.PrimeBand U N := by
    refine ⟨fun r hr ↦ hs.point r (mem_filter.mp hr).1,?_⟩
    intro r hr s hs' t ht' hrt hts
    exact mem_filter.mpr ⟨hs.between r (mem_filter.mp hr).1 s (mem_filter.mp hs').1
      t ht' hrt hts,(mem_filter.mp hr).2.trans_le hrt⟩
  have hd : Disjoint (cell N (lowerBlock N k)) (cell N (upperBlock N k)) := by
    refine disjoint_left.mpr fun x h1 h2 ↦ ?_
    have hL : x.1 ∈ L := (mem_product.mp (mem_filter.mp h1).1).1
    have hU : x.1 ∈ U := (mem_product.mp (mem_filter.mp h2).1).1
    exact (mem_filter.mp hU).2.not_ge (mem_filter.mp hL).2
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr ?_,?_,?_,?_⟩,?_⟩
  · intro B hB
    rcases mem_insert.mp hB with hB|hB
    · rw [hB]
      exact mem_product.mpr ⟨mem_powerset.mpr (filter_subset _ _),mem_powerset.mpr (Subset.refl _)⟩
    rw [mem_singleton.mp hB]
    exact mem_product.mpr ⟨mem_powerset.mpr (filter_subset _ _),mem_powerset.mpr (Subset.refl _)⟩
  · intro B hB C hC hne
    simp only [bisect,mem_coe,mem_insert,mem_singleton] at hB hC
    rcases hB with rfl|rfl <;> rcases hC with rfl|rfl
    · exact (hne rfl).elim
    · exact hd
    · exact hd.symm
    · exact (hne rfl).elim
  · ext x
    simp only [bisect,mem_biUnion,mem_insert,mem_singleton,exists_eq_or_imp,
      exists_eq_left,lowerBlock,upperBlock,cell,region,mem_filter,mem_product,Extent94.box]
    by_cases h : x.1 ≤ k
    · simp [h,not_lt.mpr h]
    · simp [h,lt_of_not_ge h]
  · intro B hB
    rcases mem_insert.mp hB with hB|hB
    · rw [hB]; exact ⟨hl,ht⟩
    rw [mem_singleton.mp hB]; exact ⟨hu,ht⟩
  · refine le_trans (card_insert_le _ _) ?_
    rw [card_singleton]
    norm_num
#print axioms bisect_ok

/-! Direct estimates of the intersection. The signed common charge can be
negative when a line that wins globally is unfavorable on a subrectangle. -/
def common (N : ℕ) (P : Finset Block) :=
  ∑ B ∈ P, min (raw N false B) (raw N true B)

lemma common_le (hp : P ∈ partitions N) :
    common N P ≤ min (payment N false) (payment N true) := by
  rw [← raw_sum hp false,← raw_sum hp true]
  exact le_min (sum_le_sum fun _ _ ↦ min_le_left _ _)
    (sum_le_sum fun _ _ ↦ min_le_right _ _)

lemma signed_cover (hp : P ∈ partitions N) :
    payment N false + payment N true - common N P ≤ gross N P := by
  have hh := collect_eq hp
  unfold collect at hh
  have hv : gross N P = ∑ B ∈ P,
      (base N B + max (excess N false B) (excess N true B)) := sub_left_inj.mp hh
  rw [← raw_sum hp false,← raw_sum hp true,common,hv,← sum_add_distrib,← sum_sub_distrib]
  refine sum_le_sum fun B _ ↦ ?_
  have h (b : Bool) : raw N b B ≤ base N B + excess N b B :=
    le_add_of_sub_left_le (le_max_right _ _)
  have hm := min_add_max (raw N false B) (raw N true B)
  rw [add_max]
  exact le_trans (le_of_eq (by linarith only [hm] :
    raw N false B + raw N true B - min (raw N false B) (raw N true B) =
      max (raw N false B) (raw N true B))) (max_le_max (h false) (h true))

theorem overlap_le (hp : P ∈ affordable N) :
    deduction N ≤ common N P + A96N11.supplement N := by
  unfold deduction
  linarith only [signed_cover (mem_filter.mp hp).1,combined_le hp]

def thresholdBoth (N : ℕ) :=
  0.872212102526370885993416473891 * H N + A96N08.extra N + Risk96.premium N +
    unused N false + unused N true + (twice N).card

/-- Test the intersection directly without evaluating the optimized pool.
Each erased tuple common to both sides contributes back exactly once. -/
theorem both_margin (hn : threshold ≤ N) (he : Even N) (hp : P ∈ affordable N) :
    (3439258:ℝ)/10^12 * H N +
      (thresholdBoth N - common N P - (both N).card) < (D b170 N:ℝ) := by
  have h := margin hn he
  unfold joint at h
  unfold thresholdBoth
  linarith only [h,price_floor hn he,overlap_le hp,remainder_ge hn false,remainder_ge hn true]

theorem cut_margin (hn : threshold ≤ N) (he : Even N) (k : ℕ) :
    (3439258:ℝ)/10^12 * H N +
      (thresholdBoth N - common N (bisect N k) - (both N).card) < (D b170 N:ℝ) :=
  both_margin hn he (bisect_ok hn k)

/-- No deduction for the funding when positive signed supports are disjoint. -/
theorem disjoint_margin (hn : threshold ≤ N) (he : Even N) (hp : P ∈ affordable N)
    (hd : ∀ B ∈ P, raw N false B ≤ 0 ∨ raw N true B ≤ 0) :
    (3439258:ℝ)/10^12 * H N + (thresholdBoth N - (both N).card) < (D b170 N:ℝ) := by
  have h : common N P ≤ 0 := sum_nonpos fun B hB ↦ min_le_iff.mpr (hd B hB)
  linarith only [h,both_margin hn he hp]

/-- A completely explicit finite criterion for the original count. -/
theorem point (hn : threshold ≤ N) (he : Even N) (k : ℕ)
    (h : ((both N).card:ℝ) + common N (bisect N k) ≤ thresholdBoth N) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  linarith only [cut_margin hn he k,h]

#print axioms common_le
#print axioms signed_cover
#print axioms both_margin
#print axioms cut_margin
#print axioms disjoint_margin
#print axioms point
end Article169.A97N08
