import Pair95
import B95N08

/-! Explicit binomial contributions to the lower Rosser error in the original box.
A stopped prefix is counted by its length and its set of prime factors. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 65536
open scoped Classical
namespace Article169.A96N08
open Finset Real
open GoldbachBelowTwo.Sieve GoldbachBelowTwo.Sieve.Linear
  GoldbachBelowTwo.Lower170 GoldbachBelowTwo.Lower170.Wire
open A90N09.Joint (radius cutPrimes)
open A93N08 (factors)
open B95N08 (returns stops stopped)
open A94N19 (back screened row)
open Annulus94 (small tall)
open A88N05 (region)
open C86N05 (rem)
open Extent94 (box)
open Composite94 (saved)
open B95N17 (actual Quad)
attribute [local irreducible] Mertens52.start
variable {N k p : ℕ} {R : ℝ} {T U : Finset ℕ} {x : ℕ × ℕ}

/-- Before appending the minimum, only the even prefix lengths are tested.
For odd k the longest test therefore has degree at most k+1. -/
lemma pass (hk : Odd k) (hc : T.card ≤ k)
    (hb : ∀ q ∈ T, 1 ≤ q ∧ (q:ℝ)^(k+1) < R) : DMinus R T := by
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    rcases T.eq_empty_or_nonempty with he|h
    · rw [he]
      simp [DMinus,descPrimes,riCond]
    let a := T.min' h
    let b := T.max' h
    have ha : a ∈ T := min'_mem _ h
    have hmax : b ∈ T := max'_mem _ h
    have hlt : ∀ q ∈ T.erase a, a < q := by
      intro q hq
      obtain ⟨hne,ht⟩ := mem_erase.mp hq
      exact lt_of_le_of_ne (min'_le _ q ht) hne.symm
    have hs := erase_ssubset ha
    have hi := ih _ hs ((card_le_card hs.subset).trans hc)
      (fun q hq ↦ hb q (hs.subset hq))
    rw [← insert_erase ha,B95N08.append_min hlt]
    refine ⟨hi,fun ho ↦ ?_⟩
    have hl := card_lt_card hs
    have hd : (T.erase a).card + 3 ≤ k+1 := by
      obtain ⟨i,hi⟩ := Nat.not_even_iff_odd.mp ho
      obtain ⟨j,hj⟩ := hk
      omega
    have hp : (∏ q ∈ T.erase a, (q:ℝ)) ≤ (b:ℝ)^(T.erase a).card := by
      rw [← prod_const]
      simpa only [Nat.cast_prod] using (Nat.cast_le (α:=ℝ)).mpr (Finset.prod_le_prod (s:=T.erase a) (f:=fun q ↦ q) (g:=fun _ ↦ b)
        fun q hq ↦ le_max' _ _ (hs.subset hq))
    have hab : (a:ℝ) ≤ b := Nat.cast_le.mpr (le_max' _ _ ha)
    have hb1 : (1:ℝ) ≤ b := by exact_mod_cast (hb b hmax).1
    refine lt_of_le_of_lt ?_ (hb b hmax).2
    refine le_trans ?_ (pow_le_pow_right₀ hb1 hd)
    rw [pow_add]
    exact mul_le_mul hp (pow_le_pow_left₀ (Nat.cast_nonneg a) hab 3)
      (by positivity) (by positivity)

/-- The two power inequalities impose no restriction on unwanted factors above p. -/
def band (R : ℝ) (U : Finset ℕ) (p k : ℕ) :=
  (U.erase p).filter fun q : ℕ ↦ 1 ≤ q ∧ (q:ℝ)^(k+1) < R ∧ R ≤ (q:ℝ)^k * p^3

lemma band_stops (hk : Odd k) :
    (band R U p k).powersetCard k ⊆ stops R U p := by
  intro T hT
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp hT
  have hb := fun (q : ℕ) (hq : q ∈ T) ↦ (mem_filter.mp (hs hq)).2
  refine mem_filter.mpr ⟨mem_powerset.mpr (hs.trans (filter_subset ..)),?_,?_,?_⟩
  · rw [hc]
    exact Nat.not_even_iff_odd.mpr hk
  · exact pass hk hc.le fun q hq ↦ ⟨(hb q hq).1,(hb q hq).2.1⟩
  · have h : T.Nonempty := card_pos.mp (by rw [hc]; exact hk.pos)
    have hh := (hb (T.min' h) (min'_mem _ h)).2.2
    refine hh.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    rw [← hc,← prod_const]
    simpa only [Nat.cast_prod] using (Nat.cast_le (α:=ℝ)).mpr (Finset.prod_le_prod (s:=T) (f:=fun _ ↦ T.min' h) (g:=fun q ↦ q)
      fun q hq ↦ min'_le _ _ hq)

def lengths (U : Finset ℕ) := (range U.card).filter Odd

def bins (R : ℝ) (U : Finset ℕ) (p : ℕ) :=
  ∑ k ∈ lengths U, (band R U p k).card.choose k

theorem bins_le (R : ℝ) (U : Finset ℕ) (p : ℕ) :
    bins R U p ≤ (stops R U p).card := by
  let F := fun k ↦ (band R U p k).powersetCard k
  have hd : (↑(lengths U) : Set ℕ).PairwiseDisjoint F := by
    intro i _ j _ hij
    exact disjoint_left.mpr fun _ hi hj ↦ hij
      ((mem_powersetCard.mp hi).2.symm.trans (mem_powersetCard.mp hj).2)
  have hs : (lengths U).biUnion F ⊆ stops R U p := by
    intro T hT
    obtain ⟨k,hk,ht⟩ := mem_biUnion.mp hT
    exact band_stops (mem_filter.mp hk).2 ht
  have hh := card_le_card hs
  rw [card_biUnion hd] at hh
  simpa only [F,card_powersetCard,bins] using hh

def unitsAt (N : ℕ) (U : Finset ℕ) : ℕ :=
  if h : U.Nonempty then
    let p := U.min' h
    if Mertens52.start ≤ p then bins (radius N) U p else 0
  else 0

def units (N : ℕ) (x : ℕ × ℕ) := unitsAt N (factors N x)

theorem units_le (N : ℕ) (x : ℕ × ℕ) : units N x ≤ (returns N x).card := by
  unfold units unitsAt returns
  split
  · dsimp only
    split
    · exact bins_le _ _ _
    · exact Nat.zero_le _
  · exact Nat.zero_le _

def total (N : ℕ) := ∑ x ∈ box N, units N x

theorem total_le (hn : threshold ≤ N) : (total N : ℝ) ≤ saved N := by
  rw [total,Nat.cast_sum,← B95N08.saved_exact hn]
  exact sum_le_sum fun x _ ↦ Nat.cast_le.mpr (units_le N x)

#print axioms pass
#print axioms band_stops
#print axioms total_le

/-- Cardinality of any explicitly exhibited sub-band gives a binomial payment. -/
theorem bin_floor (hp : p ∈ factors N x) (hmin : ∀ q ∈ factors N x, p ≤ q)
    (hw : Mertens52.start ≤ p) (hk : Odd k)
    (hs : T ⊆ band (radius N) (factors N x) p k) :
    T.card.choose k ≤ units N x := by
  have h : (factors N x).Nonempty := ⟨p,hp⟩
  have he : (factors N x).min' h = p := le_antisymm (min'_le _ p hp) (hmin _ (min'_mem _ h))
  rw [units,unitsAt,dite_eq_left h]
  dsimp only
  rw [he,ite_eq_left hw]
  by_cases ht : T.card < k
  · rw [Nat.choose_eq_zero_of_lt ht]; exact Nat.zero_le _
  have hl := (le_of_not_gt ht).trans_lt ((card_le_card
    (hs.trans (filter_subset ..))).trans_lt (card_lt_card (erase_ssubset hp)))
  refine le_trans (Nat.choose_le_choose k (card_le_card hs)) ?_
  exact single_le_sum (f:=fun j ↦ (band (radius N) (factors N x) p j).card.choose j)
    (fun _ _ ↦ Nat.zero_le _) (mem_filter.mpr ⟨mem_range.mpr hl,hk⟩ : k ∈ lengths (factors N x))

/-- Four cut factors give one unit, six give ten, and further factors
outside the displayed interval do not invalidate these payments. -/
theorem triple_floor (hn : threshold ≤ N) (hp : p ∈ factors N x)
    (hmin : ∀ q ∈ factors N x, p ≤ q) (hw : Mertens52.start ≤ p)
    (hl : (N:ℝ)^(1/12:ℝ) ≤ p)
    (hs : T ⊆ (factors N x).erase p)
    (hu : ∀ q ∈ T, (q:ℝ) ≤ (N:ℝ)^(0.12499999999999999999:ℝ)) :
    T.card.choose 3 ≤ units N x := by
  have hN : (1:ℝ) < N := by exact_mod_cast above hn
  refine bin_floor hp hmin hw (by decide : Odd 3) ?_
  intro q hq
  have he := hs hq
  have hqp := hmin q (mem_erase.mp he).2
  have hpos := (Nat.mem_primeFactors.mp (mem_erase.mp he).2).1.pos
  refine mem_filter.mpr ⟨he,hpos,?_,?_⟩
  · refine lt_of_le_of_lt (pow_le_pow_left₀ (Nat.cast_nonneg q) (hu q hq) _) ?_
    rw [← rpow_mul_natCast (Nat.cast_nonneg N),radius]
    exact rpow_lt_rpow_of_exponent_lt hN (by norm_num)
  · refine le_trans ?_ (mul_le_mul
      (pow_le_pow_left₀ (by positivity) (hl.trans (Nat.cast_le.mpr hqp)) 3)
      (pow_le_pow_left₀ (by positivity) hl 3) (by positivity) (by positivity))
    rw [← sq,← pow_mul,← rpow_mul_natCast (Nat.cast_nonneg N),radius]
    exact rpow_le_rpow_of_exponent_le hN.le (by norm_num)

#print axioms bin_floor
#print axioms triple_floor

/-! Rows may be indexed by either prime of the right-hand product.
The two orientations are alternatives and must never be added. -/
def first (N : ℕ) (b : Bool) := if b then tall N else small N
def second (N : ℕ) (b : Bool) := if b then small N else tall N
def turn (b : Bool) (x : ℕ × ℕ) := if b then x.swap else x
def line (N : ℕ) (b : Bool) (r : ℕ) := region {r} (second N b) N
def tuples (N : ℕ) (b : Bool) (r : ℕ) :=
  (actual N).filter fun z ↦ turn b z.2 ∈ line N b r
def rough (N : ℕ) (b : Bool) (r : ℕ) := (line N b r).filter (screened N)
def others (N : ℕ) (b : Bool) (r : ℕ) :=
  rough N b r \ (tuples N b r).image (fun z ↦ turn b z.2)
def cost (N : ℕ) (b : Bool) (r : ℕ) :=
  A95N11.rate * (CN N / log N) * (line N b r).card - Clip94.choose N (second N b) r
def supply (N : ℕ) (b : Bool) (r : ℕ) := ∑ x ∈ line N b r, units N x
def credit (N : ℕ) (b : Bool) (r : ℕ) :=
  max (supply N b r : ℝ) ((rough N b r).card - cost N b r)

variable {z : Quad} {r : ℕ}

theorem turn_left (b : Bool) (hz : z ∈ actual N) :
    rem N (turn b z.2) = B95N17.left z := by
  have he := (mem_filter.mp (mem_filter.mp hz).1).2.2.2.2.2.2.2.2.1
  change z.1.1*z.1.2 + z.2.1*z.2.2 = N at he
  cases b <;> simp only [turn,Bool.false_eq_true,ite_false,ite_true,rem,
    Prod.fst_swap,Prod.snd_swap,B95N17.left]
  · omega
  · rw [Nat.mul_comm z.2.2]; omega

theorem turn_screened (hn : threshold ≤ N) (b : Bool) (hz : z ∈ actual N) :
    screened N (turn b z.2) := by
  have hh := B95N17.of_four (mem_filter.mp (mem_filter.mp hz).1).2 (mem_filter.mp hz).2
  have hp := (mem_filter.mp hh).1
  have hc := (mem_filter.mp (mem_filter.mp hp).1).1
  obtain ⟨ha,hp'⟩ := mem_filter.mp hc
  obtain ⟨h1,_,h3⟩ := (Distinct94.shape hn ha).2.2.resolve_left hp'
  unfold screened
  rw [turn_left b hz]
  refine ⟨h1,hp',fun p hq hd ↦ ?_⟩
  have hl := S10.small_lt_z hn hq
  have hprime : p.Prime := Sift.is_prime N _ p hq
  exact hl.not_ge (h3 p (Nat.mem_primeFactors_iff_mem_primeFactorsList.mp
    (Nat.mem_primeFactors.mpr ⟨hprime,hd,(zero_lt_one.trans h1).ne'⟩)))

theorem rough_split (hn : threshold ≤ N) (b : Bool) (r : ℕ) :
    (others N b r).card + (tuples N b r).card = (rough N b r).card := by
  have hs : (tuples N b r).image (fun z ↦ turn b z.2) ⊆ rough N b r := by
    intro x hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    exact mem_filter.mpr ⟨(mem_filter.mp hz).2,turn_screened hn b (mem_filter.mp hz).1⟩
  have hi : Set.InjOn (fun z : Quad ↦ turn b z.2) (↑(tuples N b r) : Set Quad) := by
    intro z hz w hw he
    have ha := (mem_filter.mp hz).1
    have hb := (mem_filter.mp hw).1
    apply B95N17.unique N (mem_filter.mp ha).1 (mem_filter.mp hb).1
    rw [← turn_left b ha,← turn_left b hb]
    exact congrArg (rem N) he
  have h := card_sdiff_add_card_eq_card hs
  rw [card_image_of_injOn hi] at h
  exact h

lemma local_credit (hn : threshold ≤ N) (b : Bool) (r : ℕ) :
    credit N b r ≤ row N (second N b) (back N) r +
      max 0 (Clip94.choose N (second N b) r - row N (second N b) (A95N11.net N) r) := by
  refine max_le ?_ ?_
  · refine le_trans ?_ (le_add_of_nonneg_right (le_max_left _ _))
    rw [supply,Nat.cast_sum]
    refine sum_le_sum fun x hx ↦ ?_
    exact (Nat.cast_le.mpr (units_le N x)).trans (B95N08.returns_le hn hx)
  · have h := le_max_right (0:ℝ)
      (Clip94.choose N (second N b) r - row N (second N b) (A95N11.net N) r)
    simp only [cost,rough,line,row,A95N11.net,sum_sub_distrib,sum_add_distrib,sum_const,
      nsmul_eq_mul,sum_boole] at h ⊢
    linarith only [h]

def payment (N : ℕ) (b : Bool) := ∑ r ∈ first N b, credit N b r

theorem payment_le (hn : threshold ≤ N) (b : Bool) :
    payment N b ≤ saved N + A95N11.gain N := by
  have hg : A95N11.rebate N (first N b) (second N b) ≤ A95N11.gain N := by
    cases b
    · exact le_max_left _ _
    · exact le_max_right _ _
  have hb : (∑ r ∈ first N b, row N (second N b) (back N) r) = saved N := by
    rw [A94N19.rows]
    cases b
    · rfl
    · exact A94N19.swapped N (small N) (tall N) (back N) (fun x ↦ by
        simp only [back,A90N09.Joint.payment,Prod.fst_swap,Prod.snd_swap,Nat.mul_comm x.2 x.1])
  refine le_trans ?_ (add_le_add hb.le hg)
  rw [A95N11.rebate,← sum_add_distrib]
  exact sum_le_sum fun r _ ↦ local_credit hn b r

#print axioms turn_screened
#print axioms rough_split
#print axioms payment_le

/-- Whole tuples payable in a row. The exact real remainder is kept separately. -/
def slots (N : ℕ) (b : Bool) (r : ℕ) :=
  min (tuples N b r).card ⌊credit N b r⌋₊

private theorem selection (N : ℕ) (b : Bool) (r : ℕ) :
    ∃ F ⊆ tuples N b r, F.card = slots N b r := by
  have h : 0 < ((tuples N b r).powersetCard (slots N b r)).card := by
    rw [card_powersetCard]
    exact Nat.choose_pos (min_le_left _ _)
  obtain ⟨F,hF⟩ := card_pos.mp h
  exact ⟨F,mem_powersetCard.mp hF⟩

/-- Only the number of erased tuples matters, so any subfamily of that size works. -/
def erased (N : ℕ) (b : Bool) (r : ℕ) : Finset Quad := (selection N b r).choose

lemma erased_spec (N : ℕ) (b : Bool) (r : ℕ) :
    erased N b r ⊆ tuples N b r ∧ (erased N b r).card = slots N b r :=
  (selection N b r).choose_spec

theorem erase_all (hn : threshold ≤ N) (b : Bool)
    (h : (tuples N b r).card ≤ supply N b r ∨ cost N b r ≤ (others N b r).card) :
    erased N b r = tuples N b r := by
  have hc : ((tuples N b r).card:ℝ) ≤ credit N b r := by
    rcases h with hs|ho
    · exact (Nat.cast_le.mpr hs).trans (le_max_left _ _)
    have hh := congrArg (Nat.cast (R:=ℝ)) (rough_split hn b r)
    rw [Nat.cast_add] at hh
    refine le_trans ?_ (le_max_right _ _)
    linarith only [ho,hh]
  apply eq_of_subset_of_card_le (erased_spec N b r).1
  rw [(erased_spec N b r).2,slots]
  exact le_min le_rfl (Nat.le_floor hc)

def paid (N : ℕ) (b : Bool) := (first N b).biUnion (erased N b)
def unpaid (N : ℕ) (b : Bool) := actual N \ paid N b
def unused (N : ℕ) (b : Bool) :=
  ∑ r ∈ first N b, (credit N b r - slots N b r)

lemma paid_sub (N : ℕ) (b : Bool) : paid N b ⊆ actual N := by
  intro z hz
  obtain ⟨r,_,hr⟩ := mem_biUnion.mp hz
  exact (mem_filter.mp ((erased_spec N b r).1 hr)).1

lemma tuple_row (b : Bool) (hz : z ∈ tuples N b r) : (turn b z.2).1 = r :=
  mem_singleton.mp (mem_product.mp (mem_filter.mp (mem_filter.mp hz).2).1).1

theorem paid_count (N : ℕ) (b : Bool) :
    (paid N b).card = ∑ r ∈ first N b, slots N b r := by
  have hd : (↑(first N b) : Set ℕ).PairwiseDisjoint (erased N b) := by
    intro i _ j _ hij
    refine disjoint_left.mpr fun z hi hj ↦ hij ?_
    exact (tuple_row b ((erased_spec N b i).1 hi)).symm.trans
      (tuple_row b ((erased_spec N b j).1 hj))
  rw [paid,card_biUnion hd]
  exact sum_congr rfl fun r _ ↦ (erased_spec N b r).2

theorem unused_nn (N : ℕ) (b : Bool) : 0 ≤ unused N b := by
  refine sum_nonneg fun r _ ↦ sub_nonneg.mpr ?_
  have hc : 0 ≤ credit N b r := (Nat.cast_nonneg _).trans (le_max_left _ _)
  exact (Nat.cast_le.mpr (min_le_right _ _)).trans (Nat.floor_le hc)

theorem paid_exact (N : ℕ) (b : Bool) :
    ((paid N b).card:ℝ) + unused N b = payment N b := by
  rw [paid_count,Nat.cast_sum,unused,sum_sub_distrib,payment]
  ring

theorem paid_le (hn : threshold ≤ N) (b : Bool) :
    ((paid N b).card:ℝ) + unused N b ≤ saved N + A95N11.gain N := by
  rw [paid_exact]
  exact payment_le hn b

/-- The residual may be negative. In particular a row with sufficiently many
other screened composites is removed completely even in the absence of returns. -/
def netRow (N : ℕ) (b : Bool) (r : ℕ) :=
  min (((tuples N b r).card:ℝ) - supply N b r) (cost N b r - (others N b r).card)

theorem netRow_eq (hn : threshold ≤ N) (b : Bool) (r : ℕ) :
    netRow N b r + credit N b r = (tuples N b r).card := by
  have hh := congrArg (Nat.cast (R:=ℝ)) (rough_split hn b r)
  rw [Nat.cast_add] at hh
  unfold netRow credit
  simp only [min_def,max_def]
  split_ifs <;> linarith

def extra (N : ℕ) := B95N11.bonus N / 2 + B95N20.credit N +
  (A93N10.hits N).card + (A95N18.supplement N).card

theorem extra_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ extra N := by
  unfold extra
  have := B95N11.bonus_nn N
  have := B95N20.credit_nn hn he
  positivity

theorem retained_floor (hn : threshold ≤ N) (b : Bool) :
    ((paid N b).card:ℝ) + unused N b + extra N ≤ Pair95.retained N := by
  unfold extra Pair95.retained
  linarith only [paid_le hn b]

theorem cancel (hn : threshold ≤ N) (he : Even N) (b : Bool) :
    (3439258:ℝ)/10^12 * H N +
      (0.8718115527776867234298806 * H N - H N / 10^150 + extra N +
       unused N b - (unpaid N b).card) < (D b170 N:ℝ) := by
  have hc : ((unpaid N b).card:ℝ) + (paid N b).card = (actual N).card := by
    rw [← Nat.cast_add,unpaid,card_sdiff_add_card_eq_card (paid_sub N b)]
  have hh := Pair95.quadMargin hn he
  unfold Pair95.quadLimit Pair95.limit at hh
  linarith only [hh,hc,retained_floor hn b]

#print axioms erase_all
#print axioms paid_count
#print axioms paid_le
#print axioms netRow_eq
#print axioms retained_floor
#print axioms cancel

/-- The shell outside the original box remains fully charged. -/
def outside (N : ℕ) := (actual N).filter fun z ↦ z.2 ∉ box N

lemma turn_box (N : ℕ) (b : Bool) (x : ℕ × ℕ) :
    turn b x ∈ region (first N b) (second N b) N ↔ x ∈ box N := by
  cases b
  · rfl
  · simp only [Extent94.box,region,turn,first,second,ite_true,mem_filter,mem_product,Prod.fst_swap,
      Prod.snd_swap,Nat.mul_comm x.2 x.1]
    tauto

theorem split (N : ℕ) (b : Bool) :
    (actual N).card = (outside N).card + ∑ r ∈ first N b, (tuples N b r).card := by
  have hd : (↑(first N b) : Set ℕ).PairwiseDisjoint (tuples N b) := by
    intro i _ j _ hij
    exact disjoint_left.mpr fun _ hi hj ↦ hij ((tuple_row b hi).symm.trans (tuple_row b hj))
  have hc : (first N b).biUnion (tuples N b) =
      (actual N).filter (fun z ↦ z.2 ∈ box N) := by
    ext z
    rw [mem_biUnion,mem_filter,← turn_box N b]
    constructor
    · rintro ⟨r,hr,hz⟩
      obtain ⟨ha,hx⟩ := mem_filter.mp hz
      obtain ⟨hy,hu⟩ := mem_filter.mp hx
      obtain ⟨hi,hj⟩ := mem_product.mp hy
      exact ⟨ha,mem_filter.mpr ⟨mem_product.mpr ⟨(mem_singleton.mp hi).symm ▸ hr,hj⟩,hu⟩⟩
    · rintro ⟨ha,hz⟩
      obtain ⟨hy,hu⟩ := mem_filter.mp hz
      obtain ⟨hi,hj⟩ := mem_product.mp hy
      exact ⟨_,hi,mem_filter.mpr ⟨ha,mem_filter.mpr
        ⟨mem_product.mpr ⟨mem_singleton_self _,hj⟩,hu⟩⟩⟩
  rw [← card_biUnion hd,hc,add_comm,outside,card_filter_add_card_filter_not]

def residual (N : ℕ) (b : Bool) : ℝ :=
  (outside N).card + ∑ r ∈ first N b, netRow N b r

theorem residual_eq (hn : threshold ≤ N) (b : Bool) :
    residual N b + payment N b = (actual N).card := by
  rw [split N b,Nat.cast_add,Nat.cast_sum,residual,payment,add_assoc,← sum_add_distrib]
  exact congrArg (_ + · : ℝ → ℝ) (sum_congr rfl fun r _ ↦ netRow_eq hn b r)

theorem residual_exact (hn : threshold ≤ N) (b : Bool) :
    residual N b = ((unpaid N b).card:ℝ) - unused N b := by
  have hc : ((unpaid N b).card:ℝ) + (paid N b).card = (actual N).card := by
    rw [← Nat.cast_add,unpaid,card_sdiff_add_card_eq_card (paid_sub N b)]
  linarith only [paid_exact N b,residual_eq hn b,hc]

theorem total_payment (N : ℕ) (b : Bool) : (total N:ℝ) ≤ payment N b := by
  have ht : (total N:ℝ) = ∑ r ∈ first N b, (supply N b r:ℝ) := by
    simp only [total,supply,line,Nat.cast_sum]
    change _ = ∑ r ∈ first N b, row N (second N b) (fun x ↦ (units N x:ℝ)) r
    rw [A94N19.rows N (first N b) (second N b) (fun x ↦ (units N x:ℝ))]
    cases b
    · rfl
    · exact (A94N19.swapped N (small N) (tall N) (fun x ↦ (units N x:ℝ))
        (fun x ↦ by simp only [units,factors,rem,Prod.fst_swap,Prod.snd_swap,
          Nat.mul_comm x.2 x.1])).symm
  rw [ht]
  exact sum_le_sum fun r _ ↦ le_max_left _ _

def best (N : ℕ) := min (residual N false) (residual N true)

theorem best_le (hn : threshold ≤ N) :
    best N + total N ≤ (actual N).card := by
  exact (add_le_add (min_le_left _ _) (total_payment N false)).trans (residual_eq hn false).le

/-- Both optimizations performed without a choice of erased tuples. -/
theorem margin (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N +
      (0.8718115527776867234298806 * H N - H N / 10^150 / log N +
        extra N - best N) < (D b170 N:ℝ) := by
  have h := Pair95.margin hn he
  rw [B95N17.exact_count hn,Nat.cast_add] at h
  unfold Pair95.limit Pair95.retained at h
  have hh (b : Bool) :
      (3439258:ℝ)/10^12 * H N +
        (0.8718115527776867234298806 * H N - H N / 10^150 / log N +
          extra N - residual N b) < (D b170 N:ℝ) := by
    unfold extra
    linarith only [h,B95N17.bad_log hn,residual_eq hn b,payment_le hn b]
  unfold best
  rcases le_total (residual N false) (residual N true) with h|h
  · rw [min_eq_left h]; exact hh false
  · rw [min_eq_right h]; exact hh true

#print axioms split
#print axioms residual_exact
#print axioms total_payment
#print axioms best_le
#print axioms margin

/-! Two explicit exponents. These lower bounds use only divisibility and
cardinalities of sets of primes in fixed intervals. -/
def clear (N : ℕ) (x : ℕ × ℕ) (a : ℝ) : Prop :=
  ∀ p ∈ factors N x, Mertens52.start ≤ p ∧ (N:ℝ)^a ≤ p

def middle (N : ℕ) (x : ℕ × ℕ) :=
  (factors N x).filter fun q : ℕ ↦ (q:ℝ) ≤ (N:ℝ)^(0.12499999999999999999:ℝ)

def pairs (N : ℕ) (x : ℕ × ℕ) :=
  if clear N x (1/8) then (factors N x).card - 1 else 0
def triples (N : ℕ) (x : ℕ × ℕ) :=
  if clear N x (1/12) then ((middle N x).card - 1).choose 3 else 0

theorem pair_floor (hn : threshold ≤ N) (x : ℕ × ℕ) : pairs N x ≤ units N x := by
  unfold pairs
  split
  · rename_i h
    rcases (factors N x).eq_empty_or_nonempty with he|hne
    · simp [he]
    let p := (factors N x).min' hne
    have hp : p ∈ factors N x := min'_mem _ _
    have hm : ∀ q ∈ factors N x, p ≤ q := fun q hq ↦ min'_le _ q hq
    have hN : (1:ℝ) < N := by exact_mod_cast above hn
    have hl : radius N ≤ (p:ℝ)^4 := by
      refine le_trans ?_ (pow_le_pow_left₀ (by positivity) (h p hp).2 4)
      rw [← rpow_mul_natCast (Nat.cast_nonneg N),radius]
      exact rpow_le_rpow_of_exponent_le hN.le (by norm_num)
    have hs : (factors N x).erase p ⊆ band (radius N) (factors N x) p 1 := by
      intro q hq
      have hq' := (mem_erase.mp hq).2
      have h1 : 1 ≤ q := (Nat.mem_primeFactors.mp hq').1.pos
      refine mem_filter.mpr ⟨hq,h1,?_,?_⟩
      · exact lt_of_le_of_lt (pow_le_pow_right₀ (by exact_mod_cast h1 : (1:ℝ) ≤ q)
          (by decide : 1+1 ≤ 3)) (A94N08.cube hn (A94N08.factors_sub N x hq'))
      · rw [pow_one]
        rw [show (p:ℝ)^4 = (p:ℝ)*p^3 by ring] at hl
        exact hl.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hm q hq')) (by positivity))
    simpa only [Nat.choose_one_right,card_erase_of_mem hp] using
      bin_floor hp hm (h p hp).1 (by decide : Odd 1) hs
  · exact Nat.zero_le _

theorem middle_floor (hn : threshold ≤ N) (x : ℕ × ℕ) : triples N x ≤ units N x := by
  unfold triples
  split
  · rename_i h
    rcases (factors N x).eq_empty_or_nonempty with he|hne
    · simp [middle,he]
    let p := (factors N x).min' hne
    have hp : p ∈ factors N x := min'_mem _ _
    have hm : ∀ q ∈ factors N x, p ≤ q := fun q hq ↦ min'_le _ q hq
    have hs : (middle N x).erase p ⊆ (factors N x).erase p :=
      erase_subset_erase _ (filter_subset _ _)
    have hc : (middle N x).card - 1 ≤ ((middle N x).erase p).card := by
      by_cases hmem : p ∈ middle N x
      · rw [card_erase_of_mem hmem]
      rw [erase_eq_of_notMem hmem]
      exact Nat.sub_le _ _
    exact (Nat.choose_le_choose 3 hc).trans (triple_floor hn hp hm (h p hp).1 (h p hp).2
      hs fun q hq ↦ (mem_filter.mp (mem_erase.mp hq).2).2)
  · exact Nat.zero_le _

theorem combined_floor (hn : threshold ≤ N) (x : ℕ × ℕ) :
    pairs N x + triples N x ≤ units N x := by
  by_cases h : clear N x (1/8)
  · have hN : (1:ℝ) < N := by exact_mod_cast above hn
    have hem : middle N x = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun q hq ↦ ?_
      obtain ⟨hq,hu⟩ := mem_filter.mp hq
      exact (rpow_lt_rpow_of_exponent_lt hN
        (by norm_num : (0.12499999999999999999:ℝ) < 1/8)).not_ge ((h q hq).2.trans hu)
    have hz : triples N x = 0 := by simp [triples,hem]
    rw [hz,add_zero]
    exact pair_floor hn x
  rw [pairs,ite_eq_right h,zero_add]
  exact middle_floor hn x

def six (N : ℕ) := (box N).filter fun x ↦ clear N x (1/12) ∧ 6 ≤ (middle N x).card

theorem ten (hn : threshold ≤ N) :
    (∑ x ∈ box N, pairs N x) + 10 * (six N).card ≤ total N := by
  have hh : 10 * (six N).card ≤ ∑ x ∈ box N, triples N x := by
    calc
      _ = ∑ _x ∈ six N, 10 := by rw [sum_const,smul_eq_mul,Nat.mul_comm]
      _ ≤ ∑ x ∈ six N, triples N x := by
        refine sum_le_sum fun x hx ↦ ?_
        obtain ⟨hc,hm⟩ := (mem_filter.mp hx).2
        rw [triples,ite_eq_left hc]
        exact (show 10 ≤ Nat.choose 5 3 by decide).trans
          (Nat.choose_le_choose 3 (by omega))
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ Nat.zero_le _
  refine le_trans (Nat.add_le_add_left hh _) ?_
  rw [← sum_add_distrib]
  exact sum_le_sum fun x _ ↦ combined_floor hn x

theorem numerical_returns (hn : threshold ≤ N) :
    (∑ x ∈ box N, (pairs N x:ℝ)) + 10 * (six N).card ≤ saved N := by
  have h := Nat.cast_le (α:=ℝ) |>.mpr (ten hn)
  push_cast at h
  exact h.trans (total_le hn)

#print axioms combined_floor
#print axioms numerical_returns

theorem numerical_retained (hn : threshold ≤ N) :
    (∑ x ∈ box N, (pairs N x:ℝ)) + 10 * (six N).card +
      A95N11.gain N + extra N ≤ Pair95.retained N := by
  unfold Pair95.retained extra
  linarith only [numerical_returns hn]

/-- In either orientation, every unpaid tuple inside the box has to satisfy
both strict inequalities. They use only cardinalities and the original prices. -/
def hard (N : ℕ) (b : Bool) := (actual N).filter fun z : Quad ↦
  let r := (turn b z.2).1
  z.2 ∉ Extent94.box N ∨
    ((∑ x ∈ line N b r, (pairs N x + triples N x)) < (tuples N b r).card ∧
      ((others N b r).card:ℝ) < cost N b r)

theorem unpaid_sub (hn : threshold ≤ N) (b : Bool) : unpaid N b ⊆ hard N b := by
  intro z hz
  obtain ⟨ha,hp⟩ := mem_sdiff.mp hz
  refine mem_filter.mpr ⟨ha,?_⟩
  dsimp only
  by_cases h : z.2 ∈ box N
  · have hx := (turn_box N b z.2).mpr h
    obtain ⟨hy,hu⟩ := mem_filter.mp hx
    obtain ⟨hi,hj⟩ := mem_product.mp hy
    let r := (turn b z.2).1
    have ht : z ∈ tuples N b r := mem_filter.mpr ⟨ha,mem_filter.mpr
      ⟨mem_product.mpr ⟨mem_singleton_self _,hj⟩,hu⟩⟩
    have hh : ¬ ((tuples N b r).card ≤ supply N b r ∨ cost N b r ≤ (others N b r).card) := by
      intro hc
      apply hp
      exact mem_biUnion.mpr ⟨r,hi,(erase_all hn b hc).symm ▸ ht⟩
    have hl : (∑ x ∈ line N b r, (pairs N x + triples N x)) ≤ supply N b r :=
      sum_le_sum fun x _ ↦ combined_floor hn x
    exact Or.inr ⟨hl.trans_lt (lt_of_not_ge fun hs ↦ hh (.inl hs)),
      lt_of_not_ge fun hc ↦ hh (.inr hc)⟩
  exact Or.inl h

theorem hard_margin (hn : threshold ≤ N) (he : Even N) (b : Bool) :
    (3439258:ℝ)/10^12 * H N +
      (0.8718115527776867234298806 * H N - H N / 10^150 / log N +
        extra N + unused N b - (hard N b).card) < (D b170 N:ℝ) := by
  have hl : best N ≤ residual N b := by
    cases b
    · exact min_le_left _ _
    · exact min_le_right _ _
  have hc := Nat.cast_le (α:=ℝ) |>.mpr (card_le_card (unpaid_sub hn b))
  linarith only [hl,hc,residual_exact hn b,margin hn he]

#print axioms numerical_retained
#print axioms unpaid_sub
#print axioms hard_margin
end Article169.A96N08
