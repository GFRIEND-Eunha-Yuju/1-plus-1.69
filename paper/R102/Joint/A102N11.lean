import A101N11

/-! Divisor multiplicities in the prime progressions. Each proper cofactor
is priced by its own number of distinct primes. All estimates use the
original coordinate rows and the same exceptional-set allowance. -/
noncomputable section
set_option autoImplicit false
set_option exponentiation.threshold 512
set_option maxRecDepth 65536
set_option maxHeartbeats 6000000
open scoped Classical
namespace Article169.A102N11
open Finset Real
open A88N05 (region)
open Annulus94 (small tall)
open C86N05 (rem)
open A90N09.Joint (cutPrimes)
open Composite94 (saved)
open A100N10 (clean)
open Centered100 (credit score debit)
open A101N11 (divisors pass progression tariff term indicator rowCost localClean bill)
variable {N m p j r : ℕ} {x : ℕ × ℕ} {S L : Finset ℕ}


def short (m j : ℕ) := m.primeFactors.filter fun p ↦ p^j < m

/-- In a squarefree product, fewer than j distinct factors can lie
on or above the j-th root. -/
theorem short_count (hm : 1 < m) (hf : Squarefree m) (hj : 2 ≤ j) :
    m.primeFactors.card + 1 - j ≤ (short m j).card := by
  let T := m.primeFactors.filter fun p ↦ ¬p^j < m
  have hc : (short m j).card + T.card = m.primeFactors.card :=
    card_filter_add_card_filter_not (fun p ↦ p^j < m)
  suffices T.card < j by omega
  by_contra! h
  have ht : T.Nonempty := card_pos.mp (by omega)
  let a := T.min' ht
  have ha : a ∈ T := min'_mem _ _
  have hp := (Nat.mem_primeFactors.mp (mem_filter.mp ha).1).1
  have hlo : a^j ≤ m := by
    calc
      a^j ≤ a^T.card := Nat.pow_le_pow_right hp.pos h
      _ = ∏ _p ∈ T, a := (prod_const a).symm
      _ ≤ ∏ p ∈ T, p := prod_le_prod₀ (fun _ _ ↦ Nat.zero_le _)
        (fun p hq ↦ min'_le T p hq)
      _ ≤ m := Nat.le_of_dvd (zero_lt_one.trans hm)
        ((prod_dvd_prod_of_subset T m.primeFactors (fun i ↦ i) (filter_subset _ _)).trans (Nat.prod_primeFactors_dvd m))
  have heq := le_antisymm hlo (le_of_not_gt (mem_filter.mp ha).2)
  apply Nat.squarefree_iff_prime_squarefree.mp hf a hp
  rw [← sq,← heq]
  exact pow_dvd_pow a hj

theorem at_least_two (hm : 1 < m) (hc : ¬m.Prime) (hf : Squarefree m) :
    2 ≤ m.primeFactors.card := by
  have he := Nat.prod_primeFactors_of_squarefree hf
  by_contra! h
  have hpos : 0 < m.primeFactors.card := card_pos.mpr
    ⟨m.minFac,Nat.mem_primeFactors.mpr
      ⟨Nat.minFac_prime hm.ne',Nat.minFac_dvd m,(zero_lt_one.trans hm).ne'⟩⟩
  obtain ⟨p,hp⟩ := card_eq_one.mp (show m.primeFactors.card = 1 by omega)
  have hpr := (Nat.mem_primeFactors.mp (show p ∈ m.primeFactors by simp [hp])).1
  rw [hp,prod_singleton] at he
  exact hc (he ▸ hpr)

/-- The tariff only reads the cofactor and the prime progression. -/
def rank (u : ℕ) := if u.Prime then 2 else max 3 (u.primeFactors.card + 1)

theorem rank_eq (hf : Squarefree m) (hp : p ∈ m.primeFactors) (hs : p^2 < m) :
    rank (m / p) = m.primeFactors.card := by
  obtain ⟨pp,hd,hm⟩ := Nat.mem_primeFactors.mp hp
  let u := m / p
  have he : p * u = m := Nat.mul_div_cancel' hd
  have hu : 1 < u := pp.one_lt.trans (Nat.lt_of_mul_lt_mul_left
    (show p*p < p*u by rw [he,← sq]; exact hs))
  have hn : p ∉ u.primeFactors := fun h ↦ Nat.squarefree_iff_prime_squarefree.mp hf p pp
    ((Nat.dvd_div_iff_mul_dvd hd).mp (Nat.mem_primeFactors.mp h).2.1)
  have hu' : Squarefree u := fun d hd' ↦ hf d (hd'.trans (Nat.div_dvd_of_dvd hd))
  have eq : m.primeFactors = insert p u.primeFactors := by
    calc
      _ = (p*u).primeFactors := congrArg Nat.primeFactors he.symm
      _ = _ := by rw [Nat.primeFactors_mul pp.ne_zero (zero_lt_one.trans hu).ne',
        pp.primeFactors,singleton_union]
  change rank u = _
  rw [eq,card_insert_of_notMem hn,rank]
  split
  · rename_i hh
    rw [hh.primeFactors,card_singleton]
  rename_i hh
  exact max_eq_right (by have := at_least_two hu hh hu'; omega)

/-- A rule may choose the exponent separately for every cofactor rank. -/
abbrev Rule := ℕ → ℕ

def level (f : Rule) (k : ℕ) := min k (max 2 (f k))
def denom (f : Rule) (k : ℕ) := k + 1 - level f k

theorem denom_pos (f : Rule) (k : ℕ) : 0 < denom f k := by
  unfold denom level
  omega

def weight (f : Rule) (p m : ℕ) : ℝ :=
  let k := rank (m / p)
  if p ^ level f k < m then 1 / (denom f k : ℝ) else 0

def pay (L : Finset ℕ) (f : Rule) (p m : ℕ) : ℝ :=
  if pass L p m then weight f p m else 0

theorem pay_nn (L : Finset ℕ) (f : Rule) (p m : ℕ) : 0 ≤ pay L f p m := by
  simp only [pay,weight]
  split_ifs <;> positivity

theorem clean_data (hx : x ∈ clean N) :
    1 < rem N x ∧ ¬(rem N x).Prime ∧ Squarefree (rem N x) := by
  obtain ⟨hw,hf⟩ := mem_filter.mp (mem_filter.mp hx).1
  obtain ⟨hm,hc,_⟩ := (mem_filter.mp hw).2
  exact ⟨hm,hc,hf⟩

theorem included (hn : threshold ≤ N) (hL : L ⊆ cutPrimes N) (hx : x ∈ clean N)
    (hj : 2 ≤ j) (hp : p ∈ short (rem N x) j) :
    p ∈ divisors N ∧ pass L p (rem N x) ∧ rank (rem N x / p) = (rem N x).primeFactors.card := by
  obtain ⟨hd,hl⟩ := mem_filter.mp hp
  obtain ⟨pp,hp',_⟩ := Nat.mem_primeFactors.mp hd
  have hs := (Nat.pow_le_pow_right pp.pos hj).trans_lt hl
  obtain ⟨ha,hb⟩ := A101N11.place hn hL hx pp hp' hs
  exact ⟨ha,hb,rank_eq (clean_data hx).2.2 hd hs⟩

/-- All choices cover every required residue. The lower bound counts
actual contributing prime divisors, before any averaging over rows. -/
theorem covered (hn : threshold ≤ N) (hL : L ⊆ cutPrimes N) (hx : x ∈ clean N)
    (f : Rule) : 1 ≤ ∑ p ∈ divisors N, pay L f p (rem N x) := by
  let k := (rem N x).primeFactors.card
  let T := short (rem N x) (level f k)
  obtain ⟨hm,hc,hf⟩ := clean_data hx
  have hk : 2 ≤ k := at_least_two hm hc hf
  have hj : 2 ≤ level f k := le_min hk (le_max_left _ _)
  have he : ∀ p ∈ T, pay L f p (rem N x) = 1 / (denom f k : ℝ) := by
    intro p hp
    obtain ⟨_,ht,hr⟩ := included hn hL hx hj hp
    rw [pay,ite_eq_left ht]
    simp only [weight,hr]
    exact ite_eq_left (mem_filter.mp hp).2
  have hs : T ⊆ divisors N := fun _ hp ↦ (included hn hL hx hj hp).1
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f:=fun p ↦ pay L f p (rem N x))
    hs fun _ _ _ ↦ pay_nn _ _ _ _)
  rw [sum_congr rfl he,sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one]
  exact (one_le_div (Nat.cast_pos.mpr (denom_pos f k))).mpr
    (Nat.cast_le.mpr (short_count hm hf hj))


/-- All actual hits have rank between two and six. -/
theorem ranks (hn : threshold ≤ N) (hx : x ∈ clean N) :
    (rem N x).primeFactors.card ∈ Icc 2 6 := by
  have hw := A95N19.keptWide_sub N (mem_filter.mp hx).1
  have hh := (Composite94.factors hn (mem_union_left _ hw)).2
  have he : (rem N x).primeFactors.card = (rem N x).primeFactorsList.length :=
    List.toFinset_card_of_nodup (clean_data hx).2.2.nodup_primeFactorsList
  rwa [he]

def fixed (half : Bool) : Rule := fun _ ↦ if half then 2 else 3

/-- Exact multiplier removed from an R101 summand. -/
def factor (half : Bool) (k : ℕ) : ℝ :=
  if half then ((k-3:ℕ):ℝ) / 2 else ((k-3:ℕ):ℝ)

theorem factor_nn (half : Bool) (k : ℕ) : 0 ≤ factor half k := by
  cases half <;> simp [factor]
  positivity

theorem payment_identity (L : Finset ℕ) (half : Bool) (p m : ℕ) :
    term L half p m =
      (1 + factor half (rank (m / p))) * pay L (fixed half) p m := by
  by_cases hp : pass L p m
  · rw [term,pay,ite_eq_left hp,ite_eq_left hp]
    by_cases hu : (m / p).Prime
    · cases half <;> norm_num [tariff,hu,rank,factor,weight,level,fixed,denom,hp.2.1]
    let k := rank (m / p)
    have hk : 3 ≤ k := by simp [k,rank,hu]
    cases half
    · have he : level (fixed false) k = 3 := by simp [level,fixed,min_eq_right hk]
      have hd : (denom (fixed false) k : ℝ) = 1 + factor false k := by
        rw [denom,he]
        simp only [factor,Bool.false_eq_true,ite_false]
        rw [show k+1-3 = 1+(k-3) by omega,Nat.cast_add,Nat.cast_one]
      have hpos : (0:ℝ) < denom (fixed false) k := Nat.cast_pos.mpr (denom_pos _ _)
      simp only [weight,tariff,hu,Bool.false_eq_true,ite_false]
      change (if p^3 < m then (1:ℝ) else 0) = (1 + factor false k) *
        (if p^level (fixed false) k < m then 1/(denom (fixed false) k : ℝ) else 0)
      rw [he,← hd]
      split
      · field_simp
      rw [mul_zero]
    have he : level (fixed true) k = 2 := by
      simp [level,fixed,min_eq_right (show 2 ≤ k by omega)]
    have hd : (denom (fixed true) k : ℝ) = 2 * (1 + factor true k) := by
      rw [denom,he]
      simp only [factor,ite_true]
      rw [show k+1-2 = 2+(k-3) by omega,Nat.cast_add,Nat.cast_ofNat]
      ring
    have hpos : (0:ℝ) < denom (fixed true) k := Nat.cast_pos.mpr (denom_pos _ _)
    simp only [weight,tariff,hu,ite_false,ite_true]
    change (1:ℝ)/2 = (1 + factor true k) *
        (if p^level (fixed true) k < m then 1/(denom (fixed true) k : ℝ) else 0)
    rw [he,ite_eq_left hp.2.1]
    field_simp
    linarith only [hd]
  rw [term,pay,ite_eq_right hp,ite_eq_right hp,mul_zero]

theorem legacy_le (L : Finset ℕ) (half : Bool) (p m : ℕ) :
    pay L (fixed half) p m ≤ term L half p m := by
  rw [payment_identity,add_mul,one_mul]
  exact le_add_of_nonneg_right (mul_nonneg (factor_nn _ _) (pay_nn _ _ _ _))

theorem clean_identity (hx : x ∈ clean N) (hp : p ∈ divisors N)
    (L : Finset ℕ) (half : Bool) :
    term L half p (rem N x) =
      (1 + factor half (rem N x).primeFactors.card) * pay L (fixed half) p (rem N x) := by
  rw [payment_identity]
  by_cases h : pass L p (rem N x)
  · have hh := clean_data hx
    have hm := Nat.mem_primeFactors.mpr
      ⟨(mem_filter.mp hp).2.1,h.1,(zero_lt_one.trans hh.1).ne'⟩
    rw [rank_eq hh.2.2 hm h.2.1]
  simp only [pay,ite_eq_right h,mul_zero]


def site (N : ℕ) (L : Finset ℕ) (f : Rule) (m : ℕ) :=
  ∑ p ∈ divisors N, pay L f p m

def portion (N : ℕ) (L : Finset ℕ) (f : Rule) (k m : ℕ) :=
  ∑ p ∈ divisors N, if rank (m / p) = k then pay L f p m else 0

def slice (N : ℕ) (L : Finset ℕ) (r k j : ℕ) :=
  ∑ x ∈ region {r} (tall N) N, portion N L (fun _ ↦ j) k (rem N x)

def roots : Finset ℕ := Icc 2 6

theorem roots_mem : 2 ∈ roots ∧ 3 ∈ roots := by norm_num [roots]

def cheapest (N : ℕ) (L : Finset ℕ) (r k : ℕ) :=
  (roots.image (slice N L r k)).min' ((show roots.Nonempty from ⟨2,roots_mem.1⟩).image _)

def newRow (N : ℕ) (L : Finset ℕ) (r : ℕ) := ∑ k ∈ roots, cheapest N L r k
def newBill (N : ℕ) (L S : Finset ℕ) := ∑ r ∈ S, newRow N L r

theorem portion_nn (N : ℕ) (L : Finset ℕ) (f : Rule) (k m : ℕ) :
    0 ≤ portion N L f k m :=
  sum_nonneg fun p _ ↦ by split <;> first | exact le_rfl | exact pay_nn _ _ _ _

theorem portion_eq (hx : x ∈ clean N) (L : Finset ℕ) (f : Rule) :
    portion N L f (rem N x).primeFactors.card (rem N x) = site N L f (rem N x) := by
  refine sum_congr rfl fun p hp ↦ ?_
  by_cases h : pass L p (rem N x)
  · have hh := clean_data hx
    have hm := Nat.mem_primeFactors.mpr
      ⟨(mem_filter.mp hp).2.1,h.1,(zero_lt_one.trans hh.1).ne'⟩
    exact ite_eq_left (rank_eq hh.2.2 hm h.2.1)
  simp only [pay,ite_eq_right h,ite_self]

theorem portion_sum (N : ℕ) (L : Finset ℕ) (f : Rule) (m : ℕ) :
    (∑ k ∈ roots, portion N L f k m) ≤ site N L f m := by
  unfold portion site
  rw [sum_comm]
  refine sum_le_sum fun p _ ↦ ?_
  rw [sum_ite_eq]
  split
  · exact le_rfl
  exact pay_nn _ _ _ _

theorem row_cover (hn : threshold ≤ N) (hL : L ⊆ cutPrimes N) (r : ℕ) :
    localClean N r ≤ newRow N L r := by
  let F (k : ℕ) (x : ℕ × ℕ) :=
    if (rem N x).primeFactors.card = k then indicator N x else 0
  have he : localClean N r = ∑ k ∈ roots, ∑ x ∈ region {r} (tall N) N, F k x := by
    rw [sum_comm]
    refine sum_congr rfl fun x _ ↦ ?_
    unfold F
    rw [sum_ite_eq]
    by_cases hx : x ∈ clean N
    · rw [ite_eq_left (show (rem N x).primeFactors.card ∈ roots from ranks hn hx)]
    simp [indicator,hx]
  rw [he,newRow]
  refine sum_le_sum fun k _ ↦ ?_
  obtain ⟨j,_,heq⟩ := mem_image.mp (min'_mem (roots.image (slice N L r k))
    ((show roots.Nonempty from ⟨2,roots_mem.1⟩).image _))
  refine le_trans ?_ (show slice N L r k j = cheapest N L r k from heq).le
  refine sum_le_sum fun x _ ↦ ?_
  unfold F indicator
  split
  · rename_i hk
    split
    · rename_i hx
      rw [← hk,portion_eq hx]
      exact covered hn hL hx _
    exact portion_nn _ _ _ _ _
  exact portion_nn _ _ _ _ _

theorem row_le (N : ℕ) (L : Finset ℕ) (r j : ℕ) (hj : j ∈ roots) :
    newRow N L r ≤ ∑ x ∈ region {r} (tall N) N, site N L (fun _ ↦ j) (rem N x) := by
  have h : newRow N L r ≤ ∑ k ∈ roots, slice N L r k j :=
    sum_le_sum fun k _ ↦ min'_le _ _ (mem_image_of_mem _ hj)
  unfold slice at h
  rw [sum_comm] at h
  exact h.trans (sum_le_sum fun _ _ ↦ portion_sum _ _ _ _)


/-- Half a unit per prime beyond the third is always recovered on genuine
eligible residues, independently of the winning R101 branch. -/
def returned (N : ℕ) (x : ℕ × ℕ) : ℝ :=
  if x ∈ clean N then factor true (rem N x).primeFactors.card else 0

theorem returned_nn (N : ℕ) (x : ℕ × ℕ) : 0 ≤ returned N x := by
  unfold returned
  split
  · exact factor_nn _ _
  exact le_rfl

theorem site_discount (hn : threshold ≤ N) (hL : L ⊆ cutPrimes N)
    (x : ℕ × ℕ) (half : Bool) :
    site N L (fixed half) (rem N x) + returned N x ≤
      ∑ p ∈ divisors N, term L half p (rem N x) := by
  by_cases hx : x ∈ clean N
  · rw [sum_congr rfl (fun p hp ↦ clean_identity hx hp L half),← mul_sum,
      add_mul,one_mul,returned,ite_eq_left hx]
    refine add_le_add le_rfl ?_
    have hl : factor true (rem N x).primeFactors.card ≤ factor half (rem N x).primeFactors.card := by
      cases half
      · simp only [factor,Bool.false_eq_true,ite_true,ite_false]
        exact div_le_self (Nat.cast_nonneg _) (by norm_num)
      exact le_rfl
    exact hl.trans (le_mul_of_one_le_right (factor_nn _ _) (covered hn hL hx _))
  rw [returned,ite_eq_right hx,add_zero]
  exact sum_le_sum fun _ _ ↦ legacy_le _ _ _ _

def rebate (N r : ℕ) := ∑ x ∈ region {r} (tall N) N, returned N x

theorem row_discount (hn : threshold ≤ N) (hL : L ⊆ cutPrimes N) (r : ℕ) :
    newRow N L r + rebate N r ≤ rowCost N L r := by
  have h (half : Bool) : newRow N L r + rebate N r ≤ A101N11.cost N L half r := by
    have hi : newRow N L r ≤
        ∑ x ∈ region {r} (tall N) N, site N L (fixed half) (rem N x) := by
      cases half
      · exact row_le _ _ _ _ roots_mem.2
      exact row_le _ _ _ _ roots_mem.1
    refine le_trans (add_le_add hi le_rfl) ?_
    rw [rebate,← sum_add_distrib,A101N11.cost,sum_comm (s:=divisors N)]
    exact sum_le_sum fun x _ ↦ site_discount hn hL x half
  exact le_min (h false) (h true)

def refund (N : ℕ) (L S : Finset ℕ) := bill N L S - newBill N L S

theorem refund_lower (hn : threshold ≤ N) (hL : L ⊆ cutPrimes N) (S : Finset ℕ) :
    (∑ x ∈ region S (tall N) N, returned N x) ≤ refund N L S := by
  have h := sum_le_sum (s:=S) fun r _ ↦ row_discount hn hL r
  rw [sum_add_distrib] at h
  unfold rebate at h
  rw [Variation100.fibers] at h
  exact le_sub_iff_add_le'.mpr h

theorem refund_nn (hn : threshold ≤ N) (hL : L ⊆ cutPrimes N) (S : Finset ℕ) :
    0 ≤ refund N L S :=
  (sum_nonneg fun _ _ ↦ returned_nn _ _).trans (refund_lower hn hL S)


/-- An explicit progression count, using rank of the cofactor only. -/
def packets (N : ℕ) (L : Finset ℕ) (r k j : ℕ) :=
  ∑ p ∈ divisors N, ((progression N L r p).filter fun q ↦
    rank ((N-r*q) / p) = k ∧ p^j < N-r*q).card

theorem project (N : ℕ) (L : Finset ℕ) (r k j : ℕ) (hj : 2 ≤ j) (hk : j ≤ k) :
    slice N L r k j = (packets N L r k j : ℝ) / ((k+1-j:ℕ):ℝ) := by
  have he : level (fun _ ↦ j) k = j := by rw [level,max_eq_right hj,min_eq_right hk]
  unfold slice portion packets
  rw [sum_comm,Nat.cast_sum,sum_div]
  refine sum_congr rfl fun p _ ↦ ?_
  rw [region,sum_filter,sum_product,sum_singleton,← sum_boole,sum_div,
    progression,sum_filter]
  refine sum_congr rfl fun q _ ↦ ?_
  by_cases hq : r*q ≤ N
  · by_cases hp : pass L p (N-r*q)
    · by_cases hr : rank ((N-r*q) / p) = k
      · by_cases hv : p^j < N-r*q <;>
          simp [rem,pay,weight,hq,hp,hr,denom,he,hv]
      simp [rem,hq,hp,hr]
    simp [rem,hq,hp,pay]
  simp [hq]

/-- The minimum is realized with a genuine exponent in [2,k]. -/
theorem realized (N : ℕ) (L : Finset ℕ) (r : ℕ) {k : ℕ} (hk : k ∈ roots) :
    ∃ j ∈ Icc 2 k, cheapest N L r k =
      (packets N L r k j : ℝ) / ((k+1-j:ℕ):ℝ) := by
  obtain ⟨j,hj,h⟩ := mem_image.mp (min'_mem (roots.image (slice N L r k))
    ((show roots.Nonempty from ⟨2,roots_mem.1⟩).image _))
  have h2 := (mem_Icc.mp hk).1
  have hj2 := (mem_Icc.mp hj).1
  refine ⟨min k j,mem_Icc.mpr ⟨le_min h2 hj2,min_le_left _ _⟩,h.symm.trans ?_⟩
  rw [← project N L r k _ (le_min h2 hj2) (min_le_left _ _)]
  refine sum_congr rfl fun x _ ↦ sum_congr rfl fun p _ ↦ ?_
  by_cases hr : rank (rem N x / p) = k
  · have he : level (fun _ ↦ j) k = level (fun _ ↦ min k j) k := by
      simp [level,max_eq_right hj2,max_eq_right (le_min h2 hj2)]
    simp only [hr,ite_true,pay,weight,denom,he]
  simp only [ite_eq_right hr]


def newScan (N : ℕ) (L S : Finset ℕ) :=
  ∑ r ∈ S, max 0 (credit N {r} (tall N) - newRow N L r)

/-- Savings that survive the old positive-part operation. -/
def benefit (N : ℕ) (L S : Finset ℕ) :=
  ∑ r ∈ S, min (rowCost N L r - newRow N L r)
    (max 0 (credit N {r} (tall N) - newRow N L r))

theorem row_mono (hn : threshold ≤ N) (hL : L ⊆ cutPrimes N) (r : ℕ) :
    newRow N L r ≤ rowCost N L r :=
  (le_add_of_nonneg_right (sum_nonneg fun x _ ↦ returned_nn N x)).trans
    (row_discount hn hL r)

theorem benefit_bounds (hn : threshold ≤ N) (hL : L ⊆ cutPrimes N) (S : Finset ℕ) :
    0 ≤ benefit N L S ∧ benefit N L S ≤ refund N L S := by
  refine ⟨sum_nonneg fun r _ ↦ le_min (sub_nonneg.mpr (row_mono hn hL r))
    (le_max_left _ _),?_⟩
  rw [refund,bill,newBill,← sum_sub_distrib]
  exact sum_le_sum fun _ _ ↦ min_le_left _ _

theorem clip_eq {a b c : ℝ} (h : b ≤ a) :
    max 0 (c-a) + min (a-b) (max 0 (c-b)) = max 0 (c-b) := by
  rcases le_total a c with hac|hac
  · rw [max_eq_right (sub_nonneg.mpr hac),max_eq_right (sub_nonneg.mpr (h.trans hac)),
      min_eq_left (sub_le_sub hac le_rfl)]
    ring
  rw [max_eq_left (sub_nonpos.mpr hac),zero_add,
    min_eq_right (max_le (sub_nonneg.mpr h) (sub_le_sub hac le_rfl))]

theorem scan_identity (hn : threshold ≤ N) (hL : L ⊆ cutPrimes N) (S : Finset ℕ) :
    A101N11.scan N L S + benefit N L S = newScan N L S := by
  rw [A101N11.scan,benefit,← sum_add_distrib]
  exact sum_congr rfl fun r _ ↦ clip_eq (row_mono hn hL r)

theorem scan_le (hn : threshold ≤ N) (hL : L ⊆ cutPrimes N) (hS : S ⊆ small N) :
    newScan N L S ≤ Box100.price N + 3.5e-300 * H N := by
  have hsub : newScan N L S ≤ newScan N L (small N) :=
    sum_le_sum_of_subset_of_nonneg hS fun _ _ _ ↦ le_max_left _ _
  refine hsub.trans (le_trans ?_ (add_le_add le_rfl
    ((A101N11.errors hn).trans (A101N11.sharp_loss hn))))
  unfold Box100.price Variation100.positive newScan
  rw [← sum_add_distrib]
  refine sum_le_sum fun r _ ↦ max_le ?_ ?_
  · exact add_nonneg (le_max_left _ _) (sub_nonneg.mpr (A101N11.local_le r))
  refine le_trans ?_ (add_le_add (le_max_right _ _) le_rfl)
  rw [score]
  linarith only [row_cover hn hL r]

theorem clean_le (hn : threshold ≤ N) (hL : L ⊆ cutPrimes N) :
    ((clean N).card:ℝ) ≤ newBill N L (small N) := by
  rw [← A101N11.local_sum]
  exact sum_le_sum fun r _ ↦ row_cover hn hL r

open A101N11 (negative excess gain discount allAP)
open A100N10 (liftBox)

/-- Two ways to spend the savings. On the untruncated branches the
entire reduction is usable. On the clipped branch only benefit is used. -/
def improved (N : ℕ) (L : Finset ℕ) :=
  max (max (liftBox N) (negative N) + refund N L (small N))
    (excess N L + benefit N L (small N))

theorem dominates (hn : threshold ≤ N) (hL : L ⊆ cutPrimes N) :
    gain N L + benefit N L (small N) ≤ improved N L := by
  rw [gain,← max_assoc,max_add,improved]
  exact max_le_max (add_le_add le_rfl (benefit_bounds hn hL _).2) le_rfl

theorem direct (hn : threshold ≤ N) (he : Even N) (hL : L ⊆ cutPrimes N) :
    6.946456282888364453383836369567007018557 * H N + saved N + improved N L -
      bill N L (small N) < Box100.price N := by
  rw [sub_lt_iff_lt_add,improved,add_max,max_lt_iff]
  constructor
  · have hd := A101N11.errors hn
    rw [sum_sub_distrib,A101N11.debit_sum,A101N11.local_sum] at hd
    have h : credit N (small N) (tall N) + negative N ≤
        Box100.price N + newBill N L (small N) + 3.5e-300 * H N := by
      rw [A101N11.price_eq,score]
      linarith only [hd,clean_le hn hL,A101N11.sharp_loss hn]
    rw [refund,max_add,add_max,max_lt_iff]
    constructor
    · linarith only [A101N11.lift_bound hn he,clean_le hn hL]
    linarith only [h,A101N11.credit_floor hn he,P13.hpos (above hn)]
  linarith only [A101N11.credit_floor hn he,A101N11.scan_eq N L,
    scan_identity hn hL (small N),scan_le hn hL (Subset.refl (small N)),P13.hpos (above hn)]


/-- The true four-, five-, and six-prime charges are disjoint. -/
def band (N : ℕ) (S : Finset ℕ) (k : ℕ) :=
  (region S (tall N) N).filter fun x ↦ x ∈ clean N ∧ (rem N x).primeFactors.card = k

def units (N : ℕ) (S : Finset ℕ) : ℝ :=
  ((band N S 4).card:ℝ) / 2 + ((band N S 5).card:ℝ) + 3 * ((band N S 6).card:ℝ) / 2

theorem units_eq (hn : threshold ≤ N) (S : Finset ℕ) :
    units N S = ∑ x ∈ region S (tall N) N, returned N x := by
  unfold units band
  rw [← sum_boole,← sum_boole,← sum_boole,mul_sum,sum_div,sum_div,
    ← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun x _ ↦ ?_
  by_cases hx : x ∈ clean N
  · obtain ⟨hl,hu⟩ := mem_Icc.mp (ranks hn hx)
    simp only [hx,true_and,returned,ite_true,factor]
    generalize (rem N x).primeFactors.card = k at *
    interval_cases k <;> norm_num
  simp [returned,hx]

theorem units_le (hn : threshold ≤ N) (hL : L ⊆ cutPrimes N) (S : Finset ℕ) :
    units N S ≤ refund N L S :=
  (units_eq hn S).trans_le (refund_lower hn hL S)

/-- A row in which the old bill is already covered passes all these
savings through the positive part. -/
def funded (N : ℕ) (L S : Finset ℕ) :=
  S.filter fun r ↦ rowCost N L r ≤ credit N {r} (tall N)

theorem funded_le (hn : threshold ≤ N) (hL : L ⊆ cutPrimes N) (S : Finset ℕ) :
    units N (funded N L S) ≤ benefit N L S := by
  rw [units_eq hn,← Variation100.fibers]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (f:=fun r ↦ min (rowCost N L r - newRow N L r)
      (max 0 (credit N {r} (tall N) - newRow N L r)))
    (show funded N L S ⊆ S from filter_subset _ _) fun r _ _ ↦
      le_min (sub_nonneg.mpr (row_mono hn hL r)) (le_max_left _ _))
  refine sum_le_sum fun r hr ↦ ?_
  have h := le_sub_iff_add_le'.mpr (row_discount hn hL r)
  exact le_min h (h.trans ((sub_le_sub (mem_filter.mp hr).2 le_rfl).trans (le_max_right _ _)))

/-- Relative to R101 the gain can never decrease, even after clipping. -/
theorem improvement (hn : threshold ≤ N) (hL : L ⊆ cutPrimes N) :
    gain N L ≤ improved N L ∧
    gain N L + units N (funded N L (small N)) ≤ improved N L := by
  have h := dominates hn hL
  exact ⟨(le_add_of_nonneg_right (benefit_bounds hn hL _).1).trans h,
    (add_le_add le_rfl (funded_le hn hL _)).trans h⟩

theorem price_by_progressions (hn : threshold ≤ N) (he : Even N) (hL : L ⊆ cutPrimes N) :
    6.946456282888364453383836369567007018557 * H N + saved N + improved N L +
      discount N L (small N) - (∑ r ∈ small N, allAP N L r) < Box100.price N := by
  have h := direct hn he hL
  rw [A101N11.bill_eq] at h
  linarith only [h]

theorem effective_floor (hn : threshold ≤ N) (he : Even N) (hL : L ⊆ cutPrimes N) :
    6.946456282888364453383836369567007018557 * H N + saved N + gain N L +
      discount N L (small N) - (∑ r ∈ small N, allAP N L r) +
      units N (funded N L (small N)) < Box100.price N := by
  linarith only [price_by_progressions hn he hL,(improvement hn hL).2]

theorem forced (hn : threshold ≤ N) (he : Even N) (hL : L ⊆ cutPrimes N)
    (hf : (D b170 N : ℝ) ≤ 3439258/10^12 * H N) :
    6.946452843630364453383836369567007018556 * H N + saved N + improved N L +
        discount N L (small N) < ∑ r ∈ small N, allAP N L r := by
  have hd := Nat.cast_le (α:=ℝ) |>.mpr (Box100.box_le hn)
  linarith only [price_by_progressions hn he hL,hf,hd,(Box100.two_sided hn he).1,
    P13.hpos (above hn)]


#print axioms short_count
#print axioms rank_eq
#print axioms covered
#print axioms payment_identity
#print axioms row_cover
#print axioms row_discount
#print axioms project
#print axioms realized
#print axioms refund_lower
#print axioms scan_identity
#print axioms benefit_bounds
#print axioms scan_le
#print axioms units_le
#print axioms funded_le
#print axioms dominates
#print axioms improvement
#print axioms direct
#print axioms price_by_progressions
#print axioms effective_floor
#print axioms forced
end Article169.A102N11
