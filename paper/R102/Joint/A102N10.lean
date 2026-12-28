import A101N10
import A101N11
import A97N05

/-! Decompose the actual wide cost by least-factor progressions. On the
higher ranks retain all k units of logarithmic weight after switching. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 512
open scoped Classical
namespace Article169.A102N10
open Finset Real
open Square94 (rest part)
open A97N05 (total gap excess union345)
open A100N10 (clean)
open C86N05 (rem)
open Annulus94 (small tall)
open A90N09.Joint (cutPrimes)
open A88N05 (region)
variable {N k : ℕ} {L : Finset ℕ}

section Analytic
open Switch95 (rowset ready)
open A97N05 (billable volume)

/-- Apply the refined R101 mass cap before rounding the three distinct volumes. -/
theorem rank_bound (hn : threshold ≤ N) (he : Even N) (hk : 1 ≤ k)
    {v : ℝ} (hv : (∑ s ∈ rowset N k, 1/(s:ℝ)) ≤ v) :
    ((part N (k+1)).card:ℝ) + excess N k + gap N k ≤
      (A101N10.rate * (v*A97N05.factor) + 1/10^241) * H N := by
  have hl := A95N10.logpos hn
  have hb : billable N k ≤ v*A97N05.factor*((N:ℝ)/log N) := by
    have h := sum_le_sum (s:=rowset N k) fun _ hs ↦ (Transfer95.row hn (ready hn hk) hs).2.2
    rw [← mul_sum] at h
    refine h.trans ((mul_le_mul_of_nonneg_left hv (by positivity)).trans_eq ?_)
    unfold A97N05.factor
    ring
  have hv0 : 0 ≤ v := le_trans (sum_nonneg fun _ _ ↦ by positivity) hv
  have hc : B95N20.rate N * billable N k ≤ A101N10.rate * (v*A97N05.factor) * H N :=
    (mul_le_mul_of_nonneg_left hb (B95N20.rate_nn hn he)).trans
      (A101N10.scale_upper hn he (by unfold A97N05.factor; positivity) le_rfl)
  linarith only [hc,A97N05.marked_le hn hk,A97N05.weighted hn he hk]

def a : ℝ := 5.469455512045672216471619377130963913905594
def b : ℝ := 0.598110236965909933712230849885836404376345
def c : ℝ := 0.006995821996689032462605143084667561380706

theorem three (hn : threshold ≤ N) (he : Even N) :
    ((part N 3).card:ℝ) + excess N 2 + gap N 2 < a * H N := by
  have hv : (∑ s ∈ rowset N 2, 1/(s:ℝ)) ≤ volume := by
    simp only [one_div]
    exact le_trans (sum_le_sum_of_subset_of_nonneg (Cases95.sub hn)
      fun _ _ _ ↦ by positivity) (A97N05.reciprocal hn)
  refine (rank_bound hn he (by decide : 1 ≤ 2) hv).trans_lt
    (mul_lt_mul_of_pos_right ?_ (P13.hpos (above hn)))
  norm_num [a,A101N10.rate,volume,A97N05.factor]

theorem four (hn : threshold ≤ N) (he : Even N) :
    ((part N 4).card:ℝ) + excess N 3 + gap N 3 < b * H N := by
  refine (rank_bound hn he (by decide : 1 ≤ 3) (A96N05.rows_three hn)).trans_lt
    (mul_lt_mul_of_pos_right ?_ (P13.hpos (above hn)))
  norm_num [b,A101N10.rate,A97N05.factor]

theorem five (hn : threshold ≤ N) (he : Even N) :
    ((part N 5).card:ℝ) + excess N 4 + gap N 4 < c * H N := by
  refine (rank_bound hn he (by decide : 1 ≤ 4) (A96N05.rows hn)).trans_lt
    (mul_lt_mul_of_pos_right ?_ (P13.hpos (above hn)))
  norm_num [c,A101N10.rate,A97N05.factor]

def tail45 (N : ℕ) := part N 4 ∪ part N 5
def gaps (N : ℕ) := gap N 2 + gap N 3 + gap N 4

theorem gaps_nn (hn : threshold ≤ N) : 0 ≤ gaps N :=
  add_nonneg (add_nonneg (A97N05.gap_nn hn (by decide)) (A97N05.gap_nn hn (by decide)))
    (A97N05.gap_nn hn (by decide))

/-- The last two layers get separate cross terms in the quadratic estimate. -/
theorem weights (N : ℕ) :
    excess N 2 + excess N 3 + excess N 4 =
      B95N20.excess N (union345 N) + B95N20.excess N (tail45 N)/2 +
      B95N20.excess N (part N 5)/2 := by
  rw [(A97N05.split345 N).2]
  unfold tail45 excess B95N20.excess
  rw [sum_union (A97N05.apart N (by decide : 4 ≠ 5))]
  simp only [← mul_sum,Nat.cast_ofNat]
  ring

theorem tangent (hn : threshold ≤ N) {T : Finset ℕ} (ht : T ⊆ rest N)
    {v w : ℝ} (hv : 0 ≤ v) (hw : total N - w * H N ≤ (T.card:ℝ)) :
    2 * v * H N * (total N - w * H N) - (v + 1/10^150)^2 * (H N)^2 ≤
      1.252762 * (N:ℝ) * B95N20.excess N T := by
  have hp := P13.hpos (above hn)
  have hs := sq_nonneg ((T.card:ℝ) - (v + 1/10^150) * H N)
  linarith only [A97N05.quadratic hn ht,hs,Nat.cast_nonneg (α:=ℝ) T.card,
    mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ 2*v*H N)]

theorem early (hn : threshold ≤ N) (he : Even N) :
    ((part N 3).card:ℝ) < a * H N ∧ ((part N 4).card:ℝ) < b * H N := by
  constructor
  · linarith only [three hn he,A97N05.excess_nn hn 2,A97N05.gap_nn hn (by decide : 1 ≤ 2)]
  linarith only [four hn he,A97N05.excess_nn hn 3,A97N05.gap_nn hn (by decide : 1 ≤ 3)]

def curvature (N : ℕ) : ℝ :=
  (37.08339942202980448488252297346593992497008 * (H N)^2 +
    1.252762 * (N:ℝ) * gaps N) /
    (1.252762 * (N:ℝ) + 12.761225022975830363930351876258107286463047 * H N)

theorem curvature_pos (hn : threshold ≤ N) : 0 < curvature N := by
  have hp := P13.hpos (above hn)
  have hg := gaps_nn hn
  unfold curvature
  positivity

theorem joint (hn : threshold ≤ N) (he : Even N) :
    total N + curvature N < 6.074561571008271182646455370101467879662645 * H N := by
  have hp := P13.hpos (above hn)
  have hN := Nat.cast_pos (α:=ℝ) |>.mpr (Nat.zero_lt_of_lt (above hn))
  have h0 : total N + B95N20.excess N (union345 N) +
      B95N20.excess N (tail45 N)/2 + B95N20.excess N (part N 5)/2 +
      gaps N < (a+b+c) * H N := by
    unfold total gaps
    linarith only [three hn he,four hn he,five hn he,weights N]
  have ht := mul_lt_mul_of_pos_left h0 (by positivity : 0 < 1.252762 * (N:ℝ))
  obtain ⟨h3,h4⟩ := early hn he
  have h₁ := tangent (T:=union345 N) (w:=0) (v:=a+b+c) hn
    (union_subset (union_subset (filter_subset _ _) (filter_subset _ _)) (filter_subset _ _))
    (by norm_num [a,b,c]) (by rw [(A97N05.split345 N).1,zero_mul,sub_zero])
  have h₂ := tangent (T:=tail45 N) (w:=a) (v:=b+c) hn
    (union_subset (filter_subset _ _) (filter_subset _ _)) (by norm_num [b,c]) (by
      rw [tail45,card_union_of_disjoint (A97N05.apart N (by decide : 4 ≠ 5)),Nat.cast_add,total]
      linarith only [h3])
  have h₃ := tangent (T:=part N 5) (w:=a+b) (v:=c) hn (filter_subset _ _)
    (by norm_num [c]) (by unfold total; linarith only [h3,h4])
  rw [curvature,← lt_sub_iff_add_lt',div_lt_iff₀ (by positivity)]
  unfold a b c at ht h₁ h₂ h₃
  linarith only [ht,h₁,h₂,h₃,sq_nonneg (H N)]

theorem high (hn : threshold ≤ N) (he : Even N) :
    ((rest N).card:ℝ) - (part N 2).card + curvature N <
      6.074561571008271182646455370101467879662646 * H N := by
  have h := joint hn he
  unfold total at h
  linarith only [h,Pair95.split hn,High95.six hn he,P13.hpos (above hn)]

#print axioms rank_bound
#print axioms weights
#print axioms joint
#print axioms high
end Analytic

section Progressions
open A101N11 (divisors pass term cost rowCost bill allAP countAP progression
  localClean indicator)
variable {m p r : ℕ} {x : ℕ × ℕ}

/-- Hit data only: these tests use neither membership in clean nor
primality of the remainder. L may be a proper subset of the sieve. -/
def candidates (N : ℕ) (L : Finset ℕ) (m : ℕ) :=
  (divisors N).filter fun p ↦ pass L p m

def charge (N : ℕ) (L : Finset ℕ) (u : Bool) (m : ℕ) :=
  ∑ p ∈ divisors N, term L u p m

def covered (N : ℕ) (L : Finset ℕ) (m : ℕ) : Prop :=
  1 ≤ charge N L false m ∧ 1 ≤ charge N L true m

def first (N : ℕ) (L : Finset ℕ) (p m : ℕ) : Prop :=
  covered N L m ∧ ∀ q ∈ candidates N L m, p ≤ q

theorem covers (hn : threshold ≤ N) (hL : L ⊆ cutPrimes N) (hx : x ∈ clean N) :
    covered N L (rem N x) :=
  ⟨A101N11.paid hn hL hx false,A101N11.paid hn hL hx true⟩

theorem first_min (hn : threshold ≤ N) (hL : L ⊆ cutPrimes N) (hx : x ∈ clean N) :
    (rem N x).minFac ∈ candidates N L (rem N x) ∧
      first N L (rem N x).minFac (rem N x) := by
  obtain ⟨hw,hf⟩ := mem_filter.mp (mem_filter.mp hx).1
  obtain ⟨hm,hc,_⟩ := (mem_filter.mp hw).2
  refine ⟨mem_filter.mpr (A101N11.place hn hL hx (Nat.minFac_prime hm.ne')
    (Nat.minFac_dvd _) (A101N11.two_primes hm hc hf).1),covers hn hL hx,?_⟩
  intro q hq
  obtain ⟨hd,hp⟩ := mem_filter.mp hq
  exact Nat.minFac_le_of_dvd (mem_filter.mp hd).2.1.two_le hp.1

theorem has_candidate (h : covered N L m) : (candidates N L m).Nonempty := by
  by_contra hn
  have hz : charge N L false m = 0 := by
    refine sum_eq_zero fun p hp ↦ ?_
    exact ite_eq_right fun hx ↦ hn ⟨p,mem_filter.mpr ⟨hp,hx⟩⟩
  linarith only [hz,h.1]

def selected (N : ℕ) (L : Finset ℕ) (r : ℕ) :=
  countAP N L r (first N L)

def rejected (N : ℕ) (L : Finset ℕ) (r : ℕ) :=
  countAP N L r fun p m ↦ ¬first N L p m

theorem all_split (N : ℕ) (L : Finset ℕ) (r : ℕ) :
    selected N L r + rejected N L r = allAP N L r := by
  unfold selected rejected allAP countAP
  rw [← sum_add_distrib]
  refine sum_congr rfl fun p _ ↦ ?_
  rw [← Nat.cast_add,card_filter_add_card_filter_not]
  simp

theorem regroup (N : ℕ) (L : Finset ℕ) (r : ℕ) (f : ℕ → ℕ → Prop) :
    countAP N L r f = ∑ x ∈ region {r} (tall N) N,
      ∑ p ∈ candidates N L (rem N x), if f p (rem N x) then (1:ℝ) else 0 := by
  unfold countAP candidates
  simp only [← sum_boole,sum_filter]
  rw [sum_comm (s:=region {r} (tall N) N)]
  refine sum_congr rfl fun p _ ↦ ?_
  rw [progression,sum_filter,region,sum_filter,sum_product,sum_singleton]
  refine sum_congr rfl fun q _ ↦ ?_
  by_cases hr : r*q ≤ N <;> by_cases hd : pass L p (N-r*q) <;>
    by_cases hf : f p (N-r*q) <;> simp [hr,hd,hf,rem]

def unit (N : ℕ) (L : Finset ℕ) (m : ℕ) : ℝ := if covered N L m then 1 else 0

theorem unique (N : ℕ) (L : Finset ℕ) (m : ℕ) :
    (∑ p ∈ candidates N L m, if first N L p m then (1:ℝ) else 0) = unit N L m := by
  unfold unit
  by_cases h : covered N L m
  · let C := candidates N L m
    have hc := has_candidate h
    let d := C.min' hc
    have hd : d ∈ candidates N L m := min'_mem _ _
    have hl : ∀ p ∈ candidates N L m, d ≤ p := fun p hp ↦ min'_le _ p hp
    rw [ite_eq_left h,sum_eq_single_of_mem d hd,ite_eq_left (show first N L d m from ⟨h,hl⟩)]
    intro p hp hne
    exact ite_eq_right fun hf ↦ hne (le_antisymm (hf.2 d hd) (hl p hp))
  rw [ite_eq_right h]
  exact sum_eq_zero fun _ _ ↦ ite_eq_right fun hf ↦ h hf.1

theorem selected_eq (N : ℕ) (L : Finset ℕ) (r : ℕ) :
    selected N L r = ∑ x ∈ region {r} (tall N) N, unit N L (rem N x) := by
  rw [selected,regroup]
  exact sum_congr rfl fun _ _ ↦ unique _ _ _

theorem local_bound (hn : threshold ≤ N) (hL : L ⊆ cutPrimes N) (r : ℕ) :
    localClean N r ≤ selected N L r := by
  rw [localClean,selected_eq]
  refine sum_le_sum fun x _ ↦ ?_
  by_cases hx : x ∈ clean N
  · rw [indicator,ite_eq_left hx,unit,ite_eq_left (covers hn hL hx)]
  rw [indicator,ite_eq_right hx,unit]
  split <;> norm_num

/-- Positive overpayment after allowing a different tariff at each site. -/
def duplicate (N : ℕ) (L : Finset ℕ) (m : ℕ) :=
  max 0 (min (charge N L false m) (charge N L true m) - 1)

def duplicates (N : ℕ) (L : Finset ℕ) (r : ℕ) :=
  ∑ x ∈ region {r} (tall N) N, duplicate N L (rem N x)

theorem duplicate_nn (N : ℕ) (L : Finset ℕ) (r : ℕ) : 0 ≤ duplicates N L r :=
  sum_nonneg fun _ _ ↦ le_max_left _ _

theorem dominates (N : ℕ) (L : Finset ℕ) (r : ℕ) :
    selected N L r + duplicates N L r ≤ rowCost N L r := by
  have h (u : Bool) : selected N L r + duplicates N L r ≤ cost N L u r := by
    rw [selected_eq,duplicates,← sum_add_distrib,cost,sum_comm (s:=divisors N)]
    refine sum_le_sum fun x _ ↦ ?_
    let m := rem N x
    have hl : min (charge N L false m) (charge N L true m) ≤ charge N L u m := by
      cases u
      · exact min_le_left _ _
      exact min_le_right _ _
    have hn : 0 ≤ charge N L u m := sum_nonneg fun _ _ ↦ A101N11.term_nn _ _ _ _
    change unit N L m + duplicate N L m ≤ charge N L u m
    rw [unit,duplicate,add_max,max_le_iff]
    split
    · rename_i hc
      have hf := le_min hc.1 hc.2
      constructor <;> linarith only [hf,hl]
    constructor <;> linarith only [hn,hl]
  exact le_min (h false) (h true)

def refund (N : ℕ) (L S : Finset ℕ) := ∑ r ∈ S, rejected N L r
def invoice (N : ℕ) (L S : Finset ℕ) := ∑ r ∈ S, selected N L r

theorem refund_eq (N : ℕ) (L S : Finset ℕ) :
    invoice N L S + refund N L S = ∑ r ∈ S, allAP N L r := by
  rw [invoice,refund,← sum_add_distrib]
  exact sum_congr rfl fun _ _ ↦ all_split _ _ _

theorem refund_lower (N : ℕ) (L S : Finset ℕ) :
    A101N11.discount N L S + (∑ r ∈ S, duplicates N L r) ≤ refund N L S := by
  have h := sum_le_sum (s:=S) fun r _ ↦ dominates N L r
  rw [sum_add_distrib,← bill,A101N11.bill_eq,← invoice] at h
  linarith only [h,refund_eq N L S]

theorem clean_le (hn : threshold ≤ N) (hL : L ⊆ cutPrimes N) :
    ((clean N).card:ℝ) ≤ invoice N L (small N) := by
  rw [← A101N11.local_sum]
  exact sum_le_sum fun r _ ↦ local_bound hn hL r

#print axioms first_min
#print axioms refund_lower
#print axioms clean_le
end Progressions

section RankProgressions
open A101N11 (countAP)
open Extent94 (box)
variable {m p : ℕ} {x : ℕ × ℕ}

/-- Classification uses the cofactor in a progression. -/
def rankAP (N : ℕ) (L : Finset ℕ) (k : ℕ) :=
  ∑ r ∈ small N, countAP N L r fun p m ↦
    first N L p m ∧ (m/p).primeFactorsList.length + 1 = k

def packets (N : ℕ) (L : Finset ℕ) := (box N).filter fun x ↦ covered N L (rem N x)
def groupByRank (N : ℕ) (F : Finset (ℕ × ℕ)) (k : ℕ) :=
  F.filter fun x ↦ (rem N x).primeFactorsList.length = k

theorem rank_eq (hp : p ∈ candidates N L m) :
    (m/p).primeFactorsList.length + 1 = m.primeFactorsList.length := by
  obtain ⟨hd,hp⟩ := mem_filter.mp hp
  have hpr := (mem_filter.mp hd).2.1
  have hmul := Nat.mul_div_cancel' hp.1
  have hq : m/p ≠ 0 := by
    intro he
    rw [he,mul_zero] at hmul
    exact (Nat.ne_of_gt ((Nat.zero_le _).trans_lt hp.2.1)) hmul.symm
  have h := (Nat.perm_primeFactorsList_mul hpr.ne_zero hq).length_eq
  rw [hmul,Nat.primeFactorsList_prime hpr,List.length_append,List.length_singleton] at h
  omega

theorem regroup_rank (N : ℕ) (L : Finset ℕ) (k m : ℕ) :
    (∑ p ∈ candidates N L m,
      if first N L p m ∧ (m/p).primeFactorsList.length + 1 = k then (1:ℝ) else 0) =
      if covered N L m ∧ m.primeFactorsList.length = k then (1:ℝ) else 0 := by
  by_cases h : m.primeFactorsList.length = k
  · simp only [and_iff_left h]
    refine Eq.trans ?_ (unique N L m)
    exact sum_congr rfl fun p hp ↦ by simp only [rank_eq hp,and_iff_left h]
  rw [ite_eq_right (fun he ↦ h he.2)]
  refine sum_eq_zero fun p hp ↦ ?_
  exact ite_eq_right fun he ↦ h ((rank_eq hp).symm.trans he.2)

theorem rankAP_eq (N : ℕ) (L : Finset ℕ) (k : ℕ) :
    rankAP N L k = ((groupByRank N (packets N L) k).card:ℝ) := by
  unfold rankAP
  simp only [regroup]
  rw [Variation100.fibers,groupByRank,packets,filter_filter,← sum_boole]
  refine sum_congr rfl fun x _ ↦ ?_
  have e := regroup_rank N L k (rem N x)
  refine Eq.trans ?_ (e.trans ?_)
  · refine sum_congr rfl fun p _ ↦ ?_
    split_ifs <;> rfl
  split_ifs <;> rfl

theorem invoice_eq (N : ℕ) (L : Finset ℕ) :
    invoice N L (small N) = ((packets N L).card:ℝ) := by
  unfold invoice
  simp only [selected_eq,unit]
  rw [Variation100.fibers,sum_boole]
  rfl

theorem rank_total (N : ℕ) (L : Finset ℕ) :
    (∑ k ∈ Icc 2 6, rankAP N L k) ≤ invoice N L (small N) := by
  simp only [rankAP_eq,invoice_eq,groupByRank,← sum_boole]
  rw [sum_comm]
  have h : ((packets N L).card:ℝ) = ∑ _x ∈ packets N L, (1:ℝ) := by simp
  rw [h]
  refine sum_le_sum fun x _ ↦ ?_
  rw [sum_ite_eq]
  split <;> norm_num

def slice (N k : ℕ) := groupByRank N (clean N) k

theorem clean_box (N : ℕ) : clean N ⊆ box N :=
  (filter_subset _ _).trans ((A95N19.keptWide_sub N).trans (filter_subset _ _))

theorem slice_le (hn : threshold ≤ N) (hL : L ⊆ cutPrimes N) (k : ℕ) :
    ((slice N k).card:ℝ) ≤ rankAP N L k := by
  rw [rankAP_eq,Nat.cast_le]
  refine card_le_card (filter_subset_filter _ ?_)
  exact fun x hx ↦ mem_filter.mpr ⟨clean_box N hx,covers hn hL hx⟩

theorem slice_part (hn : threshold ≤ N) (k : ℕ) :
    ((slice N k).card:ℝ) ≤ (part N k).card := by
  rw [Nat.cast_le]
  refine card_le_card_of_injOn (rem N) ?_
    ((Composite94.residue_injective hn).mono ((filter_subset _ _).trans (clean_box N)))
  intro x hx
  obtain ⟨hc,hk⟩ := mem_filter.mp hx
  refine mem_filter.mpr ⟨?_,hk⟩
  rw [A95N19.exact_cover hn]
  exact mem_union_left _ (mem_image_of_mem _ (mem_filter.mp hc).1)

theorem slices (hn : threshold ≤ N) :
    ((clean N).card:ℝ) = ∑ k ∈ Icc 2 6, ((slice N k).card:ℝ) := by
  have h : Set.MapsTo (fun x ↦ (rem N x).primeFactorsList.length)
      (↑(clean N) : Set (ℕ × ℕ)) ↑(Icc (2:ℕ) 6) :=
    fun _ hx ↦ (Composite94.factors hn
      (mem_union_left _ (A95N19.keptWide_sub N (mem_filter.mp hx).1))).2
  rw [card_eq_sum_card_fiberwise h,Nat.cast_sum]
  rfl

/-- Extra charge from the independent switched estimate. No AP term
of a higher rank can consume the unused allowance of another rank. -/
def cap (N : ℕ) (k : ℕ) : ℝ :=
  if k = 3 then a * H N - gap N 2 else
  if k = 4 then b * H N - gap N 3 else
  if k = 5 then c * H N - gap N 4 else 1e-96 * H N

theorem cap_bound (hn : threshold ≤ N) (he : Even N) {k : ℕ} (hk : k ∈ Icc 3 6) :
    ((part N k).card:ℝ) < cap N k := by
  obtain ⟨h1,h2⟩ := mem_Icc.mp hk
  interval_cases k
  · simp only [cap,ite_true]
    linarith only [three hn he,A97N05.excess_nn hn 2]
  · norm_num [cap]
    linarith only [four hn he,A97N05.excess_nn hn 3]
  · norm_num [cap]
    linarith only [five hn he,A97N05.excess_nn hn 4]
  norm_num [cap]
  linarith only [High95.six hn he,P13.hpos (above hn)]

def surplus (N : ℕ) (L : Finset ℕ) :=
  ∑ k ∈ Icc 3 6, max 0 (rankAP N L k - cap N k)

def ceiling (N : ℕ) :=
  6.074561571008271182646455370101467879662646 * H N - curvature N

def cutback (N : ℕ) (L : Finset ℕ) :=
  max (surplus N L) (invoice N L (small N) - rankAP N L 2 - ceiling N)

theorem cutback_nn (N : ℕ) (L : Finset ℕ) : 0 ≤ cutback N L :=
  (show 0 ≤ surplus N L from sum_nonneg fun _ _ ↦ le_max_left _ _).trans (le_max_left _ _)

theorem clean_rank_bound (hn : threshold ≤ N) (he : Even N) (hL : L ⊆ cutPrimes N) :
    ((clean N).card:ℝ) + cutback N L ≤ invoice N L (small N) := by
  rw [cutback,add_max,max_le_iff,slices hn,
    show Icc (2:ℕ) 6 = insert 2 (Icc 3 6) by decide,sum_insert (by decide)]
  have h₂ := slice_le hn hL 2
  constructor
  · refine le_trans ?_ (rank_total N L)
    rw [show Icc (2:ℕ) 6 = insert 2 (Icc 3 6) by decide,sum_insert (by decide),
      add_assoc,surplus,← sum_add_distrib]
    refine add_le_add h₂ (sum_le_sum fun k hk ↦ ?_)
    rw [add_max,max_le_iff,add_zero]
    exact ⟨slice_le hn hL k,by linarith only [slice_part hn k,cap_bound hn he hk]⟩
  have h := sum_le_sum (s:=Icc 3 6) fun k _ ↦ slice_part hn k
  have hh := high hn he
  rw [Square94.pieces hn,show Icc (2:ℕ) 6 = insert 2 (Icc 3 6) by decide,
    sum_insert (by decide)] at hh
  unfold ceiling
  linarith only [h₂,h,hh]

#print axioms rankAP_eq
#print axioms rank_total
#print axioms clean_rank_bound
end RankProgressions

section Joint
open A95N19 (keptShell keptWide)
open A94N19 (tight)
open Joint100 (costs refunds)
open A101N11 (allAP)

/-- The two orientations on the shell are merged before sorting the
remainders by rank. Keep the exact cost of the removed orientations. -/
def side (N : ℕ) := (keptShell N).image (rem N)
def sideRank (N k : ℕ) := ((side N).filter fun m ↦ m.primeFactorsList.length = k).card
def sideLoss (N : ℕ) := (((tight N).card:ℝ) - (keptShell N).card)/2

theorem side_sum (hn : threshold ≤ N) :
    ((tight N).card:ℝ)/2 = (∑ k ∈ Icc 2 6, (sideRank N k:ℝ)) + sideLoss N := by
  have h : Set.MapsTo (fun m : ℕ ↦ m.primeFactorsList.length)
      (↑(side N) : Set ℕ) ↑(Icc (2:ℕ) 6) := by
    intro m hm
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hm
    exact (Composite94.factors hn (mem_union_right _ (A95N19.keptShell_sub N hx))).2
  have e : ((side N).card:ℝ) = ∑ k ∈ Icc 2 6, (sideRank N k:ℝ) := by
    rw [card_eq_sum_card_fiberwise h,Nat.cast_sum]
    rfl
  have h₂ := congrArg (Nat.cast (R:=ℝ)) (A95N19.orientations N)
  push_cast at h₂
  rw [← e,side,sideLoss]
  linarith only [h₂]

theorem side_small (hn : threshold ≤ N) : sideLoss N ≤ 3.5e-300 * H N := by
  have hc := congrArg (Nat.cast (R:=ℝ)) (A95N19.count_eq hn)
  push_cast at hc
  have hl := A101N11.sharp_loss hn
  unfold A101N11.loss at hl
  unfold sideLoss
  linarith only [hc,A95N19.bill_eq hn,hl,P13.hpos (above hn),
    Nat.cast_le (α:=ℝ) |>.mpr (card_le_card (A95N19.keptWide_sub N))]

theorem slice_joint (hn : threshold ≤ N) (k : ℕ) :
    ((slice N k).card:ℝ) + (sideRank N k:ℝ) ≤ (part N k).card := by
  let W := (slice N k).image (rem N)
  let B := (side N).filter fun m ↦ m.primeFactorsList.length = k
  have hw : slice N k ⊆ keptWide N := (filter_subset _ _).trans (filter_subset _ _)
  have hw' : W ⊆ (keptWide N).image (rem N) := Finset.image_mono (f:=rem N) hw
  have ht : B ⊆ (keptShell N).image (rem N) := filter_subset _ _
  have ha : W ⊆ (Distinct94.W N).image (rem N) := hw'.trans
    (Finset.image_mono (f:=rem N) ((A95N19.keptWide_sub N).trans subset_union_left))
  have hb : B ⊆ (Distinct94.T N).image (rem N) := ht.trans
    (Finset.image_mono (f:=rem N) ((A95N19.keptShell_sub N).trans subset_union_left))
  have hd := Disjoint.mono ha hb (Distinct94.separate hn)
  have hsub : W ∪ B ⊆ part N k := by
    intro m hm
    refine mem_filter.mpr ⟨?_,?_⟩
    · rw [A95N19.exact_cover hn]
      exact union_subset_union hw' ht hm
    rcases mem_union.mp hm with h|h
    · obtain ⟨x,hx,rfl⟩ := mem_image.mp h
      exact (mem_filter.mp hx).2
    exact (mem_filter.mp h).2
  have h := card_le_card hsub
  rw [card_union_of_disjoint hd] at h
  have hi := (Composite94.residue_injective hn).mono
    (show slice N k ⊆ Extent94.box N from (filter_subset _ _).trans (clean_box N))
  unfold W at h
  rw [card_image_of_injOn hi] at h
  rw [← Nat.cast_add,Nat.cast_le]
  exact h

def mixed (N : ℕ) (L : Finset ℕ) (k : ℕ) := rankAP N L k + (sideRank N k:ℝ)

def adjusted (N : ℕ) (L : Finset ℕ) :=
  ∑ k ∈ Icc 3 6, max 0 (mixed N L k - cap N k)

def reduction (N : ℕ) (L : Finset ℕ) :=
  max (adjusted N L)
    (invoice N L (small N) + ((tight N).card:ℝ)/2 - sideLoss N - mixed N L 2 - ceiling N)

theorem reduction_ge (hn : threshold ≤ N) (L : Finset ℕ) :
    cutback N L ≤ reduction N L := by
  refine max_le_max (sum_le_sum fun k _ ↦ max_le_max le_rfl
    (sub_le_sub (le_add_of_nonneg_right (Nat.cast_nonneg (α:=ℝ) (sideRank N k))) le_rfl)) ?_
  have h := single_le_sum (f:=fun k ↦ (sideRank N k:ℝ))
    (fun k _ ↦ Nat.cast_nonneg _) (by decide : 2 ∈ Icc (2:ℕ) 6)
  unfold mixed
  linarith only [h,side_sum hn]

theorem joint_sum (hn : threshold ≤ N) :
    costs N = (∑ k ∈ Icc 2 6, (((slice N k).card:ℝ) + sideRank N k)) + sideLoss N := by
  rw [costs,slices hn,side_sum hn,sum_add_distrib,add_assoc]

theorem projected (hn : threshold ≤ N) (he : Even N) (hL : L ⊆ cutPrimes N) :
    costs N + adjusted N L ≤ invoice N L (small N) + ((tight N).card:ℝ)/2 := by
  have h : (∑ k ∈ Icc 2 6, mixed N L k) + sideLoss N ≤
      invoice N L (small N) + ((tight N).card:ℝ)/2 := by
    unfold mixed
    rw [sum_add_distrib,add_assoc,← side_sum hn]
    exact add_le_add (rank_total N L) le_rfl
  refine le_trans ?_ h
  rw [joint_sum hn,show Icc (2:ℕ) 6 = insert 2 (Icc 3 6) by decide,
    sum_insert (by decide),sum_insert (by decide),add_right_comm _ (sideLoss N),
    add_assoc _ _ (adjusted N L),adjusted,← sum_add_distrib]
  refine add_le_add (add_le_add (add_le_add (slice_le hn hL 2) le_rfl) ?_) le_rfl
  refine sum_le_sum fun k hk ↦ ?_
  rw [add_max,max_le_iff,add_zero]
  exact ⟨add_le_add (slice_le hn hL k) le_rfl,by
    linarith only [slice_joint hn k,cap_bound hn he hk]⟩

theorem pair_bound (hn : threshold ≤ N) (he : Even N) (hL : L ⊆ cutPrimes N) :
    costs N < mixed N L 2 + ceiling N + sideLoss N := by
  have h := sum_le_sum (s:=Icc 3 6) fun k _ ↦ slice_joint hn k
  have hh := high hn he
  rw [Square94.pieces hn,show Icc (2:ℕ) 6 = insert 2 (Icc 3 6) by decide,
    sum_insert (by decide)] at hh
  rw [joint_sum hn,show Icc (2:ℕ) 6 = insert 2 (Icc 3 6) by decide,sum_insert (by decide)]
  unfold ceiling mixed
  linarith only [slice_le hn hL 2,h,hh]

theorem combined (hn : threshold ≤ N) (he : Even N) (hL : L ⊆ cutPrimes N) :
    costs N + refund N L (small N) + reduction N L ≤
      (∑ r ∈ small N, allAP N L r) + ((tight N).card:ℝ)/2 := by
  rw [reduction,add_max,max_le_iff]
  constructor
  · linarith only [projected hn he hL,refund_eq N L (small N)]
  linarith only [pair_bound hn he hL,refund_eq N L (small N)]

theorem pair_forced (hn : threshold ≤ N) (he : Even N) (hL : L ⊆ cutPrimes N)
    (h : (D b170 N:ℝ) ≤ 3439258/10^12 * H N) :
    0.872212102526370887342018218611297837532353 * H N +
      refunds N + curvature N < rankAP N L 2 + (sideRank N 2:ℝ) := by
  have hh := pair_bound hn he hL
  unfold mixed ceiling at hh
  linarith only [hh,Joint100.cost_bound hn he,h,side_small hn,P13.hpos (above hn)]

#print axioms slice_joint
#print axioms reduction_ge
#print axioms combined
#print axioms pair_bound
#print axioms pair_forced
end Joint

/-- The gain beyond the old rowwise maximum discount retains both
duplicate AP charges and the independent rank restrictions. -/
def extra (N : ℕ) (L : Finset ℕ) :=
  (∑ r ∈ small N, duplicates N L r) + reduction N L

theorem extra_nn (hn : threshold ≤ N) (L : Finset ℕ) : 0 ≤ extra N L :=
  add_nonneg (sum_nonneg fun _ _ ↦ duplicate_nn _ _ _)
    ((cutback_nn N L).trans (reduction_ge hn L))

theorem clean_discount (hn : threshold ≤ N) (he : Even N) (hL : L ⊆ cutPrimes N) :
    ((clean N).card:ℝ) + A101N11.discount N L (small N) + extra N L ≤
      ∑ r ∈ small N, A101N11.allAP N L r := by
  have h := combined hn he hL
  unfold Joint100.costs at h
  unfold extra
  linarith only [h,refund_lower N L (small N)]

theorem upper (hn : threshold ≤ N) (he : Even N) (hL : L ⊆ cutPrimes N) (j : ℕ) :
    Joint100.costs N ≤ min
      (10.022080890786895915866793008653806861775 * H N - A101N10.saving N j)
      (A101N11.bill N L (small N) - extra N L + ((A94N19.tight N).card:ℝ)/2) := by
  refine le_min (le_sub_iff_add_le.mpr (A101N10.upper hn he j).le) ?_
  rw [A101N11.bill_eq,Joint100.costs]
  linarith only [clean_discount hn he hL]

#print axioms extra_nn
#print axioms clean_discount
#print axioms upper

end Article169.A102N10
