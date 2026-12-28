import A101N14
import Rank101

/-! Direct signed fees for the ordinary pair rows and the exceptional
switch. All counts use the original multiset of low labels. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
open scoped Classical
namespace Article169.A102N14
open Finset Real Tables Sift
open BQ16 (countAt cross diag)
open Book52 (obs)
open A101N03 (debit)
open Anchor57 (start)
open private Article169.Next75A17.base Article169.Next75A17.base_id from Next75A17
variable {N p i j : ℕ} {r : Row}

theorem observation (N : ℕ) (r : Row) :
    obs N r = ∑ p ∈ V20.survivors N, weight N r p := by
  rw [obs,row_pool,V20.survivors,sum_filter]
  exact sum_congr rfl fun _ _ => rfl

theorem count_marks (hp : p ∈ V20.survivors N) (hi : i < 16) :
    countAt N p i = (marks N (N-p)).count i := by
  rw [countAt,BN01.band_card hp hi,V20.low]
  exact List.count_filter (by simpa using hi)

def moment (N i j : ℕ) := if i = j then diag N i else cross N i j

theorem exact_pair (N : ℕ) (hr : r ∈ rows) (hk : r.key = [i,j])
    (hij : i ≤ j) (hj : j < 16) : obs N r = moment N i j := by
  rw [observation,moment]
  split
  · next he =>
      subst j
      refine sum_congr rfl fun p hp => ?_
      rw [weight,J02a.incidence_diag_of_mem _ i hj r hr hk,count_marks hp hj,
        Int.cast_natCast]
  · next h =>
      refine sum_congr rfl fun p hp => ?_
      rw [weight,J01a.incidence_pair (marks N (N-p)) (List.pairwise_insertionSort _ _)
        (lt_of_le_of_ne hij h) hj r hk,J02a.pair_sign r hr (by rw [hk]; rfl),
        one_mul,Int.cast_mul,Int.cast_natCast,Int.cast_natCast,
        count_marks hp (hij.trans_lt hj),count_marks hp hj]

theorem pair_le_row (N : ℕ) (hr : r ∈ rows) (h : r.key.length = 2) :
    obs N r ≤ rowSum N r := by
  rw [obs,row_pool,rowSum]
  refine sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun p _ _ => ?_
  have hk : r.key ≠ [2001] := fun he => by rw [he] at h; contradiction
  simp only [Tables.term,incidence,J02a.pair_sign r hr h,beq_iff_eq,hk,ite_false,one_mul,
    Int.cast_natCast]
  split <;> positivity

theorem base_lower (hn : threshold ≤ N) (he : Even N) :
    H N < Article169.Next75A17.base N := by
  have hb := A93N16.base_two hn he
  unfold BE11.base at hb
  have ha := A94N09.scale_ge hn
  unfold A94N09.scale at ha
  linarith only [Article169.Next75A17.base_id N,hb,ha,P13.hpos (above hn)]

theorem zero_pairs (hn : threshold ≤ N) (he : Even N) :
    0.21307890782119 * H N < diag N 0 := by
  have hd := (A93N09.sandwich hn he).1
  unfold A93N09.excess A93N09.benchmark at hd
  have hb := A93N16.base_two hn he
  unfold BE11.base at hb
  have h := A97N09.positive_variation hn he
  have ha := A94N09.scale_ge hn
  unfold A94N09.scale at h ha
  linarith only [hd,hb,h,ha,A78N17.plus_nonneg N,A93N09.fee_small hn he,P13.hpos (above hn)]

theorem switch_point (k : ℕ) (hk : k ≤ 11) :
    (min 1 k : ℕ) + k.choose 2 ≤ k + k.choose 3 := by
  have ht : ∀ n ∈ range 12, min 1 n + n.choose 2 ≤ n + n.choose 3 := by decide +kernel
  exact ht k (mem_range.mpr (by omega))

theorem switch_refund (N : ℕ) (hr : r ∈ rows) (hk : r.key = [2001]) :
    -obs N r + diag N 0 ≤ J12a.bandCount N 0 + Base58.triples N := by
  rw [observation,← BM13.count,Base58.triples,BQ16.diag,← sum_neg_distrib,
    ← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun p hp => ?_
  have hz : countAt N p 0 = (start N p).card := rfl
  have ha := Full96.budget hp
  rw [weight,J12a.incidence_singleton hr hk,ite_eq_left rfl,
    ← count_marks hp (by decide : 0 < 16),hz,Int.cast_neg,Int.cast_natCast,neg_neg]
  exact_mod_cast switch_point (start N p).card (by omega)

theorem switch_upper (hn : threshold ≤ N) (he : Even N)
    (hr : r ∈ rows) (hk : r.key = [2001]) :
    -obs N r < 2.240180749998679 * H N := by
  have ht := (le_max_right _ _).trans ((Next75A17.pure_bounds hn he).1.trans
    (Next75A17.pure_bounds hn he).2)
  have hs := A95N17.first hn he
  have hw : 0 ≤ A80N17.wideErr N := sum_nonneg fun _ _ => abs_nonneg _
  unfold BE11.base at hs
  unfold Next75A17.cap at ht
  linarith only [ht,hs,hw,B90N06.corrected hn he,Triples74.scale hn he,
    zero_pairs hn he,switch_refund N hr hk,P13.hpos (above hn)]

theorem switch_price (hn : threshold ≤ N) (he : Even N)
    (hr : r ∈ rows) (hk : r.key = [2001]) :
    debit N r ≤ 0.02964334141468 * H N ∧
    ((r.price:ℝ)/70000000000000000 - 0.02964334141468) * H N ≤ rowSum N r := by
  have hp : ∀ t ∈ rows, t.key = [2001] → t.price = -154737618600879971 := by
    decide +kernel
  unfold debit Budget.den
  rw [hp r hr hk]
  push_cast
  have hx := (abs_le.mp (row_error hn r hr)).1
  change _ ≤ rowSum N r - obs N r at hx
  constructor <;> linarith only [switch_upper hn he hr hk,hx,
    P13.hpos (above hn)]

#print axioms exact_pair
#print axioms pair_le_row
#print axioms zero_pairs
#print axioms switch_price

open private Article169.A80N17.cellErr from A80N17

theorem zero_three (hn : threshold ≤ N) (he : Even N) :
    0.120774671262107 * H N ≤ cross N 0 3 := by
  have he' (j : ℕ) : 0 ≤ Article169.A80N17.cellErr N 0 j :=
    sum_nonneg fun _ _ => abs_nonneg _
  have h1 : 0 ≤ B76N17.singleErr N := sum_nonneg fun _ _ => abs_nonneg _
  have h3 : 0 ≤ Next75A17.tripleErr N := sum_nonneg fun _ _ => abs_nonneg _
  linarith only [A94N06.Rect.cross3 hn he,base_lower hn he,A93N06.five N,h1,h3,
    he' 8,he' 9,he' 10,he' 11,B90N06.corrected hn he,P13.hpos (above hn)]


/-- Certified lower coefficients in units of 10⁻¹⁸. -/
def ticks (i j : ℕ) : ℕ := match i,j with
  | 0,0 => 213078907821190000
  | 0,1 => 284644195051599772
  | 0,2 => 250069010378060864
  | 0,3 => 120774671262107000
  | 0,4 => 119335259409721422
  | 0,5 => 171738529419587641
  | 0,6 => 155057185710986597
  | 0,7 => 81266935601132824
  | 0,8 => 17416880474791100
  | 0,9 => 17695877876913072
  | 0,10 => 66667775612582603
  | 0,11 => 11763257664501942
  | 0,12 => 1498273691403545
  | 1,1 => 93822234884351935
  | 1,2 => 162083193880711167
  | 1,3 => 76839599891361909
  | 1,4 => 74543081349819965
  | 1,5 => 103513837639246083
  | 1,6 => 86145112991045336
  | 1,7 => 38794275764730420
  | 1,8 => 7132543481889145
  | 1,9 => 6539768392187144
  | 2,2 => 68417167504309860
  | 2,3 => 63174655801774310
  | 2,4 => 59617315960366450
  | 2,5 => 78103787115386696
  | 2,6 => 55426510063955247
  | _,_ => 0

def keys : List (ℕ × ℕ) := [(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),(0,8),(0,9),(0,10),(0,11),(0,12),(1,1),(1,2),(1,3),(1,4),(1,5),(1,6),(1,7),(1,8),(1,9),(2,2),(2,3),(2,4),(2,5),(2,6)]

theorem grid (hn : threshold ≤ N) (he : Even N) :
    ∀ k ∈ keys, ((ticks k.1 k.2:ℝ) / 10^18) * H N ≤ moment N k.1 k.2 := by
  have hb := base_lower hn he
  have ha := A94N09.scale_ge hn
  have hp := P13.hpos (above hn)
  have hlog := div_nonneg hp.le (log_natCast_nonneg N)
  simp only [keys,List.forall_mem_cons]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,by simp⟩
  · change ((213078907821190000:ℕ):ℝ) / 10^18 * H N ≤ BQ16.diag N 0
    rw [Nat.cast_ofNat]
    linarith only [zero_pairs hn he]
  · change ((284644195051599772:ℕ):ℝ) / 10^18 * H N ≤ cross N 0 1
    rw [Nat.cast_ofNat]
    linarith only [A97N03.shifted01 hn he,hb,ha]
  · change ((250069010378060864:ℕ):ℝ) / 10^18 * H N ≤ cross N 0 2
    rw [Nat.cast_ofNat]
    linarith only [A97N03.shifted02 hn he,hb,ha]
  · change ((120774671262107000:ℕ):ℝ) / 10^18 * H N ≤ cross N 0 3
    rw [Nat.cast_ofNat]
    linarith only [zero_three hn he]
  · change ((119335259409721422:ℕ):ℝ) / 10^18 * H N ≤ cross N 0 4
    rw [Nat.cast_ofNat]
    linarith only [A97N03.shifted04 hn he,hb,ha]
  · change ((171738529419587641:ℕ):ℝ) / 10^18 * H N ≤ cross N 0 5
    rw [Nat.cast_ofNat]
    linarith only [A97N03.shifted05 hn he,hb,ha]
  · change ((155057185710986597:ℕ):ℝ) / 10^18 * H N ≤ cross N 0 6
    rw [Nat.cast_ofNat]
    linarith only [A97N03.shifted06 hn he,hb,ha]
  · change ((81266935601132824:ℕ):ℝ) / 10^18 * H N ≤ cross N 0 7
    rw [Nat.cast_ofNat]
    linarith only [A97N03.shifted07 hn he,hb,ha]
  · change ((17416880474791100:ℕ):ℝ) / 10^18 * H N ≤ cross N 0 8
    rw [Nat.cast_ofNat]
    linarith only [A97N03.shifted08 hn he,hb,ha]
  · change ((17695877876913072:ℕ):ℝ) / 10^18 * H N ≤ cross N 0 9
    rw [Nat.cast_ofNat]
    linarith only [A97N03.shifted09 hn he,hb,ha]
  · change ((66667775612582603:ℕ):ℝ) / 10^18 * H N ≤ cross N 0 10
    rw [Nat.cast_ofNat]
    linarith only [A97N03.shifted010 hn he,hb,ha]
  · change ((11763257664501942:ℕ):ℝ) / 10^18 * H N ≤ cross N 0 11
    rw [Nat.cast_ofNat]
    linarith only [A93N06.boost hn he,hlog,hp]
  · change ((1498273691403545:ℕ):ℝ) / 10^18 * H N ≤ cross N 0 12
    rw [Nat.cast_ofNat]
    linarith only [A97N06.cross_lower hn he,ha,hp]
  · change ((93822234884351935:ℕ):ℝ) / 10^18 * H N ≤ BQ16.diag N 1
    rw [Nat.cast_ofNat]
    linarith only [A97N03.shifted11 hn he,hb,ha]
  · change ((162083193880711167:ℕ):ℝ) / 10^18 * H N ≤ cross N 1 2
    rw [Nat.cast_ofNat]
    linarith only [A97N03.shifted12 hn he,hb,ha]
  · change ((76839599891361909:ℕ):ℝ) / 10^18 * H N ≤ cross N 1 3
    rw [Nat.cast_ofNat]
    linarith only [A97N03.shifted13 hn he,hb,ha]
  · change ((74543081349819965:ℕ):ℝ) / 10^18 * H N ≤ cross N 1 4
    rw [Nat.cast_ofNat]
    linarith only [A97N03.shifted14 hn he,hb,ha]
  · change ((103513837639246083:ℕ):ℝ) / 10^18 * H N ≤ cross N 1 5
    rw [Nat.cast_ofNat]
    linarith only [A97N03.shifted15 hn he,hb,ha]
  · change ((86145112991045336:ℕ):ℝ) / 10^18 * H N ≤ cross N 1 6
    rw [Nat.cast_ofNat]
    linarith only [A97N03.shifted16 hn he,hb,ha]
  · change ((38794275764730420:ℕ):ℝ) / 10^18 * H N ≤ cross N 1 7
    rw [Nat.cast_ofNat]
    linarith only [A97N03.shifted17 hn he,hb,ha]
  · change ((7132543481889145:ℕ):ℝ) / 10^18 * H N ≤ cross N 1 8
    rw [Nat.cast_ofNat]
    linarith only [A97N03.shifted18 hn he,hb,ha]
  · change ((6539768392187144:ℕ):ℝ) / 10^18 * H N ≤ cross N 1 9
    rw [Nat.cast_ofNat]
    linarith only [A97N03.shifted19 hn he,hb,ha]
  · change ((68417167504309860:ℕ):ℝ) / 10^18 * H N ≤ BQ16.diag N 2
    rw [Nat.cast_ofNat]
    linarith only [A97N03.shifted22 hn he,hb,ha]
  · change ((63174655801774310:ℕ):ℝ) / 10^18 * H N ≤ cross N 2 3
    rw [Nat.cast_ofNat]
    linarith only [A97N03.shifted23 hn he,hb,ha]
  · change ((59617315960366450:ℕ):ℝ) / 10^18 * H N ≤ cross N 2 4
    rw [Nat.cast_ofNat]
    linarith only [A97N03.shifted24 hn he,hb,ha]
  · change ((78103787115386696:ℕ):ℝ) / 10^18 * H N ≤ cross N 2 5
    rw [Nat.cast_ofNat]
    linarith only [A97N03.shifted25 hn he,hb,ha]
  · change ((55426510063955247:ℕ):ℝ) / 10^18 * H N ≤ cross N 2 6
    rw [Nat.cast_ofNat]
    linarith only [A97N03.shifted26 hn he,hb,ha]

#print axioms grid

def addr (r : Row) : ℕ × ℕ := (r.key.getD 0 16, r.key.getD 1 16)
def selected (r : Row) : Bool := decide
  (r.key = [(addr r).1,(addr r).2] ∧ addr r ∈ keys)
def pairRows := rows.tail.filter selected

def pairFee (r : Row) : ℚ :=
  max ((r.price:ℚ)/70000000000000000 -
    (ticks (addr r).1 (addr r).2:ℚ) / 10^18) 0

/-- Both the signed debit on the sieve pool and the original full row
are controlled without a row-to-pool error on the pair rows. -/
theorem pair_price (hn : threshold ≤ N) (he : Even N) (hr : r ∈ pairRows) :
    debit N r ≤ (pairFee r:ℝ) * H N ∧
    ((r.price:ℝ)/70000000000000000 - (pairFee r:ℝ)) * H N ≤ rowSum N r := by
  obtain ⟨ht,hs⟩ := List.mem_filter.mp hr
  have hm := List.mem_of_mem_tail ht
  obtain ⟨hk,hk'⟩ := of_decide_eq_true hs
  have hb : ∀ k ∈ keys, k.1 ≤ k.2 ∧ k.2 < 16 := by decide +kernel
  have ho := grid hn he (addr r) hk'
  rw [← exact_pair N hm hk (hb _ hk').1 (hb _ hk').2] at ho
  have hp := pair_le_row N hm (by rw [hk]; rfl)
  have h : (r.price:ℝ)/70000000000000000 -
      (ticks (addr r).1 (addr r).2:ℝ) / 10^18 ≤ (pairFee r:ℝ) := by
    unfold pairFee
    push_cast
    exact le_max_left _ _
  unfold debit Budget.den
  constructor <;> linarith only [hp,ho,mul_le_mul_of_nonneg_right h (P13.hpos (above hn)).le]

def shortFee (r : Row) : ℚ :=
  if r.key = [2001] then 2964334141468 / 10^14 else A101N14.allowance r

theorem singleton_price (hn : threshold ≤ N) (he : Even N) (hr : r ∈ A101N14.shortRows) :
    debit N r ≤ (shortFee r:ℝ) * H N ∧
    ((r.price:ℝ)/70000000000000000 - (shortFee r:ℝ)) * H N ≤ rowSum N r := by
  have hs := A101N14.short_bound hn he r hr
  obtain ⟨hr,hl⟩ := List.mem_filter.mp hr
  obtain ⟨i,hk⟩ := List.length_eq_one_iff.mp (of_decide_eq_true hl)
  rcases J12a.singleton_spec hr hk with ⟨hi,_⟩ | ⟨rfl,_⟩
  · have hne : r.key ≠ [2001] := by rw [hk]; simp; omega
    rw [shortFee,ite_eq_right hne]
    rw [A101N14.shortFee,ite_eq_right hne] at hs
    refine ⟨?_,hs⟩
    have heq : obs N r = -J12a.bandCount N i := by
      rw [obs,J12a.sumAP_singleton hr hk N,ite_eq_right (by omega : i ≠ 2001)]
      rfl
    rw [debit,heq,Budget.den,A101N14.allowance,hk]
    simp only [List.headD_cons]
    push_cast
    linarith only [A101N14.band_upper hn he hi,A101N14.returned_nn hn he {i},
      P13.hpos (above hn)]
  rw [shortFee,ite_eq_left hk]
  have h := switch_price hn he hr hk
  norm_num at h ⊢
  exact h

def controlled := A101N14.shortRows ++ pairRows
def fee (r : Row) := if r.key.length = 1 then shortFee r else pairFee r

theorem prices (hn : threshold ≤ N) (he : Even N) (hr : r ∈ controlled) :
    debit N r ≤ (fee r:ℝ) * H N ∧
    ((r.price:ℝ)/70000000000000000 - (fee r:ℝ)) * H N ≤ rowSum N r := by
  rcases List.mem_append.mp hr with h|h
  · rw [fee,ite_eq_left (of_decide_eq_true (List.mem_filter.mp h).2)]
    exact singleton_price hn he h
  · have h2 := (of_decide_eq_true (List.mem_filter.mp h).2).1
    rw [fee,ite_eq_right (show r.key.length ≠ 1 by rw [h2]; simp)]
    exact pair_price hn he h

private theorem cast_fee (xs : List Row) (f : Row → ℚ) :
    Tables.error (fun r => (f r:ℝ)) xs =
      (((xs.map (fun r => (r.amp:ℚ) * f r)).sum : ℚ) : ℝ) := by
  rw [Rat.cast_list_sum,List.map_map]
  simp only [Tables.error,Function.comp_def,Rat.cast_mul,Rat.cast_natCast]

theorem pair_budget : pairRows.length = 27 ∧
    Tables.error (fun r => (pairFee r:ℝ)) pairRows ≤
      18 * 10^7 * 0.37786463782099 := by
  refine ⟨by decide +kernel,?_⟩
  rw [cast_fee]
  have h : (pairRows.map (fun r => (r.amp:ℚ) * pairFee r)).sum ≤
      18 * 10^7 * (37786463782099 / 10^14:ℚ) := by decide +kernel
  have hr := (Rat.cast_le (K:=ℝ)).mpr h
  push_cast at hr
  exact hr.trans (by norm_num)

#print axioms pair_price
#print axioms singleton_price
#print axioms prices
#print axioms pair_budget


theorem triple_cap (hn : threshold ≤ N) (he : Even N) :
    Base58.triples N < 0.020758821431915 * H N := by
  have ht := (le_max_right _ _).trans ((Next75A17.pure_bounds hn he).1.trans
    (Next75A17.pure_bounds hn he).2)
  have hs : 0 ≤ B76N17.singleErr N := sum_nonneg fun _ _ => abs_nonneg _
  have hw : 0 ≤ A80N17.wideErr N := sum_nonneg fun _ _ => abs_nonneg _
  unfold Next75A17.cap at ht
  linarith only [ht,hs,hw,B90N06.corrected hn he,Triples74.scale hn he,P13.hpos (above hn)]

theorem triple_obs (N : ℕ) (hr : r ∈ rows) (hk : r.key = [0,0,0]) :
    obs N r = -Base58.triples N := by
  have hs : ∀ t ∈ rows, t.key = [0,0,0] → t.sign = -1 := by decide +kernel
  rw [observation,BN01.triples,← sum_neg_distrib]
  refine sum_congr rfl fun p _ => ?_
  have hh (s : List ℕ) :
      (s.map fun i => [i]).count [0,0,0] = 0 :=
    List.count_eq_zero_of_not_mem (by simp)
  rw [weight,incidence,hk,hs r hr hk,← Pattern.fast_eq]
  unfold Pattern.fast
  rw [ite_eq_right (by decide : ¬ ([0,0,0] == ([2001]:List ℕ)) = true)]
  by_cases hz : 0 ∈ marks N (N-p) <;> simp [hz,hh,V20.low,Pattern.freq_eq]

theorem triple_price (hn : threshold ≤ N) (he : Even N) (hr : r ∈ rows)
    (hk : r.key = [0,0,0]) :
    debit N r ≤ 0.005794705250638 * H N ∧
    ((r.price:ℝ)/70000000000000000 - 0.005794705250638) * H N ≤ rowSum N r := by
  have hp : ∀ t ∈ rows, t.key = [0,0,0] → t.price = -1047488132689460 := by decide +kernel
  have hx := (abs_le.mp (row_error hn r hr)).1
  change _ ≤ rowSum N r - obs N r at hx
  unfold debit Budget.den
  rw [hp r hr hk]
  push_cast
  constructor <;> linarith only [hx,triple_obs N hr hk,triple_cap hn he,P13.hpos (above hn)]

def keep (r : Row) := decide (r.key.length = 1 ∨ selected r = true ∨ r.key = [0,0,0])
def covered := rows.tail.filter keep
def unpriced := rows.tail.filter fun r => !(keep r)
def allowance (r : Row) : ℚ :=
  if r.key = [0,0,0] then 5794705250638 / 10^15 else fee r

theorem row_prices (hn : threshold ≤ N) (he : Even N) (hr : r ∈ covered) :
    debit N r ≤ (allowance r:ℝ) * H N ∧
    ((r.price:ℝ)/70000000000000000 - (allowance r:ℝ)) * H N ≤ rowSum N r := by
  obtain ⟨ht,hc⟩ := List.mem_filter.mp hr
  have hm := List.mem_of_mem_tail ht
  by_cases h : r.key = [0,0,0]
  · rw [allowance,ite_eq_left h]
    have hh := triple_price hn he hm h
    norm_num at hh ⊢
    exact hh
  rw [allowance,ite_eq_right h]
  apply prices hn he
  apply List.mem_append.mpr
  rcases of_decide_eq_true hc with h1|h2|h3
  · exact Or.inl (List.mem_filter.mpr ⟨hm,decide_eq_true h1⟩)
  · exact Or.inr (List.mem_filter.mpr ⟨ht,h2⟩)
  · exact (h h3).elim

theorem budget : covered.length = 45 ∧ unpriced.length = 145 ∧
    Tables.error (fun r => (allowance r:ℝ)) covered ≤
      18 * 10^7 * 0.754734740589005 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  rw [cast_fee]
  have h : (covered.map (fun r => (r.amp:ℚ) * allowance r)).sum ≤
      18 * 10^7 * (754734740589005 / 10^15:ℚ) := by decide +kernel
  have hr := (Rat.cast_le (K:=ℝ)).mpr h
  push_cast at hr
  exact hr.trans (by norm_num)

private theorem partition (f : Row → ℝ) (xs : List Row) :
    Book52.total f xs = Book52.total f (xs.filter keep) +
      Book52.total f (xs.filter fun r => !(keep r)) := by
  induction xs with
  | nil => simp [Book52.total]
  | cons r xs ih =>
    unfold Book52.total at *
    cases h : keep r <;> simp [h,ih] <;> ring

theorem charged190 (hn : threshold ≤ N) (he : Even N) :
    A101N03.debit190 N ≤ 18 * 0.754734740589005 * H N +
      Book52.total (debit N) unpriced / 10^7 := by
  have h : Book52.total (debit N) covered ≤
      Tables.error (fun r => (allowance r:ℝ)) covered * H N := by
    unfold Book52.total Tables.error
    rw [← List.sum_map_mul_right]
    refine List.sum_le_sum fun r hr => ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (row_prices hn he hr).1 (by positivity)
  have heq : A101N03.debit190 N =
      (Book52.total (debit N) covered + Book52.total (debit N) unpriced) / 10^7 :=
    congrArg (· / (10:ℝ)^7) (partition (debit N) rows.tail)
  linarith only [heq,h,mul_le_mul_of_nonneg_right budget.2.2 (P13.hpos (above hn)).le]

#print axioms triple_price
#print axioms row_prices
#print axioms budget
#print axioms charged190


open A100N14 (marked hits refund)
open A101N14 (points moments)
open private Article169.Full96.weighted from Full96
open private Article169.A101N14.counts from A101N14
open private Article169.BE12.words Article169.BE12.mem_words from Route56.E12

private theorem narrow : ∀ a ∈ range 12, ∀ b ∈ range 10,
    100*a + 120*b ≤ 1148 → 42*b*(a+b) ≤ 420*b + a.choose 3 := by
  decide +kernel

private theorem exceptions : ∀ n : Fin 3,
    (Article169.BE12.words 16 n.val).all (fun s =>
      decide (A99N14.dust s ≠ 0 → points s + 9 ≤ 9 * hits s)) = true := by
  decide +kernel

private theorem marked_point (hn : threshold ≤ N) (hp : p ∈ marked N) :
    let s := V20.low N (N-p)
    points s + 9 ≤ 9 * hits s := by
  obtain ⟨hp,hd⟩ := mem_filter.mp hp
  let s := V20.low N (N-p)
  have hs : s.Pairwise (· ≤ ·) :=
    (List.pairwise_insertionSort (· ≤ ·) _).sublist List.filter_sublist
  have hb : ∀ j ∈ s, j < 16 := fun _ h => of_decide_eq_true (List.mem_filter.mp h).2
  exact of_decide_eq_true (List.all_eq_true.mp
    (exceptions ⟨s.length,Nat.lt_succ_of_le (A100N14.support hn hp)⟩)
    s (Article169.BE12.mem_words (by decide) hs rfl hb)) hd

private theorem graph (s : List ℕ) :
    (points s:ℝ) + hits s ≤ (hits s:ℝ) * s.length := by
  have h := Article169.A101N14.counts s
  have h1 : (s.count 0:ℝ) + s.count 1 + s.count 3 + s.count 4 + s.count 5 +
      s.count 6 + s.count 8 + s.count 9 ≤ s.length := by
    exact_mod_cast (show s.count 0 + s.count 1 + s.count 3 + s.count 4 + s.count 5 +
      s.count 6 + s.count 8 + s.count 9 ≤ s.length by omega)
  have h6 : (s.count 6:ℝ) * (s.count 0 + (s.count 1:ℝ) + 1) ≤ (s.count 6:ℝ) * s.length := by
    by_cases h6 : s.count 6 = 0
    · simp [h6]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast
      (show s.count 0 + s.count 1 + 1 ≤ s.length by omega)) (by positivity)
  have h11 : (s.count 11:ℝ) * (s.count 0 + (1:ℝ)) ≤ (s.count 11:ℝ) * s.length := by
    by_cases h11 : s.count 11 = 0
    · simp [h11]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast
      (show s.count 0 + 1 ≤ s.length by omega)) (by positivity)
  unfold points hits
  push_cast
  rw [Nat.cast_choose_two]
  linarith only [h6,h11,mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α:=ℝ) (s.count 1))]

/-- Length eleven requires at least nine zero labels. The triple moment
pays for the single excess neighbour in that case. -/
theorem local_cap (hp : p ∈ V20.survivors N) :
    let s := V20.low N (N-p)
    (points s:ℝ) ≤ 9 * (hits s:ℝ) + ((s.count 0).choose 3:ℝ) / 42 := by
  let s := V20.low N (N-p)
  obtain ⟨hu,hr⟩ := mem_filter.mp hp
  obtain ⟨hm,pp⟩ := mem_filter.mp (mem_filter.mp hu).1
  have hc := BD16.low_cost (Nat.sub_lt (pp.pos.trans (mem_range.mp hm)) pp.pos) hr
  have hw := Article169.Full96.weighted s (fun _ h => of_decide_eq_true (List.mem_filter.mp h).2)
  have h := Article169.A101N14.counts s
  have hh : hits s ≤ s.length - s.count 0 := by unfold hits; omega
  have ht : 100 * s.count 0 + 120 * (s.length - s.count 0) ≤ 1148 := by
    change (s.map X08.pr).sum < 1149 at hc
    omega
  have ha := narrow (s.count 0) (mem_range.mpr (by omega)) (s.length - s.count 0)
    (mem_range.mpr (by omega)) ht
  rw [Nat.add_sub_of_le (show s.count 0 ≤ s.length by omega)] at ha
  have hf : 42 * hits s * s.length ≤ 420 * hits s + (s.count 0).choose 3 := by
    by_cases hl : s.length ≤ 10
    · have := Nat.mul_le_mul_left (42 * hits s) hl
      omega
    have hx := Nat.mul_le_mul_right (s.length - 10) hh
    rw [Nat.mul_sub,Nat.mul_sub] at hx
    rw [Nat.mul_assoc] at ha ⊢
    omega
  have he : 42 * (hits s:ℝ) * s.length ≤ 420 * (hits s:ℝ) + ((s.count 0).choose 3:ℝ) := by
    exact_mod_cast hf
  change (points s:ℝ) ≤ 9 * (hits s:ℝ) + ((s.count 0).choose 3:ℝ) / 42
  linarith only [he,graph s]

theorem simultaneous (hn : threshold ≤ N) :
    moments N ≤ 9 * refund N + Base58.triples N / 42 := by
  have hm : ((marked N).card : ℝ) =
      ∑ p ∈ V20.survivors N, if p ∈ marked N then (1:ℝ) else 0 := by
    rw [sum_boole,filter_mem_eq_inter,inter_eq_right.mpr]
    rw [R55.survivors_eq hn]
    exact fun _ h => R55.live_subset hn (mem_filter.mp (mem_filter.mp h).1).1
  rw [refund,hm,A100N14.count_eq,← sum_sub_distrib,mul_sum,Base58.triples,sum_div,← sum_add_distrib]
  simp only [moments,BQ16.cross,BQ16.diag,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun p hp => ?_
  have hb {j : ℕ} (hj : j < 16) : BQ16.countAt N p j =
      (V20.low N (N-p)).count j := BN01.band_card hp hj
  rw [hb (j:=0) (by decide),hb (j:=1) (by decide),hb (j:=6) (by decide),
    hb (j:=11) (by decide),hb (j:=3) (by decide),hb (j:=4) (by decide),
    hb (j:=5) (by decide),hb (j:=8) (by decide),hb (j:=9) (by decide),BN01.card hn hp]
  let s := V20.low N (N-p)
  apply le_trans (b := (points s:ℝ))
  · unfold points s
    push_cast
    exact le_rfl
  split
  · next h =>
    have ha : (points s:ℝ) + 9 ≤ 9 * (hits s:ℝ) := by exact_mod_cast marked_point hn h
    refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
    change (points s:ℝ) ≤ 9 * ((hits s:ℝ) - 1)
    linarith only [ha]
  · rw [sub_zero]
    exact local_cap hp

#print axioms local_cap
#print axioms simultaneous


theorem refund_floor (hn : threshold ≤ N) (he : Even N) :
    0.11994154 * H N < refund N := by
  have hs := simultaneous hn
  unfold moments at hs
  linarith only [base_lower hn he,hs,triple_cap hn he,A94N09.scale_ge hn,
    A97N03.shifted01 hn he,A97N03.shifted06 hn he,A97N03.shifted13 hn he,
    A97N03.shifted14 hn he,A97N03.shifted15 hn he,A97N03.shifted16 hn he,
    A97N03.shifted18 hn he,A97N03.shifted19 hn he,A97N03.shifted11 hn he,
    A93N06.boost hn he,P13.hpos (above hn),
    div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)]

open A101N14 (returned labels pending)
theorem marked_paid (hn : threshold ≤ N) (he : Even N) :
    ((marked N).card:ℝ) + returned N labels < 3.514456403548299673 * H N := by
  have h := refund_floor hn he
  unfold refund at h
  linarith only [h,A101N14.bands_paid hn he]

theorem marked_upper (hn : threshold ≤ N) (he : Even N) :
    (∑ q ∈ marked N, V17.positive N (N-q)) <
      0.0000003514456403548299673 * H N := by
  linarith only [A100N14.marked_cost hn,marked_paid hn he,A101N14.returned_nn hn he labels]

theorem margin (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N +
      (8.636921899035264050821658195502047102 * H N + Rank101.credits N +
        returned N labels / 10^7 - A99N13.tailDebt N - pending N) / 18 <
      (D b170 N:ℝ) := by
  linarith only [Rank101.high hn he,A101N14.remainder_eq hn,marked_paid hn he]

#print axioms refund_floor
#print axioms marked_paid
#print axioms marked_upper
#print axioms margin

end Article169.A102N14
