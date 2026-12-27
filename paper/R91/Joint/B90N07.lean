import Ledger90
import A90N17

noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 65536
open scoped Classical
namespace Article169.B90N07
open Finset Real Charge55 Anchor57
open V04 (size)
open A90N07 (credit creditAt rebate)
open C89N08 (kept)
variable {N p : ℕ}

open A90N18 (Y marksAt)


theorem clean_kept (hn : threshold ≤ N) (hp : p ∈ Base57.clean N) : kept N (N-p) := by
  obtain ⟨hv,hc⟩ := mem_inter.mp hp
  have hr := (mem_filter.mp hv).2
  obtain ⟨pr,hlt,_,ht,_⟩ := Exceptions.conditions hc hr
  have hl : 0 < log N := by linarith only [K15.huge hn]
  have hu := A90N02.tiny_log hn
  refine ⟨hr.1,(lt_div_iff₀ hl).mpr (hu.2.trans_lt (log_lt_log hu.1 ht)),
    (div_lt_iff₀ hl).mpr ?_,?_⟩
  · rw [one_mul]
    exact log_lt_log (hu.1.trans ht) (Nat.cast_lt.mpr (Nat.sub_lt (by omega) pr.pos))
  intro q hq
  have hf : q ∈ (N-p).primeFactors := by
    rw [← Nat.toFinset_factors,List.mem_toFinset]
    exact hq
  exact le_trans (by norm_num : (0.043:ℝ) ≤ 100/1149) (hr.2 q hf)

theorem marks_le (_hp : p ∈ V20.survivors N) (y : ℝ) :
    marksAt N p y ≤ (N-p).primeFactorsList.length := by
  unfold marksAt
  refine le_trans (b:=(N-p).primeFactors.card) (card_le_card (filter_subset _ _)) ?_
  rw [← Nat.toFinset_factors]
  apply List.toFinset_card_le

theorem miss_one (hn : threshold ≤ N) (hp : p ∈ Base57.clean N) {y : ℝ}
    (hy : ((N-p).primeFactorsList.length:ℝ) * y ≤ 0.999999) :
    marksAt N p y < (N-p).primeFactorsList.length := by
  obtain ⟨hc,hs⟩ := BG19.clean_sizes hp
  by_contra! h
  have eq : (N-p).primeFactors.filter (fun q => size N q < y) = (N-p).primeFactors :=
    eq_of_subset_of_card_le (filter_subset _ _) (hc.trans_le h)
  have hh : ∑ q ∈ (N-p).primeFactors, size N q ≤ ∑ _q ∈ (N-p).primeFactors, y := by
    refine sum_le_sum fun q hq => ?_
    have hq' : q ∈ (N-p).primeFactors.filter (fun r => size N r < y) := by rwa [eq]
    exact (mem_filter.mp hq').2.le
  rw [hs,sum_const,nsmul_eq_mul,hc] at hh
  exact (clean_kept hn hp).2.1.not_ge (hh.trans hy)

theorem creditAt_nn (N m : ℕ) : 0 ≤ creditAt N m := by
  unfold creditAt
  split <;> positivity

theorem size_limit (hn : threshold ≤ N) (hp : p ∈ V20.survivors N) :
    (N-p).primeFactorsList.length ≤ 11 := by
  have hpr := (mem_filter.mp (mem_filter.mp (mem_filter.mp hp).1).1).2
  have hr := (mem_filter.mp hp).2
  have hm := zero_lt_one.trans hr.1
  have ht : size N (N-p) < 1 := by
    rw [size,div_lt_one (log_pos (by exact_mod_cast above hn))]
    exact log_lt_log (Nat.cast_pos.mpr hm) (Nat.cast_lt.mpr (Nat.sub_lt (by omega) hpr.pos))
  have he := Nat.prod_primeFactorsList hm.ne'
  have hu := A90N07.log_prod N (N-p).primeFactorsList (he.symm ▸ hm.ne')
  rw [he] at hu
  have hh : ((N-p).primeFactorsList.map (fun _ => (100:ℝ)/1149)).sum ≤
      ((N-p).primeFactorsList.map (size N)).sum := by
    refine List.sum_le_sum fun q hq => hr.2 q ?_
    rw [← Nat.toFinset_factors,List.mem_toFinset]
    exact hq
  rw [hu,List.map_const',List.sum_replicate,nsmul_eq_mul] at hh
  by_contra! h
  have hv : (12:ℝ) ≤ (N-p).primeFactorsList.length := by exact_mod_cast h
  linarith only [hh,ht,hv]

theorem row (hn : threshold ≤ N) (hp : p ∈ Base57.clean N) :
    ((marksAt N p Y - 2 : ℕ):ℝ) ≤ 2000000000 * creditAt N (N-p) := by
  have hv := (mem_inter.mp hp).1
  have hm := marks_le hv Y
  have hb := size_limit hn hv
  by_cases hl : 4 ≤ (N-p).primeFactorsList.length
  · have ht : ∀ i ∈ range 12, 4 ≤ i → i - 2 ≤ 2 * rebate i := by decide +kernel
    have ha := (Nat.sub_le_sub_right hm 2).trans (ht _ (mem_range.mpr (by omega)) hl)
    have hf := (Nat.cast_le (α:=ℝ)).mpr ha
    push_cast at hf
    rw [creditAt,ite_eq_left ⟨clean_kept hn hp,hl⟩]
    linarith only [hf]
  have hlt := miss_one hn hp (y:=Y) (by
    have h : ((N-p).primeFactorsList.length:ℝ) ≤ 3 := by exact_mod_cast (show (N-p).primeFactorsList.length ≤ 3 by omega)
    unfold Y
    linarith only [h])
  rw [show marksAt N p Y - 2 = 0 by omega,Nat.cast_zero]
  exact mul_nonneg (by norm_num) (creditAt_nn _ _)

theorem saved_bound (hn : threshold ≤ N) :
    Clip90.saved N Y ≤ 2000000000 * credit N + 11 * (H N / 10^107) := by
  have hs : V20.survivors N ⊆ primes N := fun _ h =>
    (mem_filter.mp (mem_filter.mp h).1).1
  have hc := sum_le_sum (s:=V20.survivors N) (fun p hp => show
      ((marksAt N p Y - 2 : ℕ):ℝ) ≤ 2000000000 * creditAt N (N-p) +
        (if p ∈ Exceptions.removed N then (11:ℝ) else 0) from by
    by_cases hr : p ∈ Exceptions.removed N
    · rw [ite_eq_left hr]
      have hh : marksAt N p Y - 2 ≤ 11 :=
        (Nat.sub_le _ _).trans ((marks_le hp Y).trans (size_limit hn hp))
      exact le_add_of_nonneg_of_le (mul_nonneg (by norm_num) (creditAt_nn _ _)) (by exact_mod_cast hh)
    rw [ite_eq_right hr,add_zero]
    exact row hn (mem_inter.mpr ⟨hp,mem_sdiff.mpr ⟨hs hp,hr⟩⟩))
  rw [sum_add_distrib,← mul_sum,← sum_filter,sum_const,nsmul_eq_mul] at hc
  have ht : (∑ p ∈ V20.survivors N, creditAt N (N-p)) ≤ credit N :=
    sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => creditAt_nn _ _)
  have hh := Nat.cast_le (α:=ℝ) |>.mpr (card_le_card (show
    (V20.survivors N).filter (fun p => p ∈ Exceptions.removed N) ⊆ Exceptions.removed N
      from fun _ h => (mem_filter.mp h).2))
  unfold Clip90.saved
  linarith only [hc,ht,hh,Exceptions.removed_card hn]

theorem positive (hn : threshold ≤ N) (he : Even N) :
    0.00000000000306789418893705 * H N < credit N := by
  have h := Mix90.price hn he
  unfold Mix90.returned at h
  linarith only [(max_le_iff.mp h).1,saved_bound hn,P13.hpos (above hn)]

#print axioms saved_bound
#print axioms positive

open Base60 (b off)
open BQ16 (countAt)
open private Article169.BQ16.side_eq from Route60.Q16
open private Article169.A77N16.w_max from A77N16

def pack (N p : ℕ) := (start N p).card + b N p

theorem pack_le (hp : p ∈ V20.survivors N) : pack N p ≤ marksAt N p 0.1345 := by
  have hlt : p < N := by have := (mem_filter.mp hp).2.1; omega
  have hx : Disjoint (start N p) (off N p) :=
    disjoint_left.mpr fun _ h g => (mem_sdiff.mp (BQ03.off_subset_rest hp g)).2 h
  rw [pack,BQ01.card hp,← card_union_of_disjoint hx]
  refine card_le_card ?_
  intro q hq
  rcases mem_union.mp hq with h|h
  · exact mem_filter.mpr ⟨BM19.start_subset hlt h,by linarith only [(BM19.start_size h).2]⟩
  exact mem_filter.mpr ⟨(mem_sdiff.mp (BQ03.off_subset_rest hp h)).1,BQ03.off_size h⟩

theorem third_table : ∀ i ∈ range 12, ∀ k ∈ range 12,
    k ≤ i → (i ≤ 7 → k < i) →
    k.choose 3 ≤ 2 * (if 4 ≤ i then rebate i else 0) := by decide +kernel

theorem third_row (hn : threshold ≤ N) (hp : p ∈ Base57.clean N) :
    ((pack N p).choose 3 : ℝ) ≤ 2000000000 * creditAt N (N-p) := by
  have hv := (mem_inter.mp hp).1
  have hl := size_limit hn hv
  have hm := (pack_le hv).trans (marks_le hv _)
  have h := third_table _ (mem_range.mpr (by omega)) _ (mem_range.mpr (by omega)) hm
    (fun hs => (pack_le hv).trans_lt (miss_one hn hp (by
      have h7 : ((N-p).primeFactorsList.length:ℝ) ≤ 7 := by exact_mod_cast hs
      linarith only [h7])))
  have hh := (Nat.cast_le (α:=ℝ)).mpr h
  rw [creditAt]
  simp only [clean_kept hn hp,true_and]
  split_ifs at hh ⊢ <;> push_cast at hh <;> linarith only [hh]

def load3 (N : ℕ) := ∑ p ∈ V20.survivors N, ((pack N p).choose 3 : ℝ)

theorem third_max (hn : threshold ≤ N) :
    load3 N ≤ 2000000000 * credit N + 165 * (H N / 10^107) := by
  have hs : V20.survivors N ⊆ primes N := fun _ h =>
    (mem_filter.mp (mem_filter.mp h).1).1
  have hc := sum_le_sum (s:=V20.survivors N) (fun p hp => show
      ((pack N p).choose 3:ℝ) ≤ 2000000000 * creditAt N (N-p) +
        (if p ∈ Exceptions.removed N then (165:ℝ) else 0) from by
    by_cases hr : p ∈ Exceptions.removed N
    · rw [ite_eq_left hr]
      have hh : (pack N p).choose 3 ≤ 165 :=
        (Nat.choose_le_choose 3 ((pack_le hp).trans ((marks_le hp _).trans
          (size_limit hn hp)))).trans (by decide)
      exact le_add_of_nonneg_of_le (mul_nonneg (by norm_num) (creditAt_nn _ _)) (by exact_mod_cast hh)
    rw [ite_eq_right hr,add_zero]
    exact third_row hn (mem_inter.mpr ⟨hp,mem_sdiff.mpr ⟨hs hp,hr⟩⟩))
  rw [sum_add_distrib,← mul_sum,← sum_filter,sum_const,nsmul_eq_mul] at hc
  have ht : (∑ p ∈ V20.survivors N, creditAt N (N-p)) ≤ credit N :=
    sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => creditAt_nn _ _)
  have hh := Nat.cast_le (α:=ℝ) |>.mpr (card_le_card (show
    (V20.survivors N).filter (fun p => p ∈ Exceptions.removed N) ⊆ Exceptions.removed N
      from fun _ h => (mem_filter.mp h).2))
  unfold load3
  linarith only [hc,ht,hh,Exceptions.removed_card hn]

theorem alloc : ∀ k ∈ range 12, ∀ j ∈ range 12, k+j ≤ 11 →
    k.choose 3 + k.choose 2*j + k*j.choose 2 + j.choose 3 ≤ (k+j).choose 3 := by
  decide +kernel

def side3 (N : ℕ) := ∑ p ∈ V20.survivors N, ((b N p).choose 3:ℝ)

theorem third_min (hn : threshold ≤ N) :
    Base58.triples N + 5000/3071 * A77N16.mixed N + Fine66.tri N 0 1 + side3 N ≤ load3 N := by
  simp only [Base58.triples,A77N16.mixed,Fine66.tri,side3,load3,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun p hp => ?_
  have hl := (pack_le hp).trans ((marks_le hp _).trans (size_limit hn hp))
  unfold pack at hl ⊢
  have ha := alloc _ (mem_range.mpr (by omega)) _ (mem_range.mpr (by omega)) hl
  have ht := (Nat.cast_le (α:=ℝ)).mpr ha
  have heq : countAt N p 0 = (start N p).card := rfl
  have hm : countAt N p 1 ≤ b N p := by rw [Article169.BQ16.side_eq hp]; omega
  have hv := (Nat.cast_le (α:=ℝ)).mpr
    (Nat.mul_le_mul_left (start N p).card (Nat.choose_le_choose 2 hm))
  have hw : A77N16.incidence N p ≤ ((start N p).card.choose 2:ℝ) * ((b N p:ℝ)*0.6142) := by
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    have hh := sum_le_sum (s := off N p) fun q hq =>
      (Article169.A77N16.w_max (mem_filter.mp hq).1).2
    simpa only [sum_const,nsmul_eq_mul,← BQ01.card hp] using hh
  push_cast at ht hv
  rw [heq]
  linarith only [hw,ht,hv]

theorem strong (hn : threshold ≤ N) (he : Even N) :
    0.00000000001182150180577459 * H N + side3 N / 2000000000 +
      0.00000000000100475563326 * (H N / log N) < credit N := by
  linarith only [third_min hn,third_max hn,A90N08.pure hn he,(A90N17.moments hn he).2,
    (B89N19.moments hn he).1,P13.hpos (above hn)]

#print axioms third_min
#print axioms third_max
#print axioms strong


open A90N18 (M wing core)
open Clip90 (debit)
open Tail90 (tailT)

def cleanTwo (N : ℕ) := (Base57.clean N).filter fun p => Two (N-p)

theorem clean_count (N : ℕ) (y : ℝ) :
    2 * ((Base57.clean N).card : ℝ) ≤
      2 * ((cleanTwo N).card : ℝ) + debit N y + ((wing N y).card : ℝ) + 2 * ((core N y).card : ℝ) := by
  let f (p : ℕ) := min (marksAt N p y) 2
  have h : (∑ _p ∈ Base57.clean N, (2 : ℝ)) ≤
      ∑ p ∈ Base57.clean N, (2 * (if Two (N-p) then (1 : ℝ) else 0) +
        (f p : ℝ) + (if p ∈ wing N y then (1 : ℝ) else 0) +
        2 * (if p ∈ core N y then (1 : ℝ) else 0)) := by
    refine sum_le_sum fun p hp => ?_
    by_cases htwo : Two (N-p)
    · rw [ite_eq_left htwo,mul_one]
      exact ((le_add_of_nonneg_right (Nat.cast_nonneg _)).trans
        (le_add_of_nonneg_right (by positivity))).trans (le_add_of_nonneg_right (by positivity))
    rw [ite_eq_right htwo,mul_zero,zero_add]
    by_cases hf : f p < 2
    · have ht : p ∈ A90N18.tail N y := mem_filter.mpr ⟨hp, htwo, by unfold f at hf; omega⟩
      rcases (show f p = 0 ∨ f p = 1 by omega) with h0|h1
      · rw [ite_eq_left (show p ∈ core N y from mem_filter.mpr ⟨ht,by unfold f at h0; omega⟩),mul_one]
        exact le_add_of_nonneg_left (by positivity)
      rw [ite_eq_left (show p ∈ wing N y from mem_filter.mpr ⟨ht,by unfold f at h1; omega⟩),h1]
      exact le_trans (by norm_num : (2:ℝ) ≤ ((1:ℕ):ℝ) + 1) (le_add_of_nonneg_right (by positivity))
    have hl : (2:ℝ) ≤ f p := by exact_mod_cast le_of_not_gt hf
    exact (hl.trans (le_add_of_nonneg_right (by positivity))).trans (le_add_of_nonneg_right (by positivity))
  have hw : (Base57.clean N).filter (fun p => p ∈ wing N y) = wing N y :=
    filter_mem_eq_inter.trans (inter_eq_right.mpr (Subset.trans (filter_subset _ _) (filter_subset _ _)))
  have hk : (Base57.clean N).filter (fun p => p ∈ core N y) = core N y :=
    filter_mem_eq_inter.trans (inter_eq_right.mpr (Subset.trans (filter_subset _ _) (filter_subset _ _)))
  rw [sum_const,nsmul_eq_mul,mul_comm _ (2 : ℝ),sum_add_distrib,sum_add_distrib,
      sum_add_distrib,← mul_sum,← mul_sum,sum_boole,sum_boole,sum_boole,hw,hk] at h
  have hm : (∑ p ∈ Base57.clean N, (f p : ℝ)) ≤ debit N y :=
    sum_le_sum_of_subset_of_nonneg inter_subset_left fun _ _ _ => Nat.cast_nonneg _

  unfold cleanTwo
  linarith only [h, hm]

theorem chen_cut (hn : threshold ≤ N) (y : ℝ) :
    2 * ((V20.survivors N).card : ℝ) ≤
      2 * ((cleanTwo N).card : ℝ) + debit N y + ((wing N y).card : ℝ) +
      2 * ((core N y).card : ℝ) + 2 * H N / 10^107 := by
  have hsub : Base57.clean N ⊆ V20.survivors N := inter_subset_left
  have hrem : V20.survivors N \ Base57.clean N ⊆ Exceptions.removed N := by
    intro p hp
    obtain ⟨hv, hc⟩ := mem_sdiff.mp hp
    have hpr : p ∈ primes N := (mem_filter.mp (mem_filter.mp hv).1).1
    exact by_contra fun h => hc (mem_inter.mpr ⟨hv, mem_sdiff.mpr ⟨hpr, h⟩⟩)
  have herr : ((V20.survivors N \ Base57.clean N).card : ℝ) ≤ H N / 10^107 :=
    (Nat.cast_le.mpr (card_le_card hrem)).trans (Exceptions.removed_card hn)
  have hcard : ((V20.survivors N \ Base57.clean N).card : ℝ) +
      ((Base57.clean N).card : ℝ) = ((V20.survivors N).card : ℝ) := by
    exact_mod_cast card_sdiff_add_card_eq_card hsub

  linarith only [hcard,herr,clean_count N y]


theorem weighted (hn : threshold ≤ N) :
    2 * ((V20.survivors N).card:ℝ) - M N Y + (A90N08.pairs N - J12a.bandCount N 0)/3 ≤
      2 * ((cleanTwo N).card:ℝ) + (2 * ((wing N Y).card:ℝ) + (tailT N).card)/3 +
      2 * ((core N Y).card:ℝ) + 3 * Quartic70.fourth N + 2 * H N / 10^107 := by
  linarith only [chen_cut hn Y,Clip90.split N Y,Anchor90.combined hn]

theorem anchored (hn : threshold ≤ N) (he : Even N) :
    0.761958993124234371331 * H N + 2/3 * A78N17.plus00 N < ((cleanTwo N).card:ℝ) := by
  linarith only [A90N18.joint_lower hn he,weighted hn,A90N08.net hn he,
    New90.wing_cap hn he,New90.core_cap hn he,Tail90.tail_bound hn he,
    (B89N19.moments hn he).2,P13.hpos (above hn)]


#print axioms anchored

open C89N08 (tags units tripleAt triples linear linearLoss)
open A90N07 (hi)

theorem short (m : ℕ) (ht : Two m) : m.primeFactorsList.length ≤ 2 := by
  rcases ht with h | ⟨a,b,ha,hb,_,rfl⟩
  · simp [Nat.primeFactorsList_prime h]
  rw [(Nat.perm_primeFactorsList_mul ha.ne_zero hb.ne_zero).length_eq]
  simp [Nat.primeFactorsList_prime ha,Nat.primeFactorsList_prime hb]

theorem floor_table : ∀ i ∈ range 13, ∀ j ∈ range 13, 2 ≤ i → 2 ≤ j →
    1000 ≤ hi i + hi j → 208898836 ≤ units [i,j] := by decide +kernel

theorem floor_clean (hn : threshold ≤ N) (hp : p ∈ cleanTwo N) :
    0.208898836 ≤ C89N08.value N (N-p) := by
  obtain ⟨hc,ht⟩ := mem_filter.mp hp
  have hk := clean_kept hn hc
  have hs : (tags N (N-p)).length ≤ 2 := by simpa [tags] using short _ ht
  have hu := (A90N07.window hk).2
  have hr := A90N07.tag_range N (N-p)
  have hl (i : ℕ) (h : i ∈ tags N (N-p)) : 2 ≤ i := by
    rw [tags,List.mem_insertionSort] at h
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp h
    have hf : q ∈ (N-p).primeFactors := by
      rw [← Nat.toFinset_factors,List.mem_toFinset]
      exact hq
    have hlo : 100/1149 ≤ size N q := (mem_filter.mp (mem_inter.mp hc).1).2.2 q hf
    have hhi := (A90N07.band hk hq).2
    by_contra! hh
    have h78 : hi (C89N08.label N q) ≤ 78 :=
      (show ∀ i ∈ range 2, hi i ≤ 78 by decide +kernel) _ (mem_range.mpr hh)
    have hx : (hi (C89N08.label N q) : ℝ) ≤ 78 := by exact_mod_cast h78
    linarith only [hx,hhi,hlo]
  have hw : 208898836 ≤ units (tags N (N-p)) := by
    generalize tags N (N-p) = w at *
    match w with
    | [] => simp at hu
    | [i] =>
      have ht' : ∀ j ∈ range 13, 2 ≤ j → 208898836 ≤ units [j] := by decide +kernel
      exact ht' i (mem_range.mpr (hr i (by simp))) (hl i (by simp))
    | [i,j] =>
      exact floor_table i (mem_range.mpr (hr i (by simp))) j (mem_range.mpr (hr j (by simp)))
        (hl i (by simp)) (hl j (by simp)) (by simpa using hu)
    | _::_::_::_ => simp at hs
  rw [C89N08.value,ite_eq_left hk,le_div_iff₀ (by norm_num : (0:ℝ) < 1000000000)]
  have hh : (208898836:ℝ) ≤ units (tags N (N-p)) := by exact_mod_cast hw
  linarith only [hh]

def recovery (N : ℕ) := signed N (fun m => max (-C89N08.value N m) 0)

theorem recovery_ge (N : ℕ) : credit N ≤ recovery N := by
  unfold credit recovery signed
  refine sum_le_sum fun p _ => ?_
  unfold creditAt
  split
  · rename_i h
    have ht := A90N07.long_bound h.1 h.2
    rw [neg_div] at ht
    exact le_max_of_le_left (by linarith only [ht])
  exact le_max_right _ _

theorem clipped_floor (hn : threshold ≤ N) :
    0.208898836 * (cleanTwo N).card ≤ linear N + recovery N - triples N := by
  unfold linear recovery triples signed
  rw [← sum_add_distrib,← sum_sub_distrib]
  have hs : cleanTwo N ⊆ primes N :=
    fun _ hp => (mem_sdiff.mp (mem_inter.mp (mem_filter.mp hp).1).2).1
  rw [mul_comm,← nsmul_eq_mul,← sum_const]
  refine le_trans (b:=∑ p ∈ cleanTwo N, (C89N08.value N (N-p) + max (-C89N08.value N (N-p)) 0 -
      tripleAt N (N-p))) ?_ ?_
  · refine sum_le_sum fun p hp => ?_
    have hl := short _ (mem_filter.mp hp).2
    rw [tripleAt,ite_eq_right (by omega : (N-p).primeFactorsList.length ≠ 3),sub_zero]
    exact (floor_clean hn hp).trans (le_add_of_nonneg_right (le_max_right _ _))
  refine sum_le_sum_of_subset_of_nonneg hs fun p _ _ => ?_
  rw [tripleAt]
  simp only [max_def]
  split_ifs <;> linarith

theorem exact_transfer (N : ℕ) : linear N + recovery N - triples N ≤ (D12 N:ℝ) := by
  have hrow (m : ℕ) : C89N08.value N m + max (-C89N08.value N m) 0 - tripleAt N m ≤
      (if Two m then (1:ℝ) else 0) := by
    by_cases h : 0 ≤ C89N08.value N m
    · have hs := A90N07.strengthened_row N m
      rw [max_eq_right (neg_nonpos.mpr h),add_zero]
      exact le_trans (le_add_of_nonneg_right (creditAt_nn N m)) hs
    rw [max_eq_left (by linarith : 0 ≤ -C89N08.value N m),add_neg_cancel]
    have ht : 0 ≤ tripleAt N m := by
      rw [tripleAt]
      split
      · exact le_max_right _ _
      exact le_rfl
    split <;> linarith
  unfold linear recovery triples signed D12
  rw [← sum_add_distrib,← sum_sub_distrib]
  have h := sum_le_sum (s:=primes N) fun p _ => hrow (N-p)
  rwa [← sum_filter,sum_const,nsmul_eq_mul,mul_one] at h

theorem recovered_floor (hn : threshold ≤ N) (he : Even N) :
    0.1591723467433845 * H N + 0.13926589 * A78N17.plus00 N <
      linear N + recovery N - triples N := by
  linarith only [anchored hn he, clipped_floor hn, A78N17.plus_nonneg N,P13.hpos (above hn)]

theorem loss_cap (hn : threshold ≤ N) (he : Even N) :
    linearLoss N - recovery N + triples N + 0.13926589 * A78N17.plus00 N <
      4.1462542493106155 * H N := by
  unfold linearLoss C89N08.mainRate
  linarith only [recovered_floor hn he]

theorem new_balance (hn : threshold ≤ N) (he : Even N) :
    1.012627331333 * H N + recovery N ≤ (D b170 N:ℝ) + B b170 N + linearLoss N := by
  have ht := exact_transfer N
  rw [P01.split b170,Nat.cast_add] at ht
  have hs := A90N15.loss_bound hn he
  unfold C89N08.switchLoss C89N08.switchRate at hs
  unfold linearLoss C89N08.mainRate
  linarith only [ht,hs]

theorem improved (hn : threshold ≤ N) (he : Even N) :
    1.01262733134482150180577459 * H N + side3 N / 2000000000 +
      0.00000000000100475563326 * (H N / log N) <
      (D b170 N:ℝ) + B b170 N + linearLoss N := by
  linarith only [strong hn he,recovery_ge N,new_balance hn he]

#print axioms floor_clean
#print axioms recovery_ge
#print axioms exact_transfer
#print axioms recovered_floor
#print axioms loss_cap
#print axioms new_balance
#print axioms improved


end Article169.B90N07
