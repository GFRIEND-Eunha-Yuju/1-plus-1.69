import Close91
import B90N07
import B90N02
import B90N01
import B90N19

/-! Actual sieve mass after clipping negative weights and paying the switch.
The marked two-factor rows use the same debit as the higher-order incidence
bound. Unmarked rows retain the full large-band floor. -/
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 6000000
open scoped Classical
namespace Article169.A92N07
open Finset Real Charge55 Anchor57
open A90N18 (marksAt Y core wing M)
open Clip90 (debit saved)
open B90N07 (cleanTwo clean_kept recovery)
open C89N08 (linear linearLoss triples tripleAt tags units)
open Tail90 (tailT)
open V04 (size)
variable {N p : ℕ}

/-- A two-factor row already charged at the moving sieve cut. -/
def marked (N : ℕ) := (cleanTwo N).filter fun p => 0 < marksAt N p Y
def upper (N : ℕ) := cleanTwo N \ marked N

theorem clean_charge (N : ℕ) :
    2 * ((Base57.clean N).card : ℝ) + (marked N).card ≤
      2 * ((cleanTwo N).card : ℝ) + debit N Y + ((wing N Y).card : ℝ) +
        2 * ((core N Y).card : ℝ) := by
  let f (p : ℕ) := min (marksAt N p Y) 2
  have h : (∑ p ∈ Base57.clean N, ((2:ℝ) + if p ∈ marked N then 1 else 0)) ≤
      ∑ p ∈ Base57.clean N, (2 * (if Two (N-p) then (1 : ℝ) else 0) +
        (f p : ℝ) + (if p ∈ wing N Y then (1 : ℝ) else 0) +
        2 * (if p ∈ core N Y then (1 : ℝ) else 0)) := by
    refine sum_le_sum fun p hp => ?_
    by_cases ht : Two (N-p)
    · have ha : (if p ∈ marked N then (1:ℝ) else 0) ≤ f p := by
        split
        · rename_i h
          have := (mem_filter.mp h).2
          exact_mod_cast (show 1 ≤ f p by unfold f; omega)
        exact Nat.cast_nonneg _
      rw [ite_eq_left ht,mul_one]
      exact ((add_le_add le_rfl ha).trans (le_add_of_nonneg_right (by positivity))).trans
        (le_add_of_nonneg_right (by positivity))
    have ho : p ∉ marked N := fun hh => ht (mem_filter.mp (mem_filter.mp hh).1).2
    rw [ite_eq_right ho,add_zero,ite_eq_right ht,mul_zero,zero_add]
    by_cases hf : f p < 2
    · have hh : p ∈ A90N18.tail N Y := mem_filter.mpr ⟨hp,ht,by unfold f at hf; omega⟩
      rcases (show f p = 0 ∨ f p = 1 by omega) with h0|h1
      · rw [ite_eq_left (show p ∈ core N Y from mem_filter.mpr ⟨hh,by unfold f at h0; omega⟩),mul_one]
        exact le_add_of_nonneg_left (by positivity)
      rw [ite_eq_left (show p ∈ wing N Y from mem_filter.mpr ⟨hh,by unfold f at h1; omega⟩),h1]
      exact le_trans (by norm_num : (2:ℝ) ≤ ((1:ℕ):ℝ) + 1) (le_add_of_nonneg_right (by positivity))
    have hl : (2:ℝ) ≤ f p := by exact_mod_cast le_of_not_gt hf
    exact (hl.trans (le_add_of_nonneg_right (by positivity))).trans (le_add_of_nonneg_right (by positivity))
  have hw : wing N Y ⊆ Base57.clean N := (filter_subset _ _).trans (filter_subset _ _)
  have hk : core N Y ⊆ Base57.clean N := (filter_subset _ _).trans (filter_subset _ _)
  have hs : marked N ⊆ Base57.clean N := (filter_subset _ _).trans (filter_subset _ _)
  have hm : (∑ p ∈ Base57.clean N, (f p : ℝ)) ≤ debit N Y :=
    sum_le_sum_of_subset_of_nonneg inter_subset_left fun _ _ _ => Nat.cast_nonneg _
  simp only [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum, sum_boole,
    filter_mem_eq_inter,inter_eq_right.mpr hw,inter_eq_right.mpr hk,inter_eq_right.mpr hs] at h
  unfold cleanTwo
  linarith only [hm,h]

theorem charged (hn : threshold ≤ N) :
    2 * ((V20.survivors N).card : ℝ) + (marked N).card ≤
      2 * ((cleanTwo N).card : ℝ) + debit N Y + ((wing N Y).card : ℝ) +
        2 * ((core N Y).card : ℝ) + 2 * H N / 10^107 := by
  have hs : V20.survivors N ⊆ Base57.clean N ∪ Exceptions.removed N := by
    intro p hp
    by_cases hr : p ∈ Exceptions.removed N
    · exact mem_union_right _ hr
    exact mem_union_left _ (mem_inter.mpr ⟨hp,mem_sdiff.mpr
      ⟨(mem_filter.mp (mem_filter.mp hp).1).1,hr⟩⟩)
  have hc := Nat.cast_le (α:=ℝ) |>.mpr ((card_le_card hs).trans (card_union_le _ _))
  rw [Nat.cast_add] at hc
  linarith only [hc,clean_charge N,Exceptions.removed_card hn]

theorem aggregate (hn : threshold ≤ N) (he : Even N) :
    0.764291303193787836134 * H N + 2/3 * A78N17.plus00 N + (marked N).card / 2 <
      ((cleanTwo N).card:ℝ) := by
  linarith only [charged hn,Clip90.split N Y,B90N08.combined hn,
    B90N06.joint_lower hn he,B90N08.cross_lower hn he,B90N06.net hn he,
    Fine91.wing_cap hn he,Fine91.core_cap hn he,Best91.tail_bound hn he,
    (B89N19.moments hn he).2,P13.hpos (above hn)]

#print axioms aggregate

open A90N07 (hi)

theorem upper_floor (hn : threshold ≤ N) (hp : p ∈ upper N) :
    0.791101162 ≤ C89N08.value N (N-p) := by
  obtain ⟨ht,hm⟩ := mem_sdiff.mp hp
  obtain ⟨hc,h2⟩ := mem_filter.mp ht
  have hk := clean_kept hn hc
  have hs : (tags N (N-p)).length ≤ 2 := by simpa [tags] using B90N07.short _ h2
  have hu := (A90N07.window hk).2
  have hr := A90N07.tag_range N (N-p)
  have hl (i : ℕ) (h : i ∈ tags N (N-p)) : 11 ≤ i := by
    rw [tags,List.mem_insertionSort] at h
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp h
    have hf : q ∈ (N-p).primeFactors := by
      rw [← Nat.toFinset_factors,List.mem_toFinset]
      exact hq
    have hlo : Y ≤ size N q := le_of_not_gt fun hlt =>
      hm (mem_filter.mpr ⟨ht,card_pos.mpr ⟨q,mem_filter.mpr ⟨hf,hlt⟩⟩⟩)
    have hhi := (A90N07.band hk hq).2
    by_contra! hh
    have h320 : hi (C89N08.label N q) ≤ 320 :=
      (show ∀ i ∈ range 11, hi i ≤ 320 by decide +kernel) _ (mem_range.mpr hh)
    have hx : (hi (C89N08.label N q) : ℝ) ≤ 320 := by exact_mod_cast h320
    unfold Y at hlo
    linarith only [hx,hhi,hlo]
  have hw : 791101162 ≤ units (tags N (N-p)) := by
    generalize tags N (N-p) = w at *
    match w with
    | [] => simp at hu
    | [i] =>
      exact (show ∀ j ∈ range 13, 11 ≤ j → 791101162 ≤ units [j] by decide +kernel)
        i (mem_range.mpr (hr i (by simp))) (hl i (by simp))
    | [i,j] =>
      have ht' : ∀ a ∈ range 13, ∀ b ∈ range 13, 11 ≤ a → 11 ≤ b →
          1000 ≤ hi a + hi b → 791101162 ≤ units [a,b] := by decide +kernel
      exact ht' i (mem_range.mpr (hr i (by simp))) j (mem_range.mpr (hr j (by simp)))
        (hl i (by simp)) (hl j (by simp)) (by simpa using hu)
    | _::_::_::_ => simp at hs
  rw [C89N08.value,ite_eq_left hk,le_div_iff₀ (by norm_num : (0:ℝ) < 1000000000)]
  have hh : (791101162:ℝ) ≤ units (tags N (N-p)) := by exact_mod_cast hw
  linarith only [hh]

def pay (N p : ℕ) :=
  C89N08.value N (N-p) + max (-C89N08.value N (N-p)) 0 - tripleAt N (N-p)

def net (N : ℕ) := linear N + recovery N - triples N

theorem net_eq (N : ℕ) : net N = ∑ p ∈ primes N, pay N p := by
  simp only [net,linear,recovery,triples,signed,pay,sum_sub_distrib,sum_add_distrib]

theorem pay_nn (N p : ℕ) : 0 ≤ pay N p := by
  simp only [pay,tripleAt,max_def]
  split_ifs <;> linarith

theorem pay_on (hn : threshold ≤ N) (hp : p ∈ cleanTwo N) :
    pay N p = C89N08.value N (N-p) := by
  have hl := B90N07.short _ (mem_filter.mp hp).2
  have hh := B90N07.floor_clean hn hp
  rw [pay,tripleAt,ite_eq_right (by omega : (N-p).primeFactorsList.length ≠ 3),
    max_eq_right (by linarith only [hh] : -C89N08.value N (N-p) ≤ 0),add_zero,sub_zero]

theorem sub_primes (N : ℕ) : cleanTwo N ⊆ primes N :=
  fun _ hp => (mem_sdiff.mp (mem_inter.mp (mem_filter.mp hp).1).2).1

def outside (N : ℕ) := ∑ p ∈ primes N \ cleanTwo N, pay N p

theorem outside_nn (N : ℕ) : 0 ≤ outside N := sum_nonneg fun _ _ => pay_nn _ _

theorem part (N : ℕ) :
    net N = outside N + (∑ p ∈ upper N, pay N p) + ∑ p ∈ marked N, pay N p := by
  rw [net_eq,← sum_sdiff (sub_primes N) (f:=pay N),add_assoc]
  rw [upper,sum_sdiff (show marked N ⊆ cleanTwo N from filter_subset _ _)]
  rfl

theorem mass (hn : threshold ≤ N) :
    outside N + 0.791101162 * (upper N).card + 0.208898836 * (marked N).card ≤ net N := by
  have h₁ := sum_le_sum (s:=upper N) (fun p hp => show 0.791101162 ≤ pay N p from
    (upper_floor hn hp).trans_eq (pay_on hn (mem_sdiff.mp hp).1).symm)
  have h₂ := sum_le_sum (s:=marked N) (fun p hp => show 0.208898836 ≤ pay N p from
    (B90N07.floor_clean hn (mem_filter.mp hp).1).trans_eq (pay_on hn (mem_filter.mp hp).1).symm)
  rw [sum_const,nsmul_eq_mul] at h₁ h₂
  linarith only [part N,h₁,h₂]

theorem positive (hn : threshold ≤ N) (he : Even N) :
    0.3193191272042107 * H N + 0.2785317813333333 * A78N17.plus00 N +
      0.37330349 * (upper N).card + outside N < net N := by
  have hc : ((upper N).card:ℝ) + (marked N).card = (cleanTwo N).card := by
    exact_mod_cast card_sdiff_add_card_eq_card (show marked N ⊆ cleanTwo N from filter_subset _ _)
  linarith only [aggregate hn he,hc,mass hn,P13.hpos (above hn),A78N17.plus_nonneg N]

#print axioms positive

open A90N08 (pairAt more pair_eq)
open B90N08 (cross crossAt)
open BQ16 (countAt)
open private Article169.A78N17.part from A78N17
open private Article169.R70A16.tri01_local from R70A16

/-- Only four anchors and six additional marks can require the eighth
quartic charge. Count this support once, without a multiplicity price. -/
def critical (N : ℕ) := (V20.survivors N).filter fun p =>
  (start N p).card = 4 ∧ more N p = 6

def emptyStart (N : ℕ) := (V20.survivors N).filter fun p => (start N p).card = 0
def returned (N : ℕ) := ∑ p ∈ emptyStart N, (Anchor90.excess N p : ℝ)

theorem returned_nn (N : ℕ) : 0 ≤ returned N := sum_nonneg fun _ _ => Nat.cast_nonneg _

theorem critical_budget (hn : threshold ≤ N) :
    40 * ((critical N).card:ℝ) ≤ Fine66.tri N 0 1 := by
  have h : (∑ _p ∈ critical N, (40:ℝ)) ≤ ∑ p ∈ critical N,
      (countAt N p 0:ℝ) * ((countAt N p 1).choose 2:ℝ) := by
    refine sum_le_sum fun p hp => ?_
    obtain ⟨hv,ha,hb⟩ := mem_filter.mp hp
    have ht := B90N19.capacity hn hv
    have hj : 5 ≤ countAt N p 1 := by omega
    have h10 : 10 ≤ (countAt N p 1).choose 2 := (show 10 ≤ Nat.choose 5 2 by decide).trans
      (Nat.choose_le_choose 2 hj)
    have hc : countAt N p 0 = 4 := ha
    rw [hc]
    have hu : (10:ℝ) ≤ (countAt N p 1).choose 2 := by exact_mod_cast h10
    norm_num
    linarith only [hu]
  rw [sum_const,nsmul_eq_mul,mul_comm] at h
  exact h.trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity)

theorem critical_cap (hn : threshold ≤ N) (he : Even N) :
    ((critical N).card:ℝ) ≤ 0.000874153107577475 * H N := by
  have h1 : 0 ≤ B76N17.singleErr N := sum_nonneg fun _ _ => abs_nonneg _
  have h2 : 0 ≤ A80N17.wideErr N := sum_nonneg fun _ _ => abs_nonneg _
  linarith only [critical_budget hn,Article169.R70A16.tri01_local hn he,
    Article169.A78N17.part N 6,B90N06.corrected hn he,h1,h2,P13.hpos (above hn)]

open private Article169.Anchor90.occupancy from Anchor90

private theorem pack : ∀ a ∈ range 12, ∀ b ∈ range 10, 100*a+120*b ≤ 1148 →
    6*(2*a.choose 2 + a*b + (if a+b = 1 ∧ a ≠ 0 then 1 else 0)) + B90N08.units a b ≤
      6*(a + 3*(a+b-2) + 7*a.choose 4 + (if a = 4 ∧ b = 6 then 1 else 0)) := by
  decide +kernel

theorem split_row (hn : threshold ≤ N) (hp : p ∈ V20.survivors N) :
    pairAt N p + (if p ∈ wing N Y then (1:ℝ) else 0) + crossAt N p / 6 +
      3 * (if p ∈ emptyStart N then (Anchor90.excess N p:ℝ) else 0) ≤
      ((start N p).card:ℝ) + 3 * Anchor90.excess N p + 7 * ((start N p).card.choose 4:ℝ) +
      (if p ∈ critical N then (1:ℝ) else 0) + (if p ∈ tailT N then (1:ℝ) else 0) := by
  have hi : p ∈ tailT N ↔ p ∈ wing N Y ∧ (start N p).card = 0 := mem_filter
  have hc : p ∈ critical N ↔ (start N p).card = 4 ∧ more N p = 6 := by
    simp only [critical,mem_filter,hp,true_and]
  by_cases hz : (start N p).card = 0
  · rw [ite_eq_left (show p ∈ emptyStart N from mem_filter.mpr ⟨hp,hz⟩)]
    simp [pairAt,crossAt,B90N08.units,hi,hz,hc,add_comm]
  rw [ite_eq_right (show p ∉ emptyStart N from fun h => hz (mem_filter.mp h).2),mul_zero,add_zero]
  obtain ⟨h1,h2⟩ := Article169.Anchor90.occupancy hn hp
  have hb := B90N08.budget hp
  have ht := pack _ (mem_range.mpr (by omega)) _ (mem_range.mpr (by omega)) hb
  have hr : 6*(2*(start N p).card.choose 2 + (start N p).card * more N p +
      (if p ∈ wing N Y then 1 else 0)) + B90N08.units (start N p).card (more N p) ≤
      6*((start N p).card + 3 * Anchor90.excess N p + 7 * (start N p).card.choose 4 +
      (if p ∈ critical N then 1 else 0)) := by
    have hw : p ∈ wing N Y → marksAt N p Y = 1 := fun h => (mem_filter.mp h).2
    simp only [hc]
    unfold Anchor90.excess
    by_cases hW : p ∈ wing N Y
    · have hx := hw hW
      rw [ite_eq_left hW]
      split_ifs at ht ⊢ <;> omega
    rw [ite_eq_right hW]
    split_ifs at ht ⊢ <;> omega
  have hr' := (Nat.cast_le (α:=ℝ)).mpr hr
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,apply_ite Nat.cast,
    Nat.cast_one,Nat.cast_zero] at hr'
  rw [ite_eq_right (show p ∉ tailT N from fun h => hz (hi.mp h).2),add_zero]
  unfold pairAt crossAt
  linarith only [hr']

theorem joint (hn : threshold ≤ N) :
    A90N08.pairs N + ((wing N Y).card:ℝ) + cross N / 6 + 3 * returned N ≤
      J12a.bandCount N 0 + 3 * saved N Y + 7 * Quartic70.fourth N +
      (critical N).card + (tailT N).card := by
  have h := sum_le_sum fun p hp => split_row hn hp
  have hs : wing N Y ⊆ V20.survivors N :=
    (filter_subset _ _).trans ((filter_subset _ _).trans inter_subset_left)
  have hs' : tailT N ⊆ V20.survivors N := (filter_subset _ _).trans hs
  have hb : emptyStart N ⊆ V20.survivors N := filter_subset _ _
  have hc : critical N ⊆ V20.survivors N := filter_subset _ _
  simp only [sum_add_distrib,← sum_div,← mul_sum,sum_boole,← sum_filter,filter_mem_eq_inter,
    inter_eq_right.mpr hs,inter_eq_right.mpr hs',inter_eq_right.mpr hb,
    inter_eq_right.mpr hc,← pair_eq,BM13.count] at h
  exact h

theorem joint_count (hn : threshold ≤ N) (he : Even N) :
    0.7644477318824710903 * H N + 2/3 * A78N17.plus00 N +
      ((marked N).card + returned N) / 2 + 3.3815567756723429 * (H N / log N) <
      ((cleanTwo N).card:ℝ) := by
  linarith only [charged hn,Clip90.split N Y,joint hn,critical_cap hn he,
    B90N06.joint hn he,B90N08.cross_lower hn he,B90N06.net hn he,
    Fine91.wing_cap hn he,Fine91.core_cap hn he,Best91.tail_bound hn he,
    (B89N19.moments hn he).2,P13.hpos (above hn)]

theorem chen (hn : threshold ≤ N) (he : Even N) :
    0.7644477318824710903 * H N < (D12 N:ℝ) := by
  have hd : (cleanTwo N).card ≤ D12 N := card_le_card fun p hp =>
    mem_filter.mpr ⟨sub_primes N hp,(mem_filter.mp hp).2⟩
  linarith only [joint_count hn he,A78N17.plus_nonneg N,returned_nn N,
    Nat.cast_nonneg (α:=ℝ) (marked N).card,Nat.cast_le (α:=ℝ) |>.mpr hd,
    div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)]

#print axioms critical_cap
#print axioms joint
#print axioms joint_count
#print axioms chen

theorem log_cut :
    log ((1-0.47612927644600970503791)/0.47612927644600970503791) ≤ 0.095555536578058675467 := by
  have h := Real.sum_range_sub_log_div_le (x := 1-2*0.47612927644600970503791) (by norm_num) 12
  norm_num [sum_range_succ] at h ⊢
  linarith only [(abs_le.mp h).2]

theorem count (hn : threshold ≤ N) (he : Even N) :
    0.00000343925800168 * H N < (D 0.908867884839798 N:ℝ) := by
  have h := chen hn he
  rw [P01.split 0.908867884839798, Nat.cast_add] at h
  have h' := A90N09.bad_with_refund hn he (b:=0.908867884839798) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) log_cut
  linarith only [h,h',A90N09.refund_nn hn 0.47612927644600970503791,P13.hpos (above hn)]

theorem one_plus_1p908867884839798 (N : ℕ) (he : Even N)
    (hn : GoldbachBelowTwo.E 7 14000 ≤ N) : GoldbachBelowTwo.LiLiu 0.908867884839798 N := by
  rw [← Nero.e] at hn
  exact Chen89.standard hn (by norm_num) (count hn he)

#print axioms count
#print axioms one_plus_1p908867884839798

open A90N07 (State score initial step Good lo)
def magnitude (n k : ℕ) : ℤ :=
  if 10 ≤ n ∧ k ≤ 4 then 9775517257 else 2216184983

/-- Sorted continuation, retaining the multiplicity of band 2.
The search starts at 2 because this part uses the ordinary rough pool. -/
def verify : ℕ → ℕ → ℕ → ℕ → ℕ → State → Bool
  | 0,_,_,_,_,_ => true
  | d+1,a,l,n,k,f =>
    (if 9 ≤ n then decide (f 0 [] ≤ -magnitude n k) else true) &&
    (if l + lo a < 1000 ∧ n < 11 then
       verify d a (l+lo a) (n+1) (k + if a = 2 then 1 else 0) (step a f) &&
       verify d (a+1) l n k f
     else true)

theorem checked : verify 23 2 0 0 0 initial = true := by decide +kernel

theorem sound {d a l n k : ℕ} {f : State} {w : List ℕ}
    (hc : verify d a l n k f = true) (hf : Good f)
    (hb : ∀ i ∈ w, a ≤ i ∧ i < 13)
    (hs : w.Pairwise (· ≤ ·)) (hd : w.length + 13 ≤ d + a) (ha : a ≤ 12)
    (hl : l + (w.map lo).sum < 1000)
    (hn : 9 ≤ n + w.length) (hu : n + w.length ≤ 11) :
    score f w ≤ -magnitude (n+w.length) (k+w.count 2) := by
  induction d generalizing a l n k f w with
  | zero => omega
  | succ d ih =>
    rw [verify,Bool.and_eq_true] at hc
    obtain ⟨h0,hc⟩ := hc
    cases w with
    | nil =>
      simp only [List.length_nil,add_zero] at hn
      rw [ite_eq_left hn] at h0
      simpa only [A90N07.score_nil,List.length_nil,List.count_nil,add_zero]
        using of_decide_eq_true h0
    | cons b v =>
      obtain ⟨hab,hb'⟩ := hb b (by simp)
      have hm := A90N07.lower_mono a (mem_range.mpr (by omega)) b (mem_range.mpr hb') hab
      rw [List.map_cons,List.sum_cons] at hl
      rw [List.length_cons] at hd hn hu
      rw [ite_eq_left (show l + lo a < 1000 ∧ n < 11 by omega),Bool.and_eq_true] at hc
      rcases hab.eq_or_lt with he | he
      · subst b
        simp only [A90N07.score_cons hf,List.length_cons,List.count_cons,beq_iff_eq]
        rw [show n + (v.length + 1) = n+1+v.length by omega,
          show k + (v.count 2 + if a = 2 then 1 else 0) =
            k + (if a = 2 then 1 else 0) + v.count 2 by omega]
        exact ih hc.1 (A90N07.step_good hf a) (fun i h => hb i (List.mem_cons_of_mem _ h))
          (List.pairwise_cons.mp hs).2 (by omega) ha (by omega) (by omega) (by omega)
      refine ih hc.2 hf ?_ hs (by simp only [List.length_cons]; omega) (by omega)
        (by simpa only [List.map_cons,List.sum_cons] using hl)
        (by simpa only [List.length_cons] using hn) (by simpa only [List.length_cons] using hu)
      intro i h
      have hi' : b ≤ i := by
        rcases List.mem_cons.mp h with heq|hh
        · exact heq.symm.le
        exact (List.pairwise_cons.mp hs).1 _ hh
      exact ⟨he.trans_le hi',(hb i h).2⟩

theorem high_words (hn : threshold ≤ N) (hp : p ∈ Base57.clean N)
    (h9 : 9 ≤ (N-p).primeFactorsList.length) :
    units (tags N (N-p)) ≤ -magnitude (N-p).primeFactorsList.length ((tags N (N-p)).count 2) := by
  have hk := clean_kept hn hp
  have hv := (mem_inter.mp hp).1
  have hu := B90N07.size_limit hn hv
  have hl : (tags N (N-p)).length = (N-p).primeFactorsList.length := by simp [tags]
  have hb : ∀ i ∈ tags N (N-p), 2 ≤ i ∧ i < 13 := by
    intro i h
    refine ⟨?_,A90N07.tag_range _ _ _ h⟩
    rw [tags,List.mem_insertionSort] at h
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp h
    have hf : q ∈ (N-p).primeFactors := by
      rw [← Nat.toFinset_factors,List.mem_toFinset]
      exact hq
    have hlo : 100/1149 ≤ size N q := (mem_filter.mp hv).2.2 q hf
    have hhi := (A90N07.band hk hq).2
    by_contra! hh
    have h78 : hi (C89N08.label N q) ≤ 78 :=
      (show ∀ i ∈ range 2, hi i ≤ 78 by decide +kernel) _ (mem_range.mpr hh)
    have hx : (hi (C89N08.label N q) : ℝ) ≤ 78 := by exact_mod_cast h78
    linarith only [hx,hhi,hlo]
  have h := sound checked A90N07.good_initial hb (List.pairwise_insertionSort _ _)
    (by omega) (by decide) (by simpa using (A90N07.window hk).1) (by omega) (by omega)
  rw [A90N07.score_eq _ (by omega),hl,zero_add,zero_add] at h
  exact h

#print axioms high_words

open A90N07 (credit creditAt rebate)

/-- Distinct prime positions in band 2 must already be anchor positions. -/
theorem band_two (hn : threshold ≤ N) (hp : p ∈ Base57.clean N) :
    (tags N (N-p)).count 2 ≤ (start N p).card := by
  obtain ⟨hv,hc⟩ := mem_inter.mp hp
  obtain ⟨hp0,hr⟩ := mem_filter.mp hv
  have hk := clean_kept hn hp
  have hsq := (Exceptions.conditions hc hr).2.2.2.2
  have hnd := (Nat.squarefree_iff_nodup_primeFactorsList (zero_lt_one.trans hk.1).ne').mp hsq
  let f := fun q => C89N08.label N q == 2
  have he : (tags N (N-p)).count 2 = ((N-p).primeFactorsList.filter f).length := by
    rw [tags,(List.perm_insertionSort _ _).count_eq]
    generalize (N-p).primeFactorsList = w
    induction w with
    | nil => rfl
    | cons a w ih =>
      simp only [List.map_cons,List.count_cons,List.filter_cons,ih]
      unfold f
      split <;> simp
  rw [he,← List.toFinset_card_of_nodup (hnd.filter f),List.toFinset_filter,
    Nat.toFinset_factors,start,← J12a.band_hits (by decide : 0 < 16) hp0 hr]
  refine card_le_card fun q hq => ?_
  obtain ⟨hf,heq⟩ := mem_filter.mp hq
  have hq' : q ∈ (N-p).primeFactorsList := by
    rwa [← Nat.toFinset_factors,List.mem_toFinset] at hf
  have hh := (A90N07.band hk hq').2
  have he' : C89N08.label N q = 2 := beq_iff_eq.mp heq
  rw [he',show hi 2 = 100 by decide,Nat.cast_ofNat] at hh
  refine mem_filter.mpr ⟨hf,?_⟩
  by_contra hne
  have hu := (V18.le_level_iff (N:=N) (q:=q) (j:=1) (by decide) (by decide)).mp
    (Nat.one_le_iff_ne_zero.mpr hne)
  change (((21/200:ℚ):ℝ)) ≤ size N q at hu
  norm_num at hu
  linarith only [hu,hh]

def deep (N : ℕ) := (Base57.clean N).filter fun p => 9 ≤ (N-p).primeFactorsList.length
def overlap (N : ℕ) := critical N ∩ Base57.clean N

theorem overlap_length (hn : threshold ≤ N) (hp : p ∈ overlap N) :
    10 ≤ (N-p).primeFactorsList.length := by
  obtain ⟨hh,hc⟩ := mem_inter.mp hp
  obtain ⟨hv,ha,hb⟩ := mem_filter.mp hh
  have h := (Article169.Anchor90.occupancy hn hv).1.trans (B90N07.marks_le hv _)
  omega

theorem row_recovered (hn : threshold ≤ N) (p : ℕ) :
    creditAt N (N-p) + (if p ∈ deep N then 2.2161847 else 0) +
      (if p ∈ overlap N then 7.559332 else 0) ≤ max (-C89N08.value N (N-p)) 0 := by
  by_cases hd : p ∈ deep N
  · obtain ⟨hp,h9⟩ := mem_filter.mp hd
    have hk := clean_kept hn hp
    have hs := high_words hn hp h9
    have hl := B90N07.size_limit hn (mem_inter.mp hp).1
    have hr : rebate (N-p).primeFactorsList.length ≤ 278 :=
      (show ∀ i ∈ range 12, rebate i ≤ 278 by decide +kernel) _ (mem_range.mpr (by omega))
    have hrr : (rebate (N-p).primeFactorsList.length : ℝ) ≤ 278 := by exact_mod_cast hr
    rw [creditAt,ite_eq_left ⟨hk,show 4 ≤ (N-p).primeFactorsList.length by omega⟩,
      ite_eq_left hd,C89N08.value,ite_eq_left hk]
    refine le_max_of_le_left ?_
    split
    · rename_i h
      have ht := overlap_length hn h
      have hx := (band_two hn hp).trans_eq (mem_filter.mp (mem_inter.mp h).1).2.1
      rw [magnitude,ite_eq_left ⟨ht,hx⟩] at hs
      have hs' : (units (tags N (N-p)):ℝ) ≤ -9775517257 := by exact_mod_cast hs
      linarith only [hrr,hs']
    have hh : units (tags N (N-p)) ≤ -2216184983 := by
      unfold magnitude at hs
      split at hs <;> omega
    have hs' : (units (tags N (N-p)):ℝ) ≤ -2216184983 := by exact_mod_cast hh
    linarith only [hrr,hs']
  have hno : p ∉ overlap N := fun h => hd (mem_filter.mpr
    ⟨(mem_inter.mp h).2,le_trans (by decide : 9 ≤ 10) (overlap_length hn h)⟩)
  rw [ite_eq_right hd,ite_eq_right hno,add_zero,add_zero]
  unfold creditAt
  split
  · rename_i h
    have ht := A90N07.long_bound h.1 h.2
    rw [neg_div] at ht
    exact le_max_of_le_left (by linarith only [ht])
  exact le_max_right _ _

theorem collection (hn : threshold ≤ N) :
    credit N + 2.2161847 * (deep N).card + 7.559332 * (overlap N).card ≤ recovery N := by
  have hs : Base57.clean N ⊆ primes N := fun _ hp => (mem_sdiff.mp (mem_inter.mp hp).2).1
  have hd : deep N ⊆ primes N := (filter_subset _ _).trans hs
  have ho : overlap N ⊆ primes N := inter_subset_right.trans hs
  have h := sum_le_sum (s:=primes N) fun p _ => row_recovered hn p
  rw [sum_add_distrib,sum_add_distrib,← sum_filter,← sum_filter,
    filter_mem_eq_inter,filter_mem_eq_inter,inter_eq_right.mpr hd,inter_eq_right.mpr ho,
    sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul] at h
  unfold credit recovery signed
  linarith only [h]

#print axioms band_two
#print axioms collection

theorem overlap_price (hn : threshold ≤ N) :
    (credit N + 9.7755167 * (critical N).card) ≤ recovery N + 10 * (H N / 10^107) := by
  have hs : overlap N ⊆ deep N := fun _ h =>
    mem_filter.mpr ⟨(mem_inter.mp h).2,le_trans (by decide : 9 ≤ 10) (overlap_length hn h)⟩
  have ht : critical N ⊆ overlap N ∪ Exceptions.removed N := by
    intro p hp
    by_cases hr : p ∈ Exceptions.removed N
    · exact mem_union_right _ hr
    have hv := (mem_filter.mp hp).1
    have hpr : p ∈ primes N := (mem_filter.mp (mem_filter.mp hv).1).1
    exact mem_union_left _ (mem_inter.mpr ⟨hp,mem_inter.mpr ⟨hv,mem_sdiff.mpr ⟨hpr,hr⟩⟩⟩)
  have hu := Nat.cast_le (α:=ℝ) |>.mpr ((card_le_card ht).trans (card_union_le _ _))
  rw [Nat.cast_add] at hu
  linarith only [collection hn,Nat.cast_le (α:=ℝ) |>.mpr (card_le_card hs),hu,
    Exceptions.removed_card hn,P13.hpos (above hn)]

theorem switch (hn : threshold ≤ N) (he : Even N) :
    1.014141592608 * H N + recovery N ≤ (D12 N:ℝ) + linearLoss N := by
  unfold linearLoss C89N08.mainRate
  linarith only [B90N07.exact_transfer N,B90N15.triples_bound hn he]

theorem trade (hn : threshold ≤ N) (he : Even N) :
    0.76459342406706733613 * H N + 2/3 * A78N17.plus00 N +
      ((marked N).card + returned N) / 2 <
      (D12 N:ℝ) + (critical N).card / 6 := by
  have hd : (cleanTwo N).card ≤ D12 N := card_le_card fun p hp =>
    mem_filter.mpr ⟨sub_primes N hp,(mem_filter.mp hp).2⟩
  linarith only [charged hn,Clip90.split N Y,joint hn,B90N06.joint_lower hn he,
    B90N08.cross_lower hn he,B90N06.net hn he,Fine91.wing_cap hn he,Fine91.core_cap hn he,
    Best91.tail_bound hn he,(B89N19.moments hn he).2,P13.hpos (above hn),
    Nat.cast_le (α:=ℝ) |>.mpr hd]

/-- The same exceptional family is a cost in the fourth moment and a
guaranteed negative weight in the switched sum. Its cardinality cancels. -/
theorem coupled (hn : threshold ≤ N) (he : Even N) :
    45.360560188497905495 * H N + 116/3 * A78N17.plus00 N +
      29 * ((marked N).card + returned N) + credit N <
      59 * (D12 N:ℝ) + linearLoss N := by
  linarith only [overlap_price hn,switch hn he,trade hn he,P13.hpos (above hn),
    Nat.cast_nonneg (α:=ℝ) (critical N).card]

theorem net_floor (hn : threshold ≤ N) (he : Even N) :
    0.31938448274617659 * H N + 0.2785317813333333 * A78N17.plus00 N +
    0.208898836 * returned N + 0.37330349 * (upper N).card + outside N < net N := by
  have hc : ((upper N).card:ℝ) + (marked N).card = (cleanTwo N).card := by
    exact_mod_cast card_sdiff_add_card_eq_card (show marked N ⊆ cleanTwo N from filter_subset _ _)
  linarith only [joint_count hn he,hc,mass hn,P13.hpos (above hn),A78N17.plus_nonneg N,
    div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)]

#print axioms switch
#print axioms coupled
#print axioms net_floor

open A90N09.Coupled (pairWave)

/-- All polynomial layers, including the exceptional moduli with smaller
sieve radius, are assessed at the actual arithmetic progression floor. -/
def applied (N : ℕ) := C89N08.mainRate * H N - B90N02.floor N

theorem ap (hn : threshold ≤ N) (he : Even N) :
    linearLoss N ≤ applied N + 0.000000000009581 * H N := by
  unfold applied
  linarith only [B90N02.loss_bound hn he]

theorem wave_paid (hn : threshold ≤ N) (he : Even N) :
    (D12 N:ℝ) + B90N01.rebate N / 8 ≤
      (D b170 N:ℝ) + 0.713355602171342326 * H N + pairWave N 4 / 8 := by
  rw [P01.split b170,Nat.cast_add]
  linarith only [B90N01.paid hn he]

theorem ap_deep (hn : threshold ≤ N) (he : Even N) :
    0.300785990427076674 * H N + credit N + 2.2161847 * (deep N).card +
      7.559332 * (overlap N).card + B90N01.rebate N / 8 ≤
      (D b170 N:ℝ) + pairWave N 4 / 8 + applied N := by
  linarith only [ap hn he,switch hn he,wave_paid hn he,collection hn]

theorem wave_cut (hn : threshold ≤ N) (he : Even N) :
    0.4087095236250301144 * H N + 16/3 * A78N17.plus00 N +
      4 * ((marked N).card + returned N) + B90N01.rebate N <
    pairWave N 4 + 8 * ((D b170 N:ℝ) - 0.000003439258 * H N) := by
  have hd : (cleanTwo N).card ≤ D12 N := card_le_card fun p hp =>
    mem_filter.mpr ⟨sub_primes N hp,(mem_filter.mp hp).2⟩
  linarith only [joint_count hn he,wave_paid hn he,Nat.cast_le (α:=ℝ) |>.mpr hd,
    div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)]

/-- Both simultaneous tests apply to the same integer. -/
theorem obstruction (hn : threshold ≤ N) (he : Even N)
    (hd : (D b170 N:ℝ) ≤ (3439258:ℝ)/10^12 * H N) :
    0.4087095236250301144 * H N + 16/3 * A78N17.plus00 N +
      4 * ((marked N).card + returned N) + B90N01.rebate N < pairWave N 4 ∧
    0.300782551169076674 * H N + credit N + 2.2161847 * (deep N).card +
      7.559332 * (overlap N).card + B90N01.rebate N / 8 ≤ pairWave N 4 / 8 + applied N := by
  exact ⟨by linarith only [wave_cut hn he,hd], 
    by linarith only [ap_deep hn he,hd]⟩

#print axioms ap_deep
#print axioms wave_cut
#print axioms obstruction

end Article169.A92N07
