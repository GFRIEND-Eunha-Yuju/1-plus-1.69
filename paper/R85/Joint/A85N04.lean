import Close84
import A81N14

/-! Keep the exact excess over the mixed moment certificate.  In particular
the anchor with one late label has no positive ledger bill, but the paired
entry can still pay back the signed lower estimate. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 90000000
open scoped Classical
namespace Article169.A85N04
open Finset Real Sift Charge55
open private Article169.BE09.part from Route56.E09
variable {N p j : ℕ}

def delta (s : List ℕ) : ℤ :=
  BP16.credit s - (A81N17.gain (Duo55.hits s) (s.count 0) (s.count 1) (s.count 2) +
    Article169.BE09.part A81N17.hold 2 s)

def reward (N p : ℕ) : ℝ := (delta (V20.low N (N-p)) : ℝ) / 10^7

def surplus (N : ℕ) : ℝ := ∑ p ∈ V20.survivors N, reward N p

theorem reward_nonneg (hp : p ∈ V20.survivors N) : 0 ≤ reward N p :=
  div_nonneg (by exact_mod_cast (show 0 ≤ delta (V20.low N (N-p)) from sub_nonneg.mpr (A81N17.point hp))) (by norm_num)

theorem surplus_nonneg (N : ℕ) : 0 ≤ surplus N :=
  sum_nonneg fun _ hp => reward_nonneg hp

def tip (i : ℕ) : ℤ :=
  ([55471698,46415094,38490566,30566038,0] : List ℤ).getD (i-11) 0

private theorem pair_check : ∀ i ∈ Ico 11 16, Tables.units [0,i] ≤ 0 ∧
    delta [0,i] = tip i ∧ (i < 15 → 30566038 ≤ tip i) := by decide +kernel

private theorem singleton_check : Tables.units [0] = 31698113 ∧ delta [0] = 0 := by
  decide +kernel

section Moments
open A81N17 (reserve)
open private Article169.A81N17.reserve_eq from A81N17
open BQ16

open Fine66

/-- Transpose the survivor bound without replacing any prime sum by an average. -/
theorem moments (hn : threshold ≤ N) :
    15.746882 * (∑ p ∈ V20.survivors N, ((Anchor57.start N p).card.choose 2 : ℝ)) +
      15.8540880 * cross N 0 1 + 15.5507861 * cross N 0 2 +
      20.7169813 * diag N 1 + 9.8490564 * cross N 1 2 + 9.4572329 * diag N 2 -
      5.3881809 * (∑ p ∈ V20.survivors N, ((Duo55.hits (V20.low N (N-p))).choose 3 : ℝ)) -
      4.2311713 * BQ14.sideTriples N - 7.2686639 * Base58.triples N -
      5.5865213 * tri N 0 1 - 12.2101089 * tri N 1 0 -
      9.5248323 * cube N 1 - 2.1924568 * tri N 1 2 -
      7.4314713 * tri N 2 0 - 4.2627348 * tri N 2 1 + reserve N - 5.3207547 * Third58.refund N + surplus N ≤ BP16.refund N := by
  rw [Article169.A81N17.reserve_eq N]
  simp only [BQ16.diag,BQ16.cross,Base58.triples,Third58.refund,tri,cube,BQ14.sideTriples,BP16.refund,surplus,mul_sum,← sum_add_distrib,← sum_sub_distrib]
  refine sum_le_sum fun p hp ↦ ?_
  simp only [Base60.b, Base60.h, Base60.a, countAt,BN01.card hn hp, BN01.band_card hp (by decide : 0 < 16),
    BN01.band_card hp (by decide : 1 < 16),
    BN01.band_card hp (by decide : 2 < 16)]

  unfold reward delta A81N17.gain
  push_cast
  exact le_of_eq (by ring)

end Moments

section Pricing
variable {L : Finset ℕ} {Y : ℝ}
open Filter Real
open A78N17 (price00 plus00 plus_nonneg)
open private Article169.Next75A17.fee from Next75A17

open private Article169.Next75A17.base Article169.Next75A17.base_id Article169.Next75A17.full
  Article169.Next75A17.together from Next75A17
open private Article169.A77N17.new01 Article169.A77N17.new02
  Article169.A77N17.new11 Article169.A77N17.new12 Article169.A77N17.new22 from A77N17
open Next75A17 (pairErr tripleErr pureErr cap)
open B76N17 (singleErr)
set_option maxHeartbeats 70000000
open private Article169.Side75A17.side_explicit_local Article169.Side75A17.tri01_local
  Article169.Side75A17.tri10_local Article169.Side75A17.cube1_local Article169.Side75A17.tri12_local
  Article169.Side75A17.tri20_local Article169.Side75A17.tri21_local from Side75A17

open A79N17 (singleCredit singleCredit_nonneg single_price)

open A80N17 (wideErr)
open A81N17 (pairCredit splitSaving)
open private Article169.A81N17.reserve_price Article169.A81N17.local_loss from A81N17
private theorem sharedC (hM : Bias79.Model N L Y) (hn : threshold ≤ N) (he : Even N) :
    12.572047118773448060126400000 * Article169.Next75A17.base N +
      (12.559363152919924565162247312 / 3) * (T09.X N * Q11.density (small N ordinary)) +
      singleCredit N + pairCredit N +
      5.3881809 * A78N06.tripleSlack N + 20.8522542 * plus00 N + 18 * Bias79.hard N (modulus L) Y - 0.00000234 * H N - 14.8301887 * singleErr N +
      12.5894186 * (Next75A17.cap N - Base58.triples N) + 12.2101089 * pureErr N -
      18.00000000000018 * Bias79.error N (modulus L) Y - 10.8679245 * wideErr N - 17.5982898 * tripleErr N ≤ Budget64.S N - surplus N := by
  have h00 : 0.01651472386280223624 * (T09.X N * Q11.density (small N ordinary)) + 2 * plus00 N -
      Article169.Next75A17.fee N 0 ≤ ∑ p ∈ V20.survivors N, ((Anchor57.start N p).card.choose 2 : ℝ) :=
    price00 hn he
  unfold Next75A17.cap Budget64.S pairCredit A78N06.tripleSlack
  rw [← BP16.ledger hn, R64A01.price hn]
  linarith only [moments hn, Article169.A81N17.reserve_price hn he, h00,
    Article169.A77N17.new01 hn he, Article169.A77N17.new02 hn he,
    Article169.A77N17.new11 hn he, Article169.A77N17.new12 hn he, Article169.A77N17.new22 hn he,
    Article169.Side75A17.side_explicit_local hn he, Article169.Side75A17.tri01_local hn he, Article169.Side75A17.tri10_local hn he,
    Article169.Side75A17.cube1_local hn he, Article169.Side75A17.tri12_local hn he, Article169.Side75A17.tri20_local hn he, Article169.Side75A17.tri21_local hn he,
    Pooled79.root_lower hM hn he, single_price hn he, Article169.Next75A17.full hn he,
    Article169.A81N17.local_loss N]

/-- The separate charges expose both actual errors and the pure-triple credit. -/
private theorem directionalC (hM : Bias79.Model N L Y) (hn : threshold ≤ N) (he : Even N) :
    66.587100635527746096 * (H N + 0.999999999999 * (H N / log N)) +
      singleCredit N + pairCredit N +
      5.3881809 * A78N06.tripleSlack N + 20.8522542 * plus00 N + 18 * Bias79.hard N (modulus L) Y - 0.00000234 * H N - 14.8301887 * singleErr N +
      12.5894186 * (Next75A17.cap N - Base58.triples N) + 12.2101089 * pureErr N -
      18.00000000000018 * Bias79.error N (modulus L) Y - 10.8679245 * wideErr N - 17.5982898 * tripleErr N ≤ Budget64.S N - surplus N := by
  have h := sharedC hM hn he
  have hid := Article169.Next75A17.base_id N
  linarith only [h, hid, R71A08.base_tight hn he, P13.hpos (above hn),
    div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)]


private theorem sharedR (hn : threshold ≤ N) (he : Even N) :
    12.572047118773448060126400000 * Article169.Next75A17.base N +
      (12.559363152919924565162247312 / 3) * (T09.X N * Q11.density (small N ordinary)) +
      singleCredit N + pairCredit N +
      5.3881809 * A78N06.tripleSlack N + 20.8522542 * plus00 N + 18.00000000000018 * R70A12.markedErr N - 14.8301887 * singleErr N +
      12.5894186 * (Next75A17.cap N - Base58.triples N) + 12.2101089 * pureErr N -
      18.00000000000018 * totalErr N - 10.8679245 * wideErr N - 17.5982898 * tripleErr N ≤ Budget64.S N - surplus N := by
  have h00 : 0.01651472386280223624 * (T09.X N * Q11.density (small N ordinary)) + 2 * plus00 N -
      Article169.Next75A17.fee N 0 ≤ ∑ p ∈ V20.survivors N, ((Anchor57.start N p).card.choose 2 : ℝ) :=
    price00 hn he
  unfold Next75A17.cap Budget64.S pairCredit A78N06.tripleSlack
  rw [← BP16.ledger hn, R64A01.price hn]
  linarith only [moments hn, Article169.A81N17.reserve_price hn he, h00,
    Article169.A77N17.new01 hn he, Article169.A77N17.new02 hn he,
    Article169.A77N17.new11 hn he, Article169.A77N17.new12 hn he, Article169.A77N17.new22 hn he,
    Article169.Side75A17.side_explicit_local hn he, Article169.Side75A17.tri01_local hn he, Article169.Side75A17.tri10_local hn he,
    Article169.Side75A17.cube1_local hn he, Article169.Side75A17.tri12_local hn he, Article169.Side75A17.tri20_local hn he, Article169.Side75A17.tri21_local hn he,
    A80N16.root_unmarked hn he, single_price hn he, Article169.Next75A17.full hn he,
    Article169.A81N17.local_loss N]

/-- The separate charges expose both actual errors and the pure-triple credit. -/
private theorem directional (hn : threshold ≤ N) (he : Even N) :
    66.587100635527746096 * (H N + 0.999999999999 * (H N / log N)) +
      singleCredit N + pairCredit N +
      5.3881809 * A78N06.tripleSlack N + 20.8522542 * plus00 N + 18.00000000000018 * R70A12.markedErr N - 14.8301887 * singleErr N +
      12.5894186 * (Next75A17.cap N - Base58.triples N) + 12.2101089 * pureErr N -
      18.00000000000018 * totalErr N - 10.8679245 * wideErr N - 17.5982898 * tripleErr N ≤ Budget64.S N - surplus N := by
  have h := sharedR hn he
  have hid := Article169.Next75A17.base_id N
  linarith only [h, hid, R71A08.base_tight hn he, P13.hpos (above hn),
    div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)]

/-- The signed 190-row lower bound with the enlarged pair support. -/
private theorem sieve_signed (hn : threshold ≤ N) (he : Even N) :
    66.587100635527746096 * (H N + 0.999999999999 * (H N / Real.log N)) +
      singleCredit N + pairCredit N +
      5.3881809 * A78N06.tripleSlack N + 20.8522542 * plus00 N + splitSaving N +
      7.1096750 * wideErr N + 3.1474108 * singleErr N +
      17.977599500000179775995 * A77N10.windowErr N -
      18.00000000000018 * totalErr N + 0.022400500000000224005 * R70A12.markedErr N ≤
      Budget64.S N - surplus N := by
  unfold splitSaving
  linarith only [directional hn he,A80N17.joint_error hn he,A77N10.partition N]


open Sieve84 (main saved)
private theorem corrected (hM : Bias79.Model N L Y) (hn : threshold ≤ N) (he : Even N) :
    66.587100635527746096 * (H N + 0.999999999999 * (H N / log N)) +
      saved N + 0.022400499999820224005 * Bias79.hard N (modulus L) Y -
      0.000032722143155 * H N -
      18.00000000000018 * Bias79.error N (modulus L) Y ≤ Budget64.S N - surplus N := by
  unfold saved splitSaving
  linarith only [Mixed84.joint_error hM hn he, directionalC hM hn he]

private theorem regular (hn : threshold ≤ N) (he : Even N) :
    66.587100635527746096 * (H N + 0.999999999999 * (H N / log N)) +
      saved N - 18.00000000000018 * totalErr N ≤ Budget64.S N - surplus N := by
  have hf : 0 ≤ R70A12.markedErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  unfold saved
  linarith only [sieve_signed hn he, A77N10.window_nonneg N,hf]

private theorem paid (hn : threshold ≤ N) (he : Even N) {d : ℕ}
    (hd : Squarefree d) (hy : |Y| ≤ T09.X N) (hx : 10^20 ≤ d)
    (hb : Bias79.error N d Y ≤ 0.000186 * H N) : main N < Budget64.S N - surplus N := by
  have hp := P13.hpos (above hn)
  have hh := div_nonneg hp.le (Real.log_natCast_nonneg N)
  unfold main
  by_cases hs : d.primeFactors ⊆ small N ordinary
  · have hq : modulus d.primeFactors = d := Nat.prod_primeFactors_of_squarefree hd
    have hM : Bias79.Model N d.primeFactors Y := ⟨hs,by rwa [hq],hy⟩
    have hu := corrected hM hn he
    rw [hq] at hu
    have hk : 0 ≤ Bias79.hard N d Y := sum_nonneg fun _ _ => abs_nonneg _
    linarith only [hp,hh,hb,hk,hu]
  linarith only [hp,hh,hb,regular hn he,Conductor79.outside hn he hs Y]

theorem signed (hn : threshold ≤ N) (he : Even N) : main N < Budget64.S N - surplus N := by
  by_cases h : ∃ p z, Page81.Candidate N p z
  · obtain ⟨p,z,hc⟩ := h
    obtain ⟨Y,hy,hb⟩ := Floor82.corrected hn he hc
    have hd := (A80N05.active_real he (mem_filter.mp (mem_filter.mp hc.1).1).1
      (mem_filter.mp hc.1).2).1
    have hx : 10^20 ≤ p.1 := le_trans (by norm_num : (10:ℕ)^20 ≤ 10^100) (Page81.large hn hc)
    exact paid hn he hd hy hx hb
  have hp := P13.hpos (above hn)
  unfold main
  linarith only [hp,div_nonneg hp.le (Real.log_natCast_nonneg N),regular hn he,
    Floor82.plain_error hn he (.inl ⟨h,rfl⟩)]


end Pricing

theorem margin (hn : threshold ≤ N) (he : Even N) :
    Close84.limit N + surplus N < Close83.rowBill N +
      18 * ((D b170 N:ℝ) - (3439258:ℝ)/10^12 * H N) := by
  have h := signed hn he
  unfold Close84.limit Close83.rowBill
  unfold Sieve84.main at h
  linarith only [h,Ledger77.account hn]


section Rough
open Base59 Anchor57
open private Article169.A81N14.single_card from A81N14

private theorem is_single (hp : p ∈ A81N14.rough N) : p ∈ single N :=
  (mem_filter.mp (mem_filter.mp hp).1).1

theorem rough_survivor (hp : p ∈ A81N14.rough N) : p ∈ V20.survivors N :=
  (mem_inter.mp (mem_filter.mp (is_single hp)).1).1

theorem rough_live (hp : p ∈ A81N14.rough N) : p ∈ Angle.live N := by
  refine mem_filter.mpr ⟨(mem_inter.mp (mem_filter.mp (is_single hp)).1).2,
    (mem_filter.mp (rough_survivor hp)).2,?_⟩
  have hl := Article169.A81N14.single_card (is_single hp)
  have hc : 2 ≤ (rest N p).card := (mem_filter.mp (mem_filter.mp hp).1).2
  intro h
  have hu : (N-p).primeFactorsList.length ≤ 2 := by
    generalize N-p = m at h ⊢
    rcases h with hh | ⟨r,q,hr,hq,_,rfl⟩
    · simp [Nat.primeFactorsList_prime hh]
    · rw [(Nat.perm_primeFactorsList_mul hr.ne_zero hq.ne_zero).length_eq]
      simp [Nat.primeFactorsList_prime hr, Nat.primeFactorsList_prime hq]
  omega

private theorem level11 {q : ℕ} (h : 0.222 ≤ V04.size N q) :
    11 ≤ Tables.level N q := by
  have endpoints : ∀ i ∈ range 11, Tables.edges.getD (i+1) 0 ≤ (222:ℚ)/1000 := by
    decide +kernel
  unfold Tables.level
  rw [← card_range 11]
  apply card_le_card
  intro i hi
  refine mem_filter.mpr ⟨mem_range.mpr ((mem_range.mp hi).trans (by decide : 11 < 24)), ?_⟩
  have he := (Rat.cast_le (K := ℝ)).mpr (endpoints i hi)
  push_cast at he
  exact he.trans (le_trans (by norm_num) h)

theorem shape (hp : p ∈ A81N14.rough N) :
    ∃ t : List ℕ, V20.low N (N-p) = 0 :: t ∧ ∀ i ∈ t, i ∈ Ico 11 16 := by
  have hv := rough_survivor hp
  have hz : (V20.low N (N-p)).count 0 = 1 :=
    (BN01.band_card hv (by decide : 0 < 16)).symm.trans (mem_filter.mp (is_single hp)).2
  have hs : (V20.low N (N-p)).Pairwise (· ≤ ·) :=
    (List.pairwise_insertionSort (· ≤ ·) _).sublist List.filter_sublist
  have hl : ∀ i ∈ V20.low N (N-p), i ≠ 0 → i ∈ Ico 11 16 := by
    intro i hi hn
    obtain ⟨hm,hu⟩ := List.mem_filter.mp hi
    refine mem_Ico.mpr ⟨?_,of_decide_eq_true hu⟩
    rw [Tables.marks, List.mem_insertionSort] at hm
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hm
    have hd := Nat.mem_primeFactors_iff_mem_primeFactorsList.mpr (List.mem_dedup.mp hq)
    have hr : q ∈ rest N p := by
      refine mem_sdiff.mpr ⟨hd,?_⟩
      have he : start N p = (N-p).primeFactors.filter fun r ↦ Tables.level N r = 0 :=
        (J12a.band_hits (by decide) (mem_filter.mp hv).1 (mem_filter.mp hv).2).symm
      rw [he]
      exact fun h => hn (mem_filter.mp h).2
    apply level11
    by_contra! hx
    have he : A81N14.small N p = ∅ := card_eq_zero.mp (mem_filter.mp hp).2
    have hh : q ∈ A81N14.small N p := mem_filter.mpr ⟨hr,hx⟩
    rw [he] at hh
    exact notMem_empty _ hh
  generalize V20.low N (N-p) = s at hz hs hl ⊢
  cases s with
  | nil => simp at hz
  | cons i t =>
    have hi : i = 0 := by
      by_contra h
      have hm : 0 ∈ t := by
        by_contra h'
        rw [List.count_eq_zero.mpr (by simp [Ne.symm h,h'])] at hz
        contradiction
      exact h (Nat.eq_zero_of_le_zero ((List.pairwise_cons.mp hs).1 _ hm))
    subst i
    have hc : t.count 0 = 0 := by simpa [List.count_cons] using hz
    exact ⟨t,rfl,fun j hj => hl j (List.mem_cons_of_mem _ hj)
      (fun he => List.count_eq_zero.mp hc (he ▸ hj))⟩

private theorem free_pair : ∀ i ∈ range 16, ∀ j ∈ Ico 11 16,
    BE10.debitPair true [i,j] = 0 ∧ A81N17.hold [i,j] = 0 := by decide +kernel

private theorem free_sum (f : List ℕ → ℤ)
    (hf : ∀ i ∈ range 16, ∀ j ∈ Ico 11 16, f [i,j] = 0)
    (t : List ℕ) (ht : ∀ i ∈ t, i ∈ Ico 11 16) :
    (((0::t).sublistsLen 2).map f).sum = 0 := by
  apply List.sum_eq_zero
  intro v hv
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hv
  obtain ⟨hs,hl⟩ := List.mem_sublistsLen.mp hx
  have hp : (0::t).Pairwise (fun i j => i < 16 ∧ j ∈ Ico 11 16) := by
    rw [List.pairwise_cons]
    refine ⟨fun j hj => ⟨by decide,ht j hj⟩,?_⟩
    have aux (s : List ℕ) (h : ∀ i ∈ s, i ∈ Ico 11 16) :
        s.Pairwise (fun i j => i < 16 ∧ j ∈ Ico 11 16) := by
      induction s with
      | nil => simp
      | cons a s ih =>
        rw [List.pairwise_cons]
        exact ⟨fun j hj => ⟨(mem_Ico.mp (h a (by simp))).2,h j (by simp [hj])⟩,
          ih (fun i hi => h i (List.mem_cons_of_mem _ hi))⟩
    exact aux t ht
  have he := hp.sublist hs
  match x with
  | [i,j] =>
    have ha := (List.pairwise_cons.mp he).1 j (by simp)
    exact hf i (mem_range.mpr ha.1) j ha.2
  | [] | [_] | _::_::_::_ => simp at hl

private theorem cancel (t : List ℕ) (ht : ∀ i ∈ t, i ∈ Ico 11 16) :
    Tables.units (0::t) - delta (0::t) = 31698113 - (t.map Duo55.fee).sum := by
  have hc (i : ℕ) (hi : i < 3) : t.count i = 0 :=
    List.count_eq_zero.mpr fun h => by have := (mem_Ico.mp (ht i h)).1; omega
  have he : Duo55.hits (0::t) = 1 := by
    have h : t.filter (· < 3) = [] := List.filter_eq_nil_iff.mpr fun i hi e =>
      (show 3 ≤ i by have := (mem_Ico.mp (ht i hi)).1; omega).not_gt (of_decide_eq_true e)
    simp [Duo55.hits,h]
  have h0 : (0::t).count 0 = 1 := by simp [hc 0 (by decide)]
  have h1 : (0::t).count 1 = 0 := by simp [hc 1 (by decide)]
  have h2 : (0::t).count 2 = 0 := by simp [hc 2 (by decide)]
  unfold delta BP16.credit BE10.graded BE10.extra Article169.BE09.part
  rw [free_sum _ (fun i hi j hj => (free_pair i hi j hj).1) t ht,
      free_sum _ (fun i hi j hj => (free_pair i hi j hj).2) t ht,he,h0,h1,h2,
      ite_eq_left (by simp : 0 ∈ 0::t),List.map_cons,List.sum_cons,
      show Duo55.fee 0 = 148301887 by decide,show A81N17.gain 1 1 0 0 = 0 by decide]
  push_cast
  ring

theorem rough_exact (hp : p ∈ A81N14.rough N) :
    Tables.W N (N-p) - reward N p =
      (31698113 - (((V20.low N (N-p)).tail.map Duo55.fee).sum : ℝ)) / 10^7 := by
  obtain ⟨t,hs,ht⟩ := shape hp
  rw [Tables.W,ite_eq_left (mem_filter.mp (rough_survivor hp)).2,V20.units_low,reward,hs,
    ← sub_div,← Int.cast_sub,cancel t ht,List.tail_cons]
  push_cast
  rfl

/-- Two low labels: even before returning the excess, the ledger never charges
these rows. The refund is strictly positive unless the second label is 15. -/
theorem two_labels (hp : p ∈ A81N14.rough N) (hl : (V20.low N (N-p)).length = 2) :
    V17.positive N (N-p) = 0 ∧ ∃ i ∈ Ico 11 16, V20.low N (N-p) = [0,i] ∧
      reward N p = (tip i : ℝ) / 10^7 ∧ (i < 15 → 3.0566038 ≤ reward N p) := by
  obtain ⟨t,hs,ht⟩ := shape hp
  rw [hs] at hl
  match t with
  | [i] =>
    have hi := ht i (by simp)
    obtain ⟨hu,hd,hb⟩ := pair_check i hi
    have hr : reward N p = (tip i : ℝ) / 10^7 := by rw [reward,hs,hd]
    refine ⟨max_eq_right ?_,i,hi,hs,hr,fun h => ?_⟩
    · rw [Tables.W,ite_eq_left (mem_filter.mp (rough_survivor hp)).2,V20.units_low,hs]
      exact div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hu) (by norm_num)
    · rw [hr]
      have hf : (30566038:ℝ) ≤ tip i := by exact_mod_cast hb h
      linarith only [hf]
  | [] | _::_::_ => simp at hl

def lone (N : ℕ) := (A81N14.rough N).filter fun p => V20.low N (N-p) = [0]

def rebate (N p : ℕ) : ℝ :=
  ((((V20.low N (N-p)).tail.map Duo55.fee).sum : ℝ) / 10^7) -
    (if V20.low N (N-p) = [0] then 0 else 3.1698113)

private theorem fee_lower (s : List ℕ) (hs : ∀ i ∈ s, i ∈ Ico 11 16) :
    (s.length : ℤ) * 31698113 ≤ (s.map Duo55.fee).sum := by
  have h : ∀ i ∈ Ico 11 16, 31698113 ≤ Duo55.fee i := by decide +kernel
  induction s with
  | nil => simp
  | cons a s ih =>
    have ha := h a (hs a (by simp))
    have hb := ih (fun i hi => hs i (List.mem_cons_of_mem _ hi))
    rw [List.length_cons,List.map_cons,List.sum_cons]
    push_cast
    omega

theorem rebate_nonneg (hp : p ∈ A81N14.rough N) : 0 ≤ rebate N p := by
  obtain ⟨t,hs,ht⟩ := shape hp
  rw [rebate,hs,List.tail_cons]
  cases t with
  | nil => simp
  | cons i t =>
    have hb := fee_lower (i::t) ht
    have ha : (31698113:ℤ) ≤ ((i::t).map Duo55.fee).sum := by
      rw [List.length_cons] at hb
      push_cast at hb
      omega
    have hr : (31698113:ℝ) ≤ (((i::t).map Duo55.fee).sum : ℝ) := by exact_mod_cast ha
    split <;> linarith only [hr]

theorem rough_price (N : ℕ) :
    (∑ p ∈ A81N14.rough N, Tables.W N (N-p)) - (∑ p ∈ A81N14.rough N, reward N p) +
      (∑ p ∈ A81N14.rough N, rebate N p) = 3.1698113 * (lone N).card := by
  rw [← sum_sub_distrib,← sum_add_distrib]
  calc
    _ = ∑ p ∈ A81N14.rough N, if V20.low N (N-p) = [0] then (3.1698113:ℝ) else 0 := by
      refine sum_congr rfl fun p hp => ?_
      rw [rough_exact hp,rebate]
      split <;> ring
    _ = _ := by rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm,lone]

def outside (N : ℕ) :=
  (∑ p ∈ Angle.live N \ A81N14.rough N, Tables.W N (N-p)) +
    18 * (OffDiagonal.count N:ℝ) -
    (∑ p ∈ pool N \ Angle.live N, max (-Tables.W N (N-p)) 0) -
    Ledger77.refund N - ∑ p ∈ V20.survivors N \ A81N14.rough N, reward N p

/-- Both prime-model branches retain the surplus on the complement of the
rough rows.  Only the lone low label remains a charge on the rough rows. -/
theorem lone_margin (hn : threshold ≤ N) (he : Even N) :
    Close84.limit N + (∑ p ∈ A81N14.rough N, rebate N p) <
      outside N + 3.1698113 * (lone N).card +
        18 * ((D b170 N:ℝ) - (3439258:ℝ)/10^12 * H N) := by
  have h := margin hn he
  unfold Close83.rowBill Pool76.bill surplus at h
  have ha : A81N14.rough N ⊆ Angle.live N := fun _ hp => rough_live hp
  have hb : A81N14.rough N ⊆ V20.survivors N := fun _ hp => rough_survivor hp
  rw [A76N20.signed_bill hn,← sum_sdiff ha,← sum_sdiff hb] at h
  unfold outside
  linarith only [h,rough_price N]

theorem rough_isolated (N : ℕ) : A81N14.rough N ⊆ B76N11.isolated N := by
  intro p hp
  have h0 : (start N p).card = 1 := (mem_filter.mp (is_single hp)).2
  obtain ⟨t,hs,ht⟩ := shape hp
  have h : t.filter (· < 3) = [] := List.filter_eq_nil_iff.mpr fun i hi e =>
    (show 3 ≤ i by have := (mem_Ico.mp (ht i hi)).1; omega).not_gt (of_decide_eq_true e)
  exact mem_filter.mpr ⟨rough_survivor hp,h0,by simp [Base60.b,Base60.a,Base60.h,h0,Duo55.hits,hs,h]⟩

end Rough

section Cardinal
open A80N17 (wideErr)
open Next75A17 (pairErr tripleErr)
open B76N17 (singleErr)
open private Article169.A80N17.cells_le Article169.A80N17.cell_nn from A80N17
open private Article169.A79N03.first Article169.A79N03.mixed_upper
  Article169.A79N03.pair_loss Article169.A79N03.triple_loss from A79N03
open private Article169.A77N17.new01 Article169.A77N17.new02 from A77N17
open private Article169.Next75A17.base_id Article169.Next75A17.fee from Next75A17
open private Article169.Side75A17.side_explicit_local from Side75A17

/-- Pay the three degrees jointly, allowing also an exceptional conductor. -/
theorem error_budget (hn : threshold ≤ N) (he : Even N) :
    singleErr N + (wideErr N + tripleErr N) ≤ 0.000187690000000002 * H N := by
  have hp := P13.hpos (above hn)
  have plain (hb : totalErr N ≤ 0.000186004353 * H N) :
      singleErr N + (wideErr N + tripleErr N) ≤ 0.000187690000000002 * H N := by
    linarith only [A80N17.joint_error hn he,A77N10.partition N,A77N10.window_nonneg N,
      R70A12.marked_le N,hp,hb]
  by_cases h : ∃ p z, Page81.Candidate N p z
  · obtain ⟨p,z,hc⟩ := h
    obtain ⟨Y,hy,hb⟩ := Floor82.corrected hn he hc
    by_cases hs : p.1.primeFactors ⊆ small N ordinary
    · have hd := (A80N05.active_real he (mem_filter.mp (mem_filter.mp hc.1).1).1
        (mem_filter.mp hc.1).2).1
      have hq : modulus p.1.primeFactors = p.1 := Nat.prod_primeFactors_of_squarefree hd
      have hx : 10^20 ≤ p.1 := le_trans (by norm_num : (10:ℕ)^20 ≤ 10^100) (Page81.large hn hc)
      have hm : Bias79.Model N p.1.primeFactors Y := ⟨hs,by rw [hq]; exact hx,hy⟩
      have hu := Mixed84.joint_error hm hn he
      rw [hq] at hu
      have hh : Bias79.hard N p.1 Y ≤ Bias79.error N p.1 Y :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ abs_nonneg _
      linarith only [hu,hp,hh,hb]
    exact plain (by linarith only [hb,Conductor79.outside hn he hs Y])
  exact plain (by linarith only [hp,Floor82.plain_error hn he (.inl ⟨h,rfl⟩)])

def reserveCard (N : ℕ) : ℝ :=
  BQ14.correction N + 4 * A78N17.plus00 N + 2 * singleErr N + pairErr N +
    3 * (wideErr N - pairErr N)

private theorem widened (N : ℕ) : pairErr N ≤ wideErr N := by
  linarith only [Article169.A80N17.cells_le N,Article169.A80N17.cell_nn N 1 4,
    Article169.A80N17.cell_nn N 1 5,Article169.A80N17.cell_nn N 1 6,
    Article169.A80N17.cell_nn N 2 4,Article169.A80N17.cell_nn N 2 5]

theorem reserveCard_nonneg (N : ℕ) : 0 ≤ reserveCard N := by
  have ha : 0 ≤ singleErr N := sum_nonneg fun _ _ => abs_nonneg _
  have hb : 0 ≤ pairErr N := sum_nonneg fun _ _ => abs_nonneg _
  unfold reserveCard
  linarith only [ha,hb,widened N,BQ14.correction_nonneg N,A78N17.plus_nonneg N]

theorem isolated_upper (hn : threshold ≤ N) (he : Even N) :
    ((B76N11.isolated N).card:ℝ) + reserveCard N + 0.573903845237 * (H N / log N) ≤
      1.859727886443 * H N := by
  have h := B76N11.moments N
  rw [BQ16.mixed_eq] at h
  have hp := P13.hpos (above hn)
  have h0 := A78N17.price00 hn he
  rw [show BQ16.diag N 0 =
    (∑ p ∈ V20.survivors N, ((Anchor57.start N p).card.choose 2 : ℝ)) by rfl] at h0
  have ht := (le_max_right _ _).trans (Next75A17.pure_bounds hn he).1
  unfold Next75A17.cap at ht
  have hf (i : ℕ) : 0 ≤ Article169.Next75A17.fee N i := sum_nonneg fun _ _ => abs_nonneg _
  unfold reserveCard
  linarith only [Article169.Next75A17.base_id N,h,Article169.A79N03.first hn he,hp,h0,
    Article169.A77N17.new01 hn he,Article169.A77N17.new02 hn he,ht,hf 16,hf 17,
    Article169.A79N03.pair_loss N,Article169.A79N03.triple_loss N,
    error_budget hn he,R71A08.base_tight hn he,Article169.A79N03.mixed_upper hn he,
    Article169.Side75A17.side_explicit_local hn he,div_nonneg hp.le (Real.log_natCast_nonneg N)]

theorem rough_card (hn : threshold ≤ N) (he : Even N) :
    ((A81N14.rough N).card:ℝ) + ((B76N11.isolated N \ A81N14.rough N).card:ℝ) +
      reserveCard N + 0.573903845237 * (H N / log N) ≤ 1.859727886443 * H N := by
  rw [add_comm ((A81N14.rough N).card:ℝ),← Nat.cast_add,card_sdiff_add_card_eq_card (rough_isolated N)]
  exact isolated_upper hn he

theorem rough_bound (hn : threshold ≤ N) (he : Even N) :
    ((A81N14.rough N).card:ℝ) ≤ 1.859727886443 * H N := by
  have hd : 0 ≤ ((B76N11.isolated N \ A81N14.rough N).card:ℝ) := by positivity
  linarith only [rough_card hn he,hd,reserveCard_nonneg N,
    div_nonneg (P13.hpos (above hn)).le (Real.log_natCast_nonneg N)]

end Cardinal

section Extreme
open Base59 Anchor57
open private Article169.A81N14.cap_pos Article169.A81N14.toll_nn from A81N14

private theorem anchor_eq (hp : p ∈ A81N14.rough N) :
    start N p = (N-p).primeFactors.filter fun q => Tables.level N q = 0 :=
  (J12a.band_hits (by decide) (mem_filter.mp (rough_survivor hp)).1
    (mem_filter.mp (rough_survivor hp)).2).symm

theorem lone_iff (hp : p ∈ A81N14.rough N) :
    p ∈ lone N ↔ ∀ q ∈ rest N p, 0.2945 ≤ V04.size N q := by
  constructor
  · intro hl q hq
    obtain ⟨hd,hx⟩ := mem_sdiff.mp hq
    have h : 16 ≤ Tables.level N q := by
      by_contra! hu
      have hm : Tables.level N q ∈ V20.low N (N-p) := by
        refine List.mem_filter.mpr ⟨?_,decide_eq_true hu⟩
        rw [Tables.marks,List.mem_insertionSort]
        exact List.mem_map.mpr ⟨q,List.mem_dedup.mpr
          (Nat.mem_primeFactors_iff_mem_primeFactorsList.mp hd),rfl⟩
      rw [(mem_filter.mp hl).2,List.mem_singleton] at hm
      rw [anchor_eq hp] at hx
      exact hx (mem_filter.mpr ⟨hd,hm⟩)
    have hh := (V18.le_level_iff (by decide : 1 ≤ 16) (by decide)).mp h
    norm_num [Tables.edges,List.getD] at hh
    unfold V04.size
    linarith only [hh]
  · intro hh
    obtain ⟨t,hs,ht⟩ := shape hp
    refine mem_filter.mpr ⟨hp,?_⟩
    cases t with
    | nil => exact hs
    | cons i t =>
      have hi := (mem_Ico.mp (ht i (by simp))).1
      have hm : i ∈ V20.low N (N-p) := by simp [hs]
      obtain ⟨hv,hu⟩ := List.mem_filter.mp hm
      rw [Tables.marks,List.mem_insertionSort] at hv
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hv
      have hr : q ∈ rest N p := by
        refine mem_sdiff.mpr ⟨Nat.mem_primeFactors_iff_mem_primeFactorsList.mpr
          (List.mem_dedup.mp hq),?_⟩
        rw [anchor_eq hp]
        intro ha
        have he := (mem_filter.mp ha).2
        omega
      exact False.elim ((V20.level_ge (hh q hr)).not_gt (of_decide_eq_true hu))

/-- Only this class can cost a full unit in the island estimate. -/
theorem full_iff (hp : p ∈ A81N14.rough N) :
    A81N14.row N p = 1 ↔ p ∈ lone N := by
  rw [lone_iff hp]
  have hx (q : ℕ) (hq : q ∈ rest N p) :
      A81N14.toll N p q = Base57.pay N q / R66A11.cap N p := by
    have h : ¬ V04.size N q < 0.222 := by
      intro h
      have hz : A81N14.small N p = ∅ := card_eq_zero.mp (mem_filter.mp hp).2
      have hm : q ∈ A81N14.small N p := mem_filter.mpr ⟨hq,h⟩
      rw [hz] at hm
      exact notMem_empty _ hm
    rw [A81N14.toll,ite_eq_right (by linarith only [h] : ¬ V04.size N q < 0.1953125),
      ite_eq_right h]
  constructor
  · intro h q hq
    have hu := single_le_sum (f := A81N14.toll N p)
      (fun i _ => Article169.A81N14.toll_nn N p i) hq
    rw [hx q hq] at hu
    unfold A81N14.row at h
    by_contra! ht
    have hb : 0 < Base57.pay N q := lt_max_of_lt_right (sub_pos.mpr ht)
    linarith only [h,hu,div_pos hb (Article169.A81N14.cap_pos N p)]
  · intro h
    rw [A81N14.row,sum_eq_zero (fun q hq => by
      rw [hx q hq,Base57.pay,Base57.y,max_eq_left (sub_nonpos.mpr (h q hq)),zero_div]),sub_zero]

theorem lone_exact (hp : p ∈ lone N) :
    Tables.W N (N-p) = 3.1698113 ∧ reward N p = 0 := by
  obtain ⟨ha,hs⟩ := mem_filter.mp hp
  rw [Tables.W,ite_eq_left (mem_filter.mp (rough_survivor ha)).2,V20.units_low,
    reward,hs,singleton_check.1,singleton_check.2]
  norm_num

def bank (N : ℕ) : ℝ :=
  (∑ p ∈ A81N14.rough N, rebate N p) +
  3.1698113 * (((B76N11.isolated N \ lone N).card : ℝ) + reserveCard N)

theorem bank_nonneg (N : ℕ) : 0 ≤ bank N :=
  add_nonneg (sum_nonneg fun _ hp => rebate_nonneg hp)
    (mul_nonneg (by norm_num) (add_nonneg (Nat.cast_nonneg _) (reserveCard_nonneg N)))

theorem net_upper (hn : threshold ≤ N) (he : Even N) :
    (∑ p ∈ A81N14.rough N, Tables.W N (N-p)) - (∑ p ∈ A81N14.rough N, reward N p) +
      bank N + 1.819166893745 * (H N / log N) ≤ 5.894986469373 * H N := by
  have hs : lone N ⊆ B76N11.isolated N := (filter_subset _ _).trans (rough_isolated N)
  have h := isolated_upper hn he
  rw [← card_sdiff_add_card_eq_card hs,Nat.cast_add] at h
  unfold bank
  linarith only [h,rough_price N,P13.hpos (above hn),
    div_nonneg (P13.hpos (above hn)).le (Real.log_natCast_nonneg N)]

/-- The outside ledger no longer contains a rough row. All displayed
coefficients include the unconditional progression error bound. -/
theorem outside_margin (hn : threshold ≤ N) (he : Even N) :
    60.68867153736759 * H N + 68.406267529206 * (H N / log N) +
      Sieve84.saved N + bank N - 2 * (H N / 10^143) <
        outside N + 18 * ((D b170 N:ℝ) - (3439258:ℝ)/10^12 * H N) := by
  have h := lone_margin hn he
  unfold Close84.limit at h
  linarith only [h,rough_price N,net_upper hn he]

/-- In the separate island accounting only the single low label
can have zero discount. The island and signed ledger are alternative bounds. -/
def discount (N p : ℕ) : ℝ :=
  min 1 ((∑ q ∈ rest N p, Base57.pay N q) / R66A11.cap N p)

private theorem discount_eq (hp : p ∈ A81N14.rough N) :
    max 0 (A81N14.row N p) + discount N p = 1 := by
  have hh : A81N14.small N p = ∅ := card_eq_zero.mp (mem_filter.mp hp).2
  have ht : (∑ q ∈ rest N p, A81N14.toll N p q) =
      (∑ q ∈ rest N p, Base57.pay N q) / R66A11.cap N p := by
    rw [sum_div]
    refine sum_congr rfl fun q hq => ?_
    have hu : ¬ V04.size N q < 0.222 := fun h => by
      have hr : q ∈ A81N14.small N p := mem_filter.mpr ⟨hq,h⟩
      rw [hh] at hr
      exact notMem_empty _ hr
    rw [A81N14.toll,ite_eq_right (by linarith only [hu] : ¬ V04.size N q < 0.1953125),
      ite_eq_right hu]
  rw [A81N14.row,ht,discount]
  generalize (∑ q ∈ rest N p, Base57.pay N q) / R66A11.cap N p = x
  rcases le_total x 1 with h|h
  · rw [max_eq_right (sub_nonneg.mpr h),min_eq_right h,sub_add_cancel]
  · rw [max_eq_left (sub_nonpos.mpr h),min_eq_left h,zero_add]

theorem discount_pos (hp : p ∈ A81N14.rough N) (hl : p ∉ lone N) :
    0 < discount N p := by
  have hn := mt (full_iff hp).mp hl
  have hr : A81N14.row N p ≤ 1 :=
    sub_le_self _ (sum_nonneg fun q _ => Article169.A81N14.toll_nn N p q)
  have hu := max_lt (by norm_num : (0:ℝ) < 1) (lt_of_le_of_ne hr hn)
  linarith only [discount_eq hp,hu]

theorem island_charge (hn : threshold ≤ N) (he : Even N) :
    A81N14.residual N + (∑ p ∈ A81N14.rough N, discount N p) +
      ((B76N11.isolated N \ A81N14.rough N).card:ℝ) + reserveCard N +
      0.573903845237 * (H N / log N) ≤
    1.859727886443 * H N + 0.370395243 * (A81N14.edge N).card := by
  have h : (∑ p ∈ A81N14.rough N, (max 0 (A81N14.row N p) + discount N p)) = ∑ _p ∈ A81N14.rough N, (1:ℝ) := sum_congr rfl (fun _ hp => discount_eq hp)
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one] at h
  have h2 := sum_le_sum (s := A81N14.edge N) fun p hp =>
    show max 0 (A81N14.row N p) ≤ 0.370395243 from by
      obtain ⟨hs,hc,_⟩ := mem_filter.mp hp
      have hb := A81N14.row_bound (mem_filter.mp hs).1
      rw [hc,Nat.cast_one] at hb
      have hl := div_nonneg (sum_nonneg (s := rest N p \ A81N14.small N p)
        fun q _ => BG01.pay_nonneg N q) (Article169.A81N14.cap_pos N p).le
      exact max_le (by norm_num) (by linarith only [hl,hb])
  rw [sum_const,nsmul_eq_mul,mul_comm] at h2
  unfold A81N14.residual
  linarith only [h,h2,rough_card hn he]

end Extreme
#print axioms rough_exact
#print axioms two_labels
#print axioms rebate_nonneg
#print axioms margin
#print axioms lone_margin
#print axioms rough_bound
#print axioms full_iff
#print axioms lone_exact
#print axioms bank_nonneg
#print axioms outside_margin
#print axioms discount_pos
#print axioms island_charge
end Article169.A85N04
