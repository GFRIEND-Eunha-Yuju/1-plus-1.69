import B90N05
import Close91
import B90N17

/-! Simultaneous first moments, repeated marks and the bad semiprime count. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000
open scoped Classical
namespace Article169.A92N17
open Finset Real Sift Charge55 Anchor57
open A90N18 (Y marksAt M core wing)
open Tail90 (tailT)
open A90N08 (pairAt more pair_eq)
open A90N09.Coupled (pairWave)
open B90N17 (unused)
variable {N p : ℕ}

/-- Both first moments are priced on the same density as the root. -/
def firstGain (N : ℕ) :=
  1.4753805319367370356 * BE11.base N + 5.04e-13 * H N - M N Y

theorem firstGain_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ firstGain N := by
  have hb : 0 ≤ BE11.base N :=
    mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  exact sub_nonneg.mpr ((A90N18.transfer hn he A90N18.Y_lt.le).trans
    (add_le_add (mul_le_mul_of_nonneg_right (B90N06.grid hn) hb) le_rfl))

def pairGain (N : ℕ) :=
  A90N08.pairs N - J12a.bandCount N 0 - 4 * A78N17.plus00 N +
    0.18853178635339 * BE11.base N - 1.710749241409159997 * H N

theorem pairGain_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ pairGain N := by
  have h1 : 0 ≤ B76N17.singleErr N := sum_nonneg fun _ _ => abs_nonneg _
  have h3 : 0 ≤ Next75A17.tripleErr N := sum_nonneg fun _ _ => abs_nonneg _
  unfold pairGain
  linarith only [B90N06.Pair.pair_price hn he,B90N06.first hn he,B90N06.corrected hn he,h1,h3]

theorem joint (hn : threshold ≤ N) (he : Even N) :
    6.522529629469153842 * H N + 5.95227988232731889 * (H N / log N) +
      firstGain N + (pairGain N + 4 * A78N17.plus00 N)/3 <
    2 * ((V20.survivors N).card:ℝ) - M N Y + (A90N08.pairs N - J12a.bandCount N 0)/3 := by
  have h := D89N01.root hn he
  unfold firstGain pairGain
  unfold BE11.base at h ⊢
  have hp := P13.hpos (above hn)
  linarith only [h,D89N01.Density.base_tight hn he,hp,div_nonneg hp.le (log_natCast_nonneg N)]

theorem unused_cross (hn : threshold ≤ N) :
    B90N08.cross N / 6 ≤ unused N := by
  unfold unused
  linarith only [B90N08.combined hn]

def returnSum (N : ℕ) :=
  (3 * firstGain N + pairGain N)/6 + 2.97613994116365944 * (H N / log N)

theorem returnSum_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ returnSum N := by
  unfold returnSum
  linarith only [firstGain_nn hn he,pairGain_nn hn he,
    div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)]

theorem balance (hn : threshold ≤ N) (he : Even N) :
    0.76429124140105017 * H N + 2/3 * A78N17.plus00 N + returnSum N + unused N/6 <
      (D12 N:ℝ) := by
  unfold returnSum unused
  linarith only [joint hn he,Clip90.chen_cut hn Y,Clip90.split N Y,
    Fine91.wing_cap hn he,Fine91.core_cap hn he,Best91.tail_bound hn he,
    (B89N19.moments hn he).2,P13.hpos (above hn),
    div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)]

theorem first_improvement (hn : threshold ≤ N) (he : Even N) :
    0.7642913191139454 * H N + 2/3 * A78N17.plus00 N + returnSum N < (D12 N:ℝ) := by
  linarith only [balance hn he,unused_cross hn,B90N08.cross_lower hn he,P13.hpos (above hn)]

#print axioms firstGain_nn
#print axioms pairGain_nn
#print axioms first_improvement

section Quartic
open Duo55 GoldbachBelowTwo.Sieve
open Quartic70 (window fourth)
open R74Quartic (wt)
attribute [local irreducible] Mertens52.eps
local notation "z₄" => (0.079899 : ℝ)
variable {t : Finset ℕ}

def light (N : ℕ) := (window N).filter fun t => (∑ q ∈ t, V04.size N q) ≤ 0.37

def multiplicity (N : ℕ) (t : Finset ℕ) : ℝ :=
  1.59798 + (if (∑ q ∈ t, V04.size N q) ≤ 0.37 then 1 else 0)

def hits (N : ℕ) (t : Finset ℕ) := V04.restricted N ordinary (fun _ => 1) (modulus t)
def lightHits (N : ℕ) := ∑ t ∈ light N, hits N t

/-- The weights equalize the worst sieve factors at .37 and .42. -/
theorem joint_factor (hn : threshold ≤ N) (ht : t ∈ window N) :
    multiplicity N t * Kernel53.factor true N z₄ (BE07.radius N t) ≤ 5.692236786697 := by
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  obtain ⟨hl,hu⟩ := Quartic70.size_sum ht
  let s := (0.499899 - (4 * ordinary + Quartic70.excess N t)) / z₄
  have hs : log (Kernel53.level N z₄ (BE07.radius N t)) / log (Core53.z N z₄) = s := by
    rw [Quartic70.level_eq hn ht,Core53.z,log_rpow (zero_lt_one.trans hN),
      log_rpow (zero_lt_one.trans hN)]
    exact mul_div_mul_right _ _ (log_pos hN).ne'
  have hp : 0 < s := div_pos (by linarith only [hu]) (by norm_num)
  have h3 : s ≤ 3 := by unfold s ordinary; rw [div_le_iff₀ (by norm_num : 0 < z₄)]; linarith only [hl]
  have heq : 4 * ordinary + Quartic70.excess N t = ∑ q ∈ t, V04.size N q := by
    rw [Quartic70.excess,sum_sub_distrib,sum_const,nsmul_eq_mul,(mem_powersetCard.mp ht).2]
    norm_num
  simp only [Kernel53.factor,ite_true,hs,multiplicity]
  rw [buchstabF_on_zero_three _ hp h3]
  have hc := (div_le_div_of_nonneg_right BP15.constant_upper hp.le)
  have hε := QuarticEnvelope74.residual
  split
  · rename_i h
    have hx : 3.5621452 / s ≤ (3.5621452 * 0.079899 / 0.129899:ℝ) := by
      rw [div_le_iff₀ hp]
      unfold s; rw [← mul_div_assoc,le_div_iff₀ (by norm_num : 0 < z₄),div_mul_eq_mul_div,le_div_iff₀ (by norm_num : (0:ℝ) < 0.129899)]
      linarith only [h,heq]
    linarith only [hc,hx,hε]
  · have hx : 3.5621452 / s ≤ 3.5621452 := by
      rw [div_le_iff₀ hp]
      unfold s; rw [← mul_div_assoc, le_div_iff₀ (by norm_num : 0 < z₄)]
      linarith only [hu]
    linarith only [hc,hx,hε]

private def model (N : ℕ) (t : Finset ℕ) :=
  Ideal53.price true N (modulus t) z₄ (BE07.radius N t) (T09.X N)
private def err (N : ℕ) (t : Finset ℕ) :=
  |Kernel53.test true N (modulus t) z₄ (BE07.radius N t) (Kernel53.realAP N) - model N t|

theorem joint_price (hn : threshold ≤ N) (he : Even N) :
    (∑ t ∈ window N, multiplicity N t * model N t) ≤ 0.004135907519484 * H N := by
  have hx := mul_nonneg (BL01.mass_nonneg N) (positive_density he z₄).le
  have h4 := R74Quartic.layer hn 4
  norm_num [Nat.factorial] at h4
  have h := mul_le_mul h4 (Quartic70.scale hn he) hx (by norm_num)
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 5.692236786697)).trans ?_)
  · rw [sum_mul,mul_sum]
    refine sum_le_sum fun t ht => ?_
    have hw := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (joint_factor hn ht) (by unfold wt; positivity : 0 ≤ wt t)) hx
    unfold model Ideal53.price
    unfold wt at hw ⊢
    convert hw using 1 <;> ring
  · linarith only [P13.hpos (above hn)]

theorem joint_hits (hn : threshold ≤ N) (he : Even N) :
    1.59798 * fourth N + lightHits N ≤ 0.00413590753516 * H N := by
  obtain ⟨a,ha⟩ := A88N12.full_account hn he
  have hc : z₄ ≤ ordinary := by norm_num [ordinary]
  have h : (∑ t ∈ window N, err N t) ≤ 1.00000000000001 * A85N12.fee a 4 :=
    A85N12.localized a (s := window N) (D := BE07.radius N) (k := 4)
      hn he le_rfl hc (fun _ ht => Quartic70.eligible hn ht)
      (fun _ ht => (mem_powersetCard.mp ht).2) (fun _ ht => Quartic70.support hn ht) true
  have hx (i : ℕ) : 0 ≤ A85N12.net a i := sum_nonneg fun _ _ => abs_nonneg _
  unfold A85N12.fee at h
  have hh (t : Finset ℕ) (ht : t ∈ window N) :
      multiplicity N t * hits N t ≤ multiplicity N t * model N t + 2.59798 * err N t := by
    have hu : hits N t ≤ model N t + err N t := by
      refine (Cut70.monotone N _ hc).trans
        ((Test53.tests hn he (by norm_num : (0:ℝ) < z₄) _ (BE07.radius N t)).2.trans ?_)
      rw [add_comm,← sub_le_iff_le_add]
      exact le_abs_self _
    have hm : 0 ≤ multiplicity N t ∧ multiplicity N t ≤ 2.59798 := by
      unfold multiplicity; split <;> norm_num
    refine (mul_le_mul_of_nonneg_left hu hm.1).trans ?_
    rw [mul_add]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hm.2 (abs_nonneg _))
  have hs := sum_le_sum hh
  rw [sum_add_distrib,← mul_sum] at hs
  have hid : (∑ t ∈ window N, multiplicity N t * hits N t) = 1.59798 * fourth N + lightHits N := by
    rw [fourth,Quartic70.anchor_eq,lightHits,light,sum_filter]
    simp only [multiplicity,add_mul,ite_mul,one_mul,zero_mul,sum_add_distrib,← mul_sum]
    rfl
  linarith only [hs,hid,h,joint_price hn he,ha,A85N12.split_net a,hx 1,hx 2,hx 3,
    P13.hpos (above hn)]

#print axioms joint_hits
end Quartic

section Rows
open B90N05 (omitted extra lone)
open V04 (size)
open Duo55
open Clip90 (saved)
open B90N08 (units crossAt budget)
open private Article169.Anchor90.occupancy from Anchor90

def lightAt (N p : ℕ) := ((light N).filter fun t => modulus t ∣ N-p).card

theorem light_eq (N : ℕ) :
    lightHits N = ∑ p ∈ V20.survivors N, (lightAt N p : ℝ) := by
  simp only [lightHits,hits,← Prime55.count_eq,S14.count,lightAt,← sum_boole]
  rw [sum_comm]

/-- At six side marks the product of all four anchors is at most N^.37. -/
theorem light_pos (hn : threshold ≤ N) (hp : p ∈ V20.survivors N)
    (ha : (start N p).card = 4) (hb : more N p = 6) : 1 ≤ lightAt N p := by
  let F := fun i : ℕ ↦ (J12a.band N (i+1)).filter fun q ↦ q ∣ N-p
  let S := (range 10).biUnion F
  have hd : Set.PairwiseDisjoint (↑(range 10)) F := by
    intro i _ j _ hij
    refine disjoint_left.mpr fun q hi hj ↦ hij ?_
    exact Nat.add_right_cancel ((mem_filter.mp (mem_filter.mp hi).1).2.symm.trans
        (mem_filter.mp (mem_filter.mp hj).1).2)
  have hc : S.card = more N p := card_biUnion hd
  have hl : p < N := by have := (mem_filter.mp hp).2.1; omega
  have facts (q : ℕ) (hq : q ∈ S) :
      q ∈ (N-p).primeFactors ∧ 0.105 ≤ size N q := by
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hq
    obtain ⟨h,hq'⟩ := mem_filter.mp hi
    have pr := (Prime55.facts hn (mem_filter.mp h).1).1
    have hi' : 1 ≤ Tables.level N q := by rw [(mem_filter.mp h).2]; omega
    have hx := (V18.le_level_iff (N := N) (q := q) (j := 1) (by decide) (by decide)).mp hi'
    change (((21/200:ℚ):ℝ)) ≤ size N q at hx
    exact ⟨Nat.mem_primeFactors.mpr ⟨pr,hq',Nat.sub_ne_zero_of_lt hl⟩,by norm_num at hx; linarith only [hx]⟩
  have hdis : Disjoint (start N p) S := by
    refine disjoint_left.mpr fun q h g => ?_
    exact (BM19.start_size h).2.not_ge (facts q g).2
  have hs : start N p ∪ S ⊆ (N-p).primeFactors :=
    union_subset (BM19.start_subset hl) (fun q hq => (facts q hq).1)
  have hm : (∑ q ∈ start N p ∪ S, size N q) ≤ 1 :=
    (sum_le_sum_of_subset_of_nonneg hs fun q _ _ =>
      div_nonneg (log_natCast_nonneg q) (log_natCast_nonneg N)).trans
        (BG02.sum_size (above hn) (Nat.sub_le N p))
  rw [sum_union hdis] at hm
  have hg := sum_le_sum (s:=S) fun q hq => (facts q hq).2
  rw [sum_const,nsmul_eq_mul,hc,hb,Nat.cast_ofNat] at hg
  have hlight : start N p ∈ light N := mem_filter.mpr
    ⟨mem_powersetCard.mpr ⟨filter_subset _ _,ha⟩,by linarith only [hg,hm]⟩
  have hpr (q : ℕ) (hq : q ∈ start N p) := (Nat.mem_primeFactors.mp (BM19.start_subset hl hq)).1
  exact card_pos.mpr ⟨start N p,mem_filter.mpr ⟨hlight,
    (Q10.forall_dvd_iff_prod_dvd (start N p) _ hpr).mp (fun _ h => (mem_filter.mp h).2)⟩⟩

private theorem tariff_table : ∀ a ∈ range 12, ∀ b ∈ range 10, 100*a+120*b ≤ 1148 →
    6*(2*a.choose 2 + a*b + (if a+b = 1 ∧ a ≠ 0 then 1 else 0)) + units a b ≤
      6*(a + 3*(a+b-2) + 7*a.choose 4 + (if a=4 ∧ b=6 then 1 else 0)) := by decide +kernel

theorem tariff_row (hn : threshold ≤ N) (hp : p ∈ V20.survivors N) :
    pairAt N p + (if p ∈ wing N Y then (1:ℝ) else 0) + crossAt N p / 6 +
      (if p ∈ lone N then (1:ℝ) else 0) + 3 * (omitted N p:ℝ) ≤
      ((start N p).card:ℝ) + 3 * Anchor90.excess N p + 7 * ((start N p).card.choose 4:ℝ) + lightAt N p +
      (if p ∈ tailT N then (1:ℝ) else 0) := by
  obtain ⟨h1,h2⟩ := Article169.Anchor90.occupancy hn hp
  have hb := budget hp
  have ht := tariff_table (start N p).card (mem_range.mpr (by omega)) (more N p)
    (mem_range.mpr (by omega)) hb
  have hL : (start N p).card = 4 → more N p = 6 → 1 ≤ lightAt N p := light_pos hn hp
  have hr : 6*(2*(start N p).card.choose 2 + (start N p).card * more N p +
      (if p ∈ wing N Y then 1 else 0)) + units (start N p).card (more N p) +
      6 * (if p ∈ lone N then 1 else 0) + 18 * omitted N p ≤
      6*((start N p).card + 3 * Anchor90.excess N p + 7 * (start N p).card.choose 4 + lightAt N p +
      (if p ∈ tailT N then 1 else 0)) := by
    have hi : p ∈ tailT N ↔ p ∈ wing N Y ∧ (start N p).card = 0 := mem_filter
    have hx : p ∈ wing N Y → marksAt N p Y = 1 := fun h ↦ (mem_filter.mp h).2
    unfold omitted Anchor90.excess
    by_cases hT : p ∈ wing N Y
    · have hm := hx hT
      rw [ite_eq_right (show p ∉ lone N from fun h => (mem_filter.mp h).2.2.2.2 hT)]
      by_cases hz : (start N p).card = 0
      · rw [ite_eq_left hT,ite_eq_left (hi.mpr ⟨hT,hz⟩)]
        split_ifs at ht <;> omega
      · rw [ite_eq_left hT,ite_eq_right (fun h ↦ hz (hi.mp h).2)]
        split_ifs at ht <;> omega
    · rw [ite_eq_right hT,ite_eq_right (fun h ↦ hT (hi.mp h).1)]
      by_cases hh : p ∈ lone N
      · obtain ⟨_,hk,heq,hm,_⟩ := mem_filter.mp hh
        rw [ite_eq_left hh]
        split_ifs at ht <;> omega
      rw [ite_eq_right hh]
      split_ifs at ht <;> omega
  unfold pairAt crossAt
  have hr' := (Nat.cast_le (α:=ℝ)).mpr hr
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,apply_ite Nat.cast,
    Nat.cast_one,Nat.cast_zero] at hr'
  linarith only [hr']

theorem tariff_total (hn : threshold ≤ N) :
    A90N08.pairs N + ((wing N Y).card:ℝ) + B90N08.cross N / 6 +
      (lone N).card + 3 * extra N ≤ J12a.bandCount N 0 + 3 * saved N Y +
      7 * Quartic70.fourth N + lightHits N + ((tailT N).card:ℝ) := by
  have h := sum_le_sum fun p hp ↦ tariff_row hn hp
  unfold omitted Anchor90.excess at h
  unfold saved B90N08.cross extra B90N05.omitted Anchor90.excess
  have hsL : lone N ⊆ V20.survivors N := filter_subset _ _
  rw [light_eq]
  have hs : wing N Y ⊆ V20.survivors N :=
    (filter_subset _ _).trans ((filter_subset _ _).trans inter_subset_left)
  have hs' : tailT N ⊆ V20.survivors N := (filter_subset _ _).trans hs
  simp only [sum_add_distrib,← sum_div,← mul_sum,sum_boole,filter_mem_eq_inter,
    inter_eq_right.mpr hs,inter_eq_right.mpr hs',inter_eq_right.mpr hsL,← pair_eq,BM13.count] at h
  exact h

theorem refund (hn : threshold ≤ N) (he : Even N) :
    0.000573516383016 * H N + B90N08.cross N/6 + (lone N).card + 3 * extra N ≤
      unused N + 8 * (0.001812725239677 * H N - Quartic70.fourth N) := by
  unfold unused
  linarith only [tariff_total hn,joint_hits hn he,(B89N19.moments hn he).2,P13.hpos (above hn)]

#print axioms refund
end Rows

section Clean
open B90N05 (paid lone extra)
open B90N16 (fresh spare)
open Clip90 (debit)

theorem clean_refined (N : ℕ) (y : ℝ) :
    2 * ((Base57.clean N).card : ℝ) + paid N y ≤
      2 * ((fresh N).card : ℝ) + debit N y + ((wing N y).card : ℝ) + 2 * ((core N y).card : ℝ) := by
  let f (p : ℕ) := min (marksAt N p y) 2
  have h : (∑ p ∈ Base57.clean N, ((2 : ℝ) + (if Two (N-p) then (f p : ℝ) else 0))) ≤
      ∑ p ∈ Base57.clean N, (2 * (if Two (N-p) then (1 : ℝ) else 0) +
        (f p : ℝ) + (if p ∈ wing N y then (1 : ℝ) else 0) +
        2 * (if p ∈ core N y then (1 : ℝ) else 0)) := by
    refine sum_le_sum fun p hp => ?_
    by_cases htwo : Two (N-p)
    · simp only [ite_eq_left htwo,mul_one]
      exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))
    simp only [ite_eq_right htwo,mul_zero,zero_add,add_zero]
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
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_comm _ (2 : ℝ),sum_add_distrib,sum_add_distrib,
      sum_add_distrib,← mul_sum,← mul_sum,sum_boole,sum_boole,sum_boole,hw,hk] at h
  have hm : (∑ p ∈ Base57.clean N, (f p : ℝ)) ≤ debit N y :=
    sum_le_sum_of_subset_of_nonneg inter_subset_left fun _ _ _ => Nat.cast_nonneg _

  change 2 * ((Base57.clean N).card:ℝ) + paid N y ≤ _ at h
  unfold fresh
  linarith only [h,hm]

theorem fresh_cut (hn : threshold ≤ N) (y : ℝ) :
    2 * ((V20.survivors N).card : ℝ) + paid N y ≤
      2 * ((fresh N).card : ℝ) + debit N y + ((wing N y).card : ℝ) +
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

  linarith only [hcard,herr,clean_refined N y]




def credit (N : ℕ) :=
  returnSum N + ((spare N).card:ℝ) + paid N Y / 2 +
    ((lone N).card:ℝ) / 6 + extra N / 2 + 2/3 * A78N17.plus00 N

theorem credit_lb (hn : threshold ≤ N) (he : Even N) :
    2/3 * A78N17.plus00 N ≤ credit N := by
  have hx : 0 ≤ extra N := sum_nonneg fun _ _ => Nat.cast_nonneg _
  unfold credit
  linarith only [hx,returnSum_nn hn he,Nat.cast_nonneg (α:=ℝ) (spare N).card,
    Nat.cast_nonneg (α:=ℝ) (lone N).card,B90N05.paid_nn N Y]

theorem credit_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ credit N :=
  (mul_nonneg (by norm_num) (A78N17.plus_nonneg N)).trans (credit_lb hn he)

theorem signed_cross (hn : threshold ≤ N) (he : Even N) :
    0.76438682746488617 * H N + credit N + B90N08.cross N/36 < (D12 N:ℝ) := by
  rw [← B90N16.two_split N,Nat.cast_add]
  have hr := refund hn he
  unfold unused at hr
  unfold credit returnSum
  linarith only [joint hn he,hr,fresh_cut hn Y,Clip90.split N Y,
    Fine91.wing_cap hn he,Fine91.core_cap hn he,Best91.tail_bound hn he,
    P13.hpos (above hn),div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)]

theorem signed (hn : threshold ≤ N) (he : Even N) :
    0.76438690517778144 * H N + credit N < (D12 N:ℝ) := by
  linarith only [signed_cross hn he,B90N08.cross_lower hn he,P13.hpos (above hn)]

theorem chen (hn : threshold ≤ N) (he : Even N) :
    0.76438690517778144 * H N < (D12 N:ℝ) :=
  lt_of_le_of_lt (le_add_of_nonneg_right (credit_nn hn he)) (signed hn he)

#print axioms signed
#print axioms chen
end Clean

section Cut
open A90N09 (edge)
open A90N09.Coupled (band)
open A90N09.Joint (cutPrimes z)
open B90N09 (rough good primeMass spill slack mass)
open C86N05 (rem)
open GoldbachBelowTwo.Sieve GoldbachBelowTwo.Sieve.Linear
open GoldbachBelowTwo.Lower170 GoldbachBelowTwo.Lower170.Wire
open private Article169.C89N06.strict_cut from C89N06

/-- Keep the strict power inequality inside the ordered switched region. -/
def tilted (x : ℕ × ℕ) : Prop :=
  (x.1 < x.2 ∧ (x.2:ℝ)^b170 < (x.1:ℝ)) ∨ (x.2 < x.1 ∧ (x.1:ℝ)^b170 < (x.2:ℝ))

def selected (N : ℕ) := (good N).filter tilted
def rejected (N : ℕ) := ∑ x ∈ (good N).filter (fun x => ¬ tilted x), rough N x

theorem rejected_nn (N : ℕ) : 0 ≤ rejected N :=
  sum_nonneg fun x _ => B90N09.rough_nn N x

theorem orientations (N : ℕ) :
    2 * ((selected N).filter fun x => x.1 < x.2).card ≤ (selected N).card := by
  let T := selected N
  let f := fun x : ℕ × ℕ => x.1 < x.2
  have h : (T.filter f).card ≤ (T.filter fun x => ¬ f x).card := by
    apply card_le_card_of_injOn Prod.swap
    · rintro ⟨r,q⟩ hx
      obtain ⟨hx,hrq⟩ := mem_filter.mp hx
      obtain ⟨hx,hcut⟩ := mem_filter.mp hx
      obtain ⟨hx,hp⟩ := mem_filter.mp hx
      obtain ⟨hx,hprod⟩ := mem_filter.mp hx
      obtain ⟨hr,hq⟩ := mem_product.mp hx
      change r < q at hrq
      change r * q ≤ N at hprod
      change (N - r * q).Prime at hp
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr
        ⟨mem_product.mpr ⟨hq,hr⟩,?_⟩,?_⟩,Or.symm hcut⟩, not_lt.mpr hrq.le⟩
      · change q * r ≤ N
        rwa [Nat.mul_comm]
      · change (N - q * r).Prime
        rwa [Nat.mul_comm]
    intro x _ y _ hxy
    simpa only [Prod.swap_swap] using congrArg Prod.swap hxy
  rw [two_mul]
  exact (Nat.add_le_add_left h _).trans_eq (card_filter_add_card_filter_not (s := T) f)

theorem selected_card (hn : threshold ≤ N) :
    2 * (B b170 N:ℝ) ≤ ((selected N).card:ℝ) + H N / 10^100 := by
  have hb : 0 ≤ b170 := by norm_num [b170]
  have hgap : (1+b170)*edge * log N ≤ b170 * log (Sector.tiny N) := by
    have h0 : (1+b170)*edge ≤ b170 * (1-1/10^236) := by norm_num [edge,b170]
    exact (mul_le_mul_of_nonneg_right h0 (log_natCast_nonneg N)).trans
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (D89N06.tiny_log_fine hn) hb)
  let S := band N
  let T := (selected N).filter fun x => x.1 < x.2
  have sub : ((primes N).filter fun p => Bad b170 (N-p)) ⊆
      (T.image (C86N05.rem N) ∪ Q18.u N) ∪ Q06.diagonal N := by
    intro p hp
    obtain ⟨hp,r,q,hr,hq,hle,heq,hbad⟩ := mem_filter.mp hp
    by_cases hsmall : ((N-p : ℕ) : ℝ) ≤ Sector.tiny N
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hp,hsmall⟩))
    rcases hle.eq_or_lt with h|h
    · subst q
      exact mem_union_right _ (mem_filter.mpr ⟨hp,r,hr,heq⟩)
    have hbig := lt_of_not_ge hsmall
    rw [heq, Nat.cast_mul] at hbig
    have hcut := Article169.C89N06.strict_cut hn hb hgap hr hq hbad hbig
    have hprod : r * q ≤ N := heq.symm.trans_le (Nat.sub_le N p)
    have hqn : q ≤ N := (Nat.le_mul_of_pos_left q hr.pos).trans hprod
    have hrS : r ∈ S := mem_filter.mpr
      ⟨mem_range.mpr (Nat.lt_succ_of_le (hle.trans hqn)),hr,hcut⟩
    have hqS : q ∈ S := mem_filter.mpr
      ⟨mem_range.mpr (Nat.lt_succ_of_le hqn),hq,hcut.trans_le (Nat.cast_le.mpr hle)⟩
    have hback : C86N05.rem N (r,q) = p := by
      change N - r * q = p
      rw [← heq, Nat.sub_sub_self (mem_range.mp (mem_filter.mp hp).1).le]
    have hpair : (r,q) ∈ T := by
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr
        ⟨mem_product.mpr ⟨hrS,hqS⟩,hprod⟩,?_⟩,Or.inl ⟨h,hbad⟩⟩,h⟩
      rw [hback]
      exact (mem_filter.mp hp).2
    exact mem_union_left _ (mem_union_left _ (mem_image.mpr ⟨(r,q),hpair,hback⟩))
  have hc : Article169.B b170 N ≤ T.card + (Q18.u N).card + (Q06.diagonal N).card :=
    (card_le_card sub).trans ((card_union_le _ _).trans
      (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add card_image_le le_rfl)) le_rfl))
  have ht : 2 * T.card ≤ (selected N).card := orientations N
  have hh := Nat.cast_le (α:=ℝ) |>.mpr hc
  have ht' := Nat.cast_le (α:=ℝ) |>.mpr ht
  push_cast at hh ht'
  linarith only [hh,ht',Q18.card_u_le hn,C89N06.diagonal hn,P13.hpos (above hn)]

theorem prime_cut (hn : threshold ≤ N) :
    2 * (B b170 N:ℝ) + rejected N ≤ primeMass N + H N / 10^98 := by
  have hb := A88N05.band_above hn (show 0.166633 ≤ edge by norm_num [edge])
  have hr := (A88N05.band_ready _ hn hb).range
  have h := A90N09.Joint.Flex.small_pairs _ _ hn hr hb
  have hu : (((selected N).filter fun x => rem N x ≤ z N).card:ℝ) ≤
      (((good N).filter fun x => rem N x ≤ z N).card:ℝ) :=
    Nat.cast_le.mpr (card_le_card (filter_subset_filter _ (filter_subset _ _)))
  have ht : ((selected N).card:ℝ) ≤
      ((selected N).filter fun x => rem N x ≤ z N).card + ∑ x ∈ selected N, rough N x := by
    rw [← sum_boole,← sum_add_distrib,← mul_one ((selected N).card:ℝ),← nsmul_eq_mul,← sum_const]
    refine sum_le_sum fun x hx => ?_
    split
    · exact le_add_of_nonneg_right (B90N09.rough_nn _ _)
    · rename_i hz
      have hpr := (mem_filter.mp (mem_filter.mp hx).1).2
      rw [zero_add]
      unfold rough siftInd
      refine le_of_eq (ite_eq_left ?_).symm
      intro p hp hd
      apply hz
      rw [← (Nat.prime_dvd_prime_iff_eq (Sift.is_prime N _ p hp) hpr).mp hd]
      exact Nat.le_floor (S10.small_lt_z hn hp).le
  have hs : (∑ x ∈ selected N, rough N x) + rejected N = primeMass N :=
    sum_filter_add_sum_filter_not (good N) tilted (rough N)
  linarith only [selected_card hn,hu,ht,hs,h,P13.hpos (above hn)]

theorem bad_wave (hn : threshold ≤ N) :
    8 * (B b170 N:ℝ) + 4 * rejected N + 4 * spill N 4 + slack N ≤
      5.706844817370738608 * H N + pairWave N 4 := by
  have h := B90N09.identity hn (k:=4) (by decide)
  unfold B90N09.clean at h
  norm_num only [Nat.cast_ofNat] at h
  unfold slack
  linarith only [prime_cut hn,h,P13.hpos (above hn)]

#print axioms bad_wave
end Cut

open B90N09 (spill slack mass primeMass)
theorem bad_bound (hn : threshold ≤ N) (he : Even N) :
    2 * (B b170 N:ℝ) + rejected N + (B90N09.mass N - primeMass N) ≤
      5.706844817370738608 * H N := by
  linarith only [prime_cut hn,B90N09.mass_bound hn he,P13.hpos (above hn)]

theorem mass_gap (N : ℕ) : 0 ≤ B90N09.mass N - primeMass N :=
  sub_nonneg.mpr (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    (fun x _ _ => B90N09.rough_nn N x))

def limit (N : ℕ) := 0.408222909987512912 * H N +
  8 * credit N + 4 * rejected N + 4 * spill N 4 + slack N

theorem strict_limit (hn : threshold ≤ N) (he : Even N) : Close91.limit N < limit N := by
  have hs : 0 ≤ slack N := sub_nonneg.mpr (B90N09.mass_bound hn he)
  unfold Close91.limit limit
  linarith only [credit_lb hn he,rejected_nn N,B90N09.spill_nn N 4,hs,P13.hpos (above hn)]

theorem target (hn : threshold ≤ N) (he : Even N) :
    0.051031303006439114 * H N + credit N + rejected N/2 + spill N 4/2 + slack N/8 <
      (D b170 N:ℝ) + pairWave N 4/8 := by
  have h := signed hn he
  rw [P01.split b170,Nat.cast_add] at h
  linarith only [h,bad_wave hn]

theorem forced (hn : threshold ≤ N) (he : Even N)
    (hd : (D b170 N:ℝ) ≤ (3439258:ℝ)/10^12 * H N) :
    0.76438346591978144 * H N + credit N < (B b170 N:ℝ) ∧
    limit N < pairWave N 4 ∧ ¬ Close91.Remaining N := by
  have h := signed hn he
  rw [P01.split b170,Nat.cast_add] at h
  unfold limit
  exact ⟨by linarith only [h,hd],by linarith only [target hn he,hd],
    mt (Close91.point hn he) (not_lt.mpr hd)⟩

def Remaining (N : ℕ) := pairWave N 4 ≤ limit N ∨
  (B b170 N:ℝ) ≤ 0.76438346591978144 * H N + credit N ∨ Close91.Remaining N

theorem point (hn : threshold ≤ N) (he : Even N) (h : Remaining N) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  by_contra! hd
  obtain ⟨hb,hw,hr⟩ := forced hn he hd
  exact h.elim hw.not_ge (fun h' => h'.elim hb.not_ge hr)

theorem printed (h : ∀ N : ℕ, Even N → threshold ≤ N → Remaining N) : Statement312 :=
  fun N he hn => point hn he (h N he hn)

#print axioms bad_bound
#print axioms mass_gap
#print axioms strict_limit
#print axioms target
#print axioms forced
#print axioms printed

theorem log_cut :
    log ((1-0.476131172948410975920)/0.476131172948410975920) ≤ 0.095547933239954167244 := by
  have h := Real.sum_range_sub_log_div_le (x := 1-2*0.476131172948410975920) (by norm_num) 12
  norm_num [sum_range_succ] at h ⊢
  linarith only [(abs_le.mp h).2]

theorem count (hn : threshold ≤ N) (he : Even N) :
    0.00000343925805 * H N < (D 0.90887479529589 N:ℝ) := by
  have h := chen hn he
  rw [P01.split 0.90887479529589, Nat.cast_add] at h
  have h' := A90N09.bad_with_refund hn he (b:=0.90887479529589) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) log_cut
  linarith only [h,h',A90N09.refund_nn hn 0.476131172948410975920,P13.hpos (above hn)]

theorem explicit_count (N : ℕ) (he : Even N) (hn : GoldbachBelowTwo.E 7 14000 ≤ N) :
    (3439258:ℝ)/10^12 * GoldbachBelowTwo.H N <
      (GoldbachBelowTwo.D 0.90887479529589 N:ℝ) := by
  rw [← Nero.e] at hn
  rw [← Nero.d,← Nero.h]
  linarith only [count hn he,P13.hpos (above hn)]

theorem one_plus_1p90887479529589 (N : ℕ) (he : Even N)
    (hn : GoldbachBelowTwo.E 7 14000 ≤ N) : GoldbachBelowTwo.LiLiu 0.90887479529589 N := by
  rw [← Nero.e] at hn
  exact Chen89.standard hn (by norm_num) (count hn he)

#print axioms count
#print axioms explicit_count
#print axioms one_plus_1p90887479529589

theorem public_point (N : ℕ) (he : Even N) (hn : GoldbachBelowTwo.E 7 14000 ≤ N)
    (h : Remaining N) :
    (3439258:ℝ)/10^12 * GoldbachBelowTwo.H N <
      (GoldbachBelowTwo.D GoldbachBelowTwo.b170 N:ℝ) ∧
    GoldbachBelowTwo.LiLiu GoldbachBelowTwo.b170 N := by
  rw [← Nero.e] at hn
  rw [← Nero.h, ← Nero.d]
  have hd := point hn he h
  exact ⟨hd,(Nero.positive b170 N).mp (positive_count (above hn) (by norm_num) hd)⟩

theorem first_strict (hn : threshold ≤ N) (he : Even N) :
    0.00000003184031524 * H N + 6.76311355135144893 * H N +
      (4 * A78N17.plus00 N - 0.721751861167831 * H N)/3 <
    2 * ((V20.survivors N).card:ℝ) - M N Y + (A90N08.pairs N - J12a.bandCount N 0)/3 := by
  have hp := P13.hpos (above hn)
  linarith only [joint hn he,firstGain_nn hn he,pairGain_nn hn he,
    div_nonneg hp.le (log_natCast_nonneg N),hp]

#print axioms first_strict
#print axioms public_point
#print axioms rejected_nn
#print axioms prime_cut

section Small
open B90N16 (spare)
open B90N05 (paid lone extra)
open V04 (size)

/-- Actual semiprimes, including squares; each prime p is counted once. -/
def semi (N : ℕ) (y : ℝ) := (primes N).filter fun p =>
  ∃ r q : ℕ, r.Prime ∧ q.Prime ∧ r ≤ q ∧ N-p = r*q ∧ size N r < y

theorem mark_of_semi {y : ℝ} (h : p ∈ semi N y) :
    Two (N-p) ∧ 0 < marksAt N p y := by
  obtain ⟨_,r,q,hr,hq,ho,hm,hs⟩ := mem_filter.mp h
  refine ⟨Or.inr ⟨r,q,hr,hq,ho,hm⟩,card_pos.mpr ⟨r,mem_filter.mpr ⟨?_,hs⟩⟩⟩
  rw [hm]
  exact Nat.mem_primeFactors.mpr ⟨hr,dvd_mul_right _ _,mul_ne_zero hr.ne_zero hq.ne_zero⟩

theorem semi_spare : semi N ordinary ⊆ spare N := by
  intro p hp
  refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp hp).1,(mark_of_semi hp).1⟩,?_⟩
  intro hc
  have h := (mem_filter.mp (mem_inter.mp hc).1).2.2
  obtain ⟨r,hr⟩ := card_pos.mp (mark_of_semi hp).2
  exact (mem_filter.mp hr).2.not_ge (h r (mem_filter.mp hr).1)

theorem semi_paid (N : ℕ) :
    ((semi N Y).card:ℝ) ≤ ((spare N).card:ℝ) + paid N Y := by
  have hs : semi N Y \ Base57.clean N ⊆ spare N := by
    intro p hp
    obtain ⟨hp,hc⟩ := mem_sdiff.mp hp
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp hp).1,(mark_of_semi hp).1⟩,hc⟩
  have ht : (((semi N Y) ∩ Base57.clean N).card : ℝ) ≤ paid N Y := by
    rw [inter_comm,← filter_mem_eq_inter,← sum_boole,B90N05.paid]
    refine sum_le_sum fun p _ => ?_
    by_cases hp : p ∈ semi N Y
    · obtain ⟨h2,hm⟩ := mark_of_semi hp
      rw [ite_eq_left hp,ite_eq_left h2]
      exact_mod_cast (show 1 ≤ min (marksAt N p Y) 2 by omega)
    rw [ite_eq_right hp]
    exact ite_nonneg (Nat.cast_nonneg _) le_rfl
  have he : (semi N Y \ Base57.clean N).card + (semi N Y ∩ Base57.clean N).card =
      (semi N Y).card := card_sdiff_add_card_inter _ _
  exact (show ((semi N Y).card:ℝ) = _ by rw [← he,Nat.cast_add]).trans_le
    (add_le_add (Nat.cast_le.mpr (card_le_card hs)) ht)

/-- Half a unit below Y, another half below the ordinary sifting cutoff. -/
theorem semi_credit (N : ℕ) :
    (((semi N ordinary).card:ℝ) + (semi N Y).card) / 2 + 2/3 * A78N17.plus00 N +
      returnSum N ≤ credit N := by
  have hx : 0 ≤ extra N := sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hs : ((semi N ordinary).card:ℝ) ≤ (spare N).card :=
    Nat.cast_le.mpr (card_le_card semi_spare)
  unfold credit
  linarith only [hx,hs,semi_paid N,Nat.cast_nonneg (α:=ℝ) (lone N).card]

theorem semi_target (hn : threshold ≤ N) (he : Even N) :
    0.051031303006439114 * H N + (((semi N ordinary).card:ℝ) + (semi N Y).card) / 2 +
      2/3 * A78N17.plus00 N + returnSum N + rejected N/2 + spill N 4/2 + slack N/8 <
      (D b170 N:ℝ) + pairWave N 4/8 := by
  linarith only [target hn he,semi_credit N]

#print axioms semi_credit
#print axioms credit_nn
#print axioms tariff_total
#print axioms semi_target
end Small

section Both
open A90N09 (rate rate_nn edge edge_log)
open GoldbachBelowTwo.Lower170 GoldbachBelowTwo.Lower170.Wire
open GoldbachBelowTwo.Sieve GoldbachBelowTwo.Sieve.Linear

theorem both_refunds (hn : threshold ≤ N) (he : Even N) :
    (B b170 N:ℝ) + (rejected N + A90N09.refund N edge)/2 ≤ 2.853422408685369304 * H N := by
  have hg : primeMass N ≤ ((B90N09.good N).card:ℝ) := by
    rw [← mul_one ((B90N09.good N).card:ℝ),← nsmul_eq_mul,← sum_const]
    refine sum_le_sum fun x _ => ?_
    unfold B90N09.rough siftInd
    split <;> norm_num
  have ha : 0.41175 ≤ edge := by norm_num [edge]
  have ht := mul_le_mul_of_nonneg_left (C89N05.region_card hn ha (by norm_num [edge])) (rate_nn N)
  rw [show rate N * ((2 * log ((1-edge)/edge) + 90 / log N) * ((N:ℝ) / log N)) =
      8.000000000000000016 * (2 * log ((1-edge)/edge) + 90 / log N) * H N by
    unfold rate H; ring] at ht
  have hu : 90 / log N ≤ 90 / 10^40 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (Grid80.tall hn)
  have hp := P13.hpos (above hn)
  linarith only [prime_cut hn,hg,A90N09.prime_charge hn he ha,ht,hp,
    mul_le_mul_of_nonneg_right hu hp.le,mul_le_mul_of_nonneg_right edge_log hp.le]

#print axioms both_refunds
end Both
end Article169.A92N17
