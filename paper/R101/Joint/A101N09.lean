import A100N04
import High100

/-! One shared tariff for the disjoint sixth and seventh ranks. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 400000
set_option maxHeartbeats 18000000
open scoped Classical
namespace Article169.A101N09
open Finset Real Tables Angle Pricing Sift Charge55
open A99N04 (lowKey cost)
open A100N04 (small_level late_subset)
open private Article169.R66A17.pool_of_live from R66A17
open private Article169.M67.transpose from Article169.M67
open private Article169.A94N13.live_le from A94N13
open GoldbachBelowTwo.Sieve
open C89N02 (term)
open R70A12 (wide)
variable {N p q : ℕ}

def fee (i : ℕ) : ℕ :=
  [0,0,0,100754716,74393531,19245285].getD i 0

def rate (i : ℕ) : ℝ := (fee i:ℝ) / 10^7
def start (i : ℕ) := if i = 6 then 4 else 3
def region (i : ℕ) := (X01.enum Z18.lowerPrice i 18384000 (start i)).filter
  fun xs => decide (18384000 ≤ (xs.map (Z18.upperPrice i)).sum)
def cert (s : List ℕ) : Bool :=
  let t := lowKey s
  decide (A99N04.eval t ≤ ((t.map fee).sum : ℤ))

set_option maxHeartbeats 1500000000 in
theorem six : (region 6).all cert = true := by decide +kernel

set_option maxHeartbeats 1500000000 in
theorem seven : (region 7).all cert = true := by decide +kernel

#print axioms six
#print axioms seven


def inc (N p : ℕ) : ℝ :=
   ∑ q ∈ G19.late N, if q ∣ N-p then rate (level N q) else 0

lemma inc_eq (hn : threshold ≤ N) (hp : p ∈ live N) :
    inc N p = (((V20.low N (N-p)).map fee).sum:ℝ) / 10^7 := by
  have hr := (mem_filter.mp hp).2.1
  have hs : (N-p).primeFactors.filter (fun r => r ∈ Thin.latePrimes N) =
      (G19.late N).filter (fun r => r ∣ N-p) := by
    ext r
    rw [mem_filter,mem_filter,G19.late,F11.eligible,mem_filter]
    constructor
    · rintro ⟨hm,hl⟩
      have hd := Nat.dvd_of_mem_primeFactors hm
      exact ⟨⟨hl,F11.not_dvd_of_hit (Article169.R66A17.pool_of_live hp)
        (Nat.prime_of_mem_primeFactors hm) hd⟩,hd⟩
    · rintro ⟨⟨hl,_⟩,hd⟩
      exact ⟨Nat.mem_primeFactors.mpr ⟨(mem_filter.mp (mem_sdiff.mp hl).1).2,
        hd,(zero_lt_one.trans hr.1).ne'⟩,hl⟩
  have he := ((F09.low_perm hn hr).map fee).sum_eq
  rw [hs,List.map_map,← List.sum_toFinset _ (Finset.nodup_toList _),Finset.toList_toFinset] at he
  rw [inc,← sum_filter,he,Nat.cast_sum,Finset.sum_div]
  rfl

def bill (N : ℕ) (f : ℕ → ℝ) := ∑ q ∈ G19.late N, rate (level N q) * f q

def fullRows (N i : ℕ) := (live N).filter fun p => (N-p).primeFactorsList.length = i

def rowsAt (N i : ℕ) := (fullRows N i).filter fun p => ∀ j ∈ marks N (N-p), start i ≤ j
def remCost (N i : ℕ) := ∑ p ∈ fullRows N i \ rowsAt N i, cost N p
theorem split_cost (N i : ℕ) :
    reduced N (charge N) i = remCost N i + ∑ p ∈ rowsAt N i, cost N p :=
  (sum_sdiff (f:=cost N) (show rowsAt N i ⊆ fullRows N i from filter_subset _ _)).symm
theorem local_price (hn : threshold ≤ N) {i : ℕ} (hp : p ∈ rowsAt N i)
    (ht : (region i).all cert = true) : cost N p ≤ inc N p := by
  obtain ⟨hf0,hmin⟩ := mem_filter.mp hp
  obtain ⟨hl,hr⟩ := mem_filter.mp hf0
  obtain ⟨hs,he,hb,hc,hu'⟩ := Z18.labels_iff.mp ((Z18.live_labels_iff hn hl).mpr hr)
  have hx : marks N (N-p) ∈ region i := List.mem_filter.mpr
    ⟨X01.mem_enum hs he (fun j hj => ⟨hmin j hj,hb j hj⟩) hc Z18.lower_mono,decide_eq_true hu'⟩
  have hh := List.all_eq_true.mp ht _ hx
  have hu : units (V20.low N (N-p)) ≤ (((V20.low N (N-p)).map fee).sum : ℤ) := by
    rw [units,Article169.M67.transpose]
    exact of_decide_eq_true hh
  have hv : (units (V20.low N (N-p)):ℝ) ≤ (((V20.low N (N-p)).map fee).sum:ℝ) :=
    by
      have h := Int.cast_le (R:=ℝ) |>.mpr hu
      rw [Int.cast_natCast] at h
      exact h
  have hf : 0 ≤ pay (charge N) (N-p) := sum_nonneg fun j _ => charge_nonneg N j _
  rw [cost,W,ite_eq_left (mem_filter.mp hl).2.1,V20.units_low,inc_eq hn hl]
  exact max_le ((sub_le_self _ hf).trans (div_le_div_of_nonneg_right hv (by norm_num))) (by positivity)

theorem combined (hn : threshold ≤ N) (h6 : (region 6).all cert = true)
    (h7 : (region 7).all cert = true) :
    (∑ p ∈ rowsAt N 6, cost N p) + (∑ p ∈ rowsAt N 7, cost N p) ≤ bill N (S14.count N) := by
  have hd : Disjoint (rowsAt N 6) (rowsAt N 7) := by
    refine disjoint_left.mpr fun p hp hq => ?_
    have h := (mem_filter.mp (mem_filter.mp hp).1).2
    have g := (mem_filter.mp (mem_filter.mp hq).1).2
    omega
  have hs : rowsAt N 6 ∪ rowsAt N 7 ⊆ live N := union_subset ((filter_subset _ _).trans (filter_subset _ _)) ((filter_subset _ _).trans (filter_subset _ _))
  have hi : ∀ j, 0 ≤ rate j := fun j => by unfold rate; positivity
  change (∑ p ∈ rowsAt N 6, cost N p) + (∑ p ∈ rowsAt N 7, cost N p) ≤ _
  rw [← sum_union hd]
  refine le_trans (b := ∑ p ∈ live N, inc N p) ?_ ?_
  · refine le_trans (sum_le_sum (g:=inc N) fun p hp => ?_)
      (sum_le_sum_of_subset_of_nonneg hs fun q _ _ =>
        sum_nonneg fun r _ => ite_nonneg (hi _) le_rfl)
    exact (mem_union.mp hp).elim (fun h => local_price hn h h6) (fun h => local_price hn h h7)
  · unfold inc
    rw [sum_comm]
    refine sum_le_sum fun q _ => ?_
    refine le_trans (b:=rate (level N q) * ((U20.fiber N q).card:ℝ)) ?_
      (mul_le_mul_of_nonneg_left (Article169.A94N13.live_le N q) (hi _))
    rw [U20.fiber,mul_comm,← nsmul_eq_mul,← sum_const,sum_filter]

theorem by_band (hn : threshold ≤ N) (f : ℕ → ℝ) :
    bill N f = ∑ i ∈ range 16, rate i * ∑ q ∈ J12a.band N i, f q := by
  have hm : ∀ q ∈ G19.late N, level N q ∈ range 16 :=
    fun q hq => mem_range.mpr (small_level hn hq)
  rw [bill,← sum_fiberwise_of_maps_to hm]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun q hq => by rw [(mem_filter.mp hq).2]

lemma numeric :
    (∑ i ∈ range 16, rate i * (A90N06.budget i : ℝ)) ≤
      1.258714784156016669253 := by
  have h : (∑ i ∈ range 16, (fee i : ℚ) / 10^7 * A90N06.budget i) ≤
      1258714784156016669253/10^21 := by decide +kernel
  have hr := (Rat.cast_le (K := ℝ)).mpr h
  push_cast at hr
  exact hr.trans (by norm_num)

lemma cap (hi : q < 16) : rate q ≤ 10.0754716 := by
  have h : ∀ i ∈ range 16, fee i ≤ 100754716 := by decide +kernel
  have hh : (fee q : ℝ) ≤ 100754716 := by exact_mod_cast h q (mem_range.mpr hi)
  unfold rate
  linarith only [hh]


lemma mass (hn : threshold ≤ N) :
    bill N (term N) ≤ 1.258714784156016669253 := by
  rw [by_band hn]
  refine le_trans (sum_le_sum fun i hi => ?_) numeric
  exact mul_le_mul_of_nonneg_left (A90N06.band_mass hn (mem_range.mp hi))
    (by unfold rate; positivity)

theorem weighted_error (hn : threshold ≤ N) (he : Even N) :
    bill N (excess N (wide N)) ≤ 10.0754716 * (0.000000000000504 * H N) := by
  have h := (sum_le_sum_of_subset_of_nonneg (late_subset hn)
    (f := excess N (wide N)) (fun _ _ _ => abs_nonneg _)).trans (C89N02.fullBV hn he)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 10.0754716))
  rw [mul_sum]
  exact sum_le_sum fun q hq =>
    mul_le_mul_of_nonneg_right (cap (small_level hn hq)) (abs_nonneg _)

theorem sieve (hn : threshold ≤ N) (he : Even N) :
    bill N (S14.count N) ≤ 16.240368 * H N := by
  have hm : 0 ≤ BE11.base N :=
    mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  have ht : bill N (S14.count N) ≤
      bill N (term N) * BE11.base N + bill N (excess N (wide N)) := by
    unfold bill
    rw [sum_mul,← sum_add_distrib]
    refine sum_le_sum fun q hq => ?_
    rw [mul_assoc,← mul_add]
    exact mul_le_mul_of_nonneg_left
      (C89N02.upper_test hn he (Prime55.facts hn hq).1) (by unfold rate; positivity)
  have hl : 0 < log N := by linarith only [K15.huge hn]
  have hc : 0 < CN N := by linarith only [Sector.cn N]
  have hb := (mul_le_mul_of_nonneg_left (R70A12.density hn he) (BL01.mass_nonneg N)).trans
    (mul_le_mul_of_nonneg_right (R66A03.mass_le hn) (by positivity))
  have hh : BE11.base N ≤ (1.000000000001 * 12.902339439024) * H N := by
    refine hb.trans_eq ?_
    unfold H
    ring
  have h := (mul_le_mul_of_nonneg_right (mass hn) hm).trans
    (mul_le_mul_of_nonneg_left hh (by norm_num))
  linarith only [ht,h,weighted_error hn he,P13.hpos (above hn)]


theorem bound (hn : threshold ≤ N) (he : Even N) :
    reduced N (charge N) 6 + reduced N (charge N) 7 ≤ remCost N 6 + remCost N 7 + 16.240368 * H N := by
  rw [split_cost N 6,split_cost N 7]
  linarith only [combined hn six seven,sieve hn he]

theorem debt (hn : threshold ≤ N) (he : Even N) :
    A99N13.tailDebt N ≤ reduced N (charge N) 4 + reduced N (charge N) 5 +
      remCost N 6 + remCost N 7 + 15.185105654161319368715195143899014414248 * H N := by
  have h := A99N13.rank_eq N
  unfold Rows93.ranks at h
  rw [show Ico 3 8 = ({3,4,5,6,7} : Finset ℕ) by decide] at h
  norm_num [sum_insert] at h
  linarith only [h,bound hn he]

#print axioms bound
#print axioms debt

end Article169.A101N09
