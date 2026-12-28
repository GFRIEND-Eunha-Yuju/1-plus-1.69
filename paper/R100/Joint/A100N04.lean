import A99N04
import A99N13

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 6000000
open scoped Classical
namespace Article169.A100N04
open Finset Real Tables Angle Pricing Sift A99N04 Charge55
open private Article169.BL03.cutoff from Route55.L03
open private Article169.R66A17.pool_of_live from R66A17
open private Article169.C89N02.old_eq from C89N02
open private Article169.M67.transpose from Article169.M67
variable {N p q : ℕ}

/-- One pivot per positive word. The charges are integer ten-millionths. -/
def fee (i : ℕ) : ℕ :=
  [31698113,39622642,1,1,1,0,1,0,0,0,0,0,0,7924529,7924528,30566038].getD i 0

def rate (i : ℕ) : ℝ := (fee i : ℝ) / 10^7

def pivot (s : List ℕ) : ℕ :=
  if 0 ∈ s then 0 else if 1 ∈ s then 1 else if 15 ∈ s then 15
  else if 14 ∈ s then 14 else if 13 ∈ s then 13 else s.headD 0

theorem table : positive.all (fun s => decide (pivot s ∈ s ∧
    A99N04.eval s ≤ (fee (pivot s) : ℤ))) = true := by decide +kernel

lemma pivot_exists (hn : threshold ≤ N) (hp : p ∈ rows4 N) (hc : cost N p ≠ 0) :
    ∃ q ∈ G19.late N, q ∣ N-p ∧ level N q = pivot (V20.low N (N-p)) ∧ cost N p ≤ rate (level N q) := by
  have hl := (mem_filter.mp hp).1
  have hr := (mem_filter.mp hl).2.1
  have hs := ((geometry hn hp).resolve_left hc).1
  obtain ⟨hi,hu⟩ := of_decide_eq_true (List.all_eq_true.mp table _ hs)
  obtain ⟨hm,ht⟩ := List.mem_filter.mp hi
  obtain ⟨q,hq,hlev⟩ := List.mem_map.mp ((List.mem_insertionSort (· ≤ ·)).mp hm)
  have hf := Nat.mem_primeFactors_iff_mem_primeFactorsList.mpr (List.mem_dedup.mp hq)
  have hpr := Nat.prime_of_mem_primeFactors hf
  have hd := Nat.dvd_of_mem_primeFactors hf
  have hb : level N q < 16 := hlev.symm ▸ of_decide_eq_true ht
  refine ⟨q,mem_filter.mpr ⟨F18.mem_late.mpr ⟨hpr,
    (Article169.BL03.cutoff hn hpr).mpr (hr.2 q hf),
    (F18.low_iff (above hn) hpr).mp hb⟩,
    F11.not_dvd_of_hit (Article169.R66A17.pool_of_live hl) hpr hd⟩,hd,hlev,?_⟩
  have eq : units (V20.low N (N-p)) = A99N04.eval (V20.low N (N-p)) := by
    rw [units,Article169.M67.transpose]
    rfl
  have hpay : 0 ≤ pay (charge N) (N-p) := sum_nonneg fun i _ => charge_nonneg N i _
  rw [cost,W,ite_eq_left hr,V20.units_low,eq,rate,hlev]
  refine max_le ((sub_le_self _ hpay).trans (div_le_div_of_nonneg_right ?_ (by norm_num))) (by positivity)
  exact_mod_cast hu

def bill (N : ℕ) (f : ℕ → ℝ) := ∑ q ∈ G19.late N, rate (level N q) * f q

theorem switched (hn : threshold ≤ N) :
    reduced N (charge N) 4 ≤ bill N (fun q => ((U20.fiber N q).card:ℝ)) := by
  change (∑ p ∈ rows4 N, cost N p) ≤ _
  have hnneg (i : ℕ) : 0 ≤ rate i := by unfold rate; positivity
  unfold bill
  simp only [U20.fiber,mul_comm (rate _),← nsmul_eq_mul,← sum_const,sum_filter]
  rw [sum_comm]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (show rows4 N ⊆ live N from filter_subset _ _) fun p _ _ =>
      sum_nonneg fun q _ => ite_nonneg (hnneg _) le_rfl)
  refine sum_le_sum fun p hp => ?_
  by_cases hc : cost N p = 0
  · rw [hc]
    exact sum_nonneg fun q _ => ite_nonneg (hnneg _) le_rfl
  obtain ⟨q,hq,hd,_,hu⟩ := pivot_exists hn hp hc
  refine le_trans ?_ (single_le_sum (f := fun r => if r ∣ N-p then rate (level N r) else 0)
    (fun r _ => ite_nonneg (hnneg _) le_rfl) hq)
  rwa [ite_eq_left hd]

open private Article169.A94N13.live_le from A94N13

theorem survivor (hn : threshold ≤ N) :
    reduced N (charge N) 4 ≤ bill N (S14.count N) :=
  (switched hn).trans (sum_le_sum fun q _ =>
    mul_le_mul_of_nonneg_left (Article169.A94N13.live_le N q) (by unfold rate; positivity))

open GoldbachBelowTwo.Sieve
open C89N02 (term)
open R70A12 (wide)

lemma small_level (hn : threshold ≤ N) (hq : q ∈ G19.late N) : level N q < 16 := by
  obtain ⟨hpr,_,ht⟩ := F18.mem_late.mp (mem_filter.mp hq).1
  exact (F18.low_iff (above hn) hpr).mpr ht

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
      1.687198592162147627486 := by
  have h : (∑ i ∈ range 16, (fee i : ℚ) / 10^7 * A90N06.budget i) ≤
      1687198592162147627486/10^21 := by decide +kernel
  have hr := (Rat.cast_le (K := ℝ)).mpr h
  push_cast at hr
  exact hr.trans (by norm_num)

lemma cap (hi : q < 16) : rate q ≤ 3.9622642 := by
  have h : ∀ i ∈ range 16, fee i ≤ 39622642 := by decide +kernel
  have hh : (fee q : ℝ) ≤ 39622642 := by exact_mod_cast h q (mem_range.mpr hi)
  unfold rate
  linarith only [hh]


lemma mass (hn : threshold ≤ N) :
    bill N (term N) ≤ 1.687198592162147627486 := by
  rw [by_band hn]
  refine le_trans (sum_le_sum fun i hi => ?_) numeric
  exact mul_le_mul_of_nonneg_left (A90N06.band_mass hn (mem_range.mp hi))
    (by unfold rate; positivity)

lemma late_subset (hn : threshold ≤ N) : G19.late N ⊆ C89N02.marks N := by
  rw [← Article169.C89N02.old_eq hn]
  intro q hq
  obtain ⟨hp,hd,hl,hu⟩ := V04.mem_band.mp hq
  exact V04.mem_band.mpr ⟨hp,hd,hl,hu.trans (by norm_num)⟩

theorem weighted_error (hn : threshold ≤ N) (he : Even N) :
    bill N (excess N (wide N)) ≤ 3.9622642 * (0.000000000000504 * H N) := by
  have h := (sum_le_sum_of_subset_of_nonneg (late_subset hn)
    (f := excess N (wide N)) (fun _ _ _ => abs_nonneg _)).trans (C89N02.fullBV hn he)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 3.9622642))
  rw [mul_sum]
  exact sum_le_sum fun q hq =>
    mul_le_mul_of_nonneg_right (cap (small_level hn hq)) (abs_nonneg _)

theorem sieve (hn : threshold ≤ N) (he : Even N) :
    bill N (S14.count N) ≤ 21.768808937143213 * H N := by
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

theorem rank4_sieve (hn : threshold ≤ N) (he : Even N) :
    reduced N (charge N) 4 ≤ 21.768808937143213 * H N :=
  (survivor hn).trans (sieve hn he)

/-- Each survivor pays one tariff for each distinct prime in the low bands. -/
def incidence (N p : ℕ) : ℝ :=
  ∑ q ∈ G19.late N, if q ∣ N-p then rate (level N q) else 0

def paying (N : ℕ) := (keys N positive).filter fun p => cost N p ≠ 0

/-- Remove every nonpaying row, and every charge except a single pivot
on each paying row, including any duplicate hits of the pivot level. -/
def refund (N : ℕ) : ℝ :=
  (∑ p ∈ V20.survivors N \ paying N, incidence N p) +
    ∑ p ∈ paying N, (incidence N p - rate (pivot (V20.low N (N-p))))

lemma incidence_nn (N p : ℕ) : 0 ≤ incidence N p :=
  sum_nonneg fun _ _ => ite_nonneg (by unfold rate; positivity) le_rfl

lemma exact_pivot (hn : threshold ≤ N) (hp : p ∈ paying N) :
    cost N p ≤ rate (pivot (V20.low N (N-p))) ∧
      rate (pivot (V20.low N (N-p))) ≤ incidence N p := by
  obtain ⟨hk,hc⟩ := mem_filter.mp hp
  obtain ⟨hr,_⟩ := mem_filter.mp hk
  obtain ⟨q,hq,hd,hlev,hu⟩ := pivot_exists hn hr hc
  refine ⟨by rwa [← hlev],?_⟩
  refine le_trans ?_ (single_le_sum (f := fun r => if r ∣ N-p then rate (level N r) else 0)
    (fun _ _ => ite_nonneg (by unfold rate; positivity) le_rfl) hq)
  rw [ite_eq_left hd,hlev]

theorem refund_nn (hn : threshold ≤ N) : 0 ≤ refund N :=
  add_nonneg (sum_nonneg fun _ _ => incidence_nn _ _)
    (sum_nonneg fun _ hp => sub_nonneg.mpr (exact_pivot hn hp).2)

theorem rank4_refund (hn : threshold ≤ N) (he : Even N) :
    reduced N (charge N) 4 + refund N ≤ 21.768808937143213 * H N := by
  have hsub : paying N ⊆ V20.survivors N := by
    intro p hp
    have hl := (mem_filter.mp (mem_filter.mp (mem_filter.mp hp).1).1).1
    exact mem_filter.mpr ⟨Article169.R66A17.pool_of_live hl,(mem_filter.mp hl).2.1⟩
  have hcost : reduced N (charge N) 4 = ∑ p ∈ paying N, cost N p := by
    rw [support hn]
    symm
    refine sum_subset (filter_subset _ _) ?_
    exact fun p hp ho => Classical.byContradiction fun hc => ho (mem_filter.mpr ⟨hp,hc⟩)
  have hbill : bill N (S14.count N) = ∑ p ∈ V20.survivors N, incidence N p := by
    unfold bill incidence
    simp only [S14.count,mul_comm (rate _),← nsmul_eq_mul,← sum_const,sum_filter]
    exact sum_comm
  refine le_trans ?_ (sieve hn he)
  rw [hcost,hbill,← sum_sdiff hsub,refund,add_left_comm,← sum_add_distrib]
  refine add_le_add le_rfl (sum_le_sum fun p hp => ?_)
  linarith only [(exact_pivot hn hp).1]


end Article169.A100N04
