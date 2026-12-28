import Wide6B0
import Wide6B1
import Wide6B2
import Wide6B3
import Wide6B4
import Wide6B5
import Wide6B6
import Wide6B7
import Wide6B8
import Wide6B9
import Wide6B10
import Wide6B11
import Wide7B0
import Wide7B1
import Wide7B2
import Wide7B3
import Wide7B4
import Wide7B5
import Wide7B6
import Wide7B7
import Wide7B8
import Wide7B9
import Wide7B10
import Wide7B11
import WideCover
import Gap102

/-! All rank-six and rank-seven labels. The same nonnegative tariff
dominates rank five, so a single upper sieve covers the full three ranks.
The last statement still needs a lower bound on unused charges. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 1024
open scoped Classical
namespace Article169.Wide102
open Finset Real Tables Angle Pricing Sift Charge55
open A99N04 (cost)
open A101N09 (fullRows)
open private Article169.R66A17.pool_of_live from R66A17
open private Article169.M67.transpose from Article169.M67
variable {N p q : ℕ}

theorem rank6 (b : ℕ) (hb : b < 12) : Checked 6 b := by
  interval_cases b
  · exact certificate6B0
  · exact certificate6B1
  · exact certificate6B2
  · exact certificate6B3
  · exact certificate6B4
  · exact certificate6B5
  · exact certificate6B6
  · exact certificate6B7
  · exact certificate6B8
  · exact certificate6B9
  · exact certificate6B10
  · exact certificate6B11

theorem rank7 (b : ℕ) (hb : b < 12) : Checked 7 b := by
  interval_cases b
  · exact certificate7B0
  · exact certificate7B1
  · exact certificate7B2
  · exact certificate7B3
  · exact certificate7B4
  · exact certificate7B5
  · exact certificate7B6
  · exact certificate7B7
  · exact certificate7B8
  · exact certificate7B9
  · exact certificate7B10
  · exact certificate7B11

def rate (i : ℕ) : ℝ := (fee i:ℝ) / 10^7
def bill (N : ℕ) (f : ℕ → ℝ) := ∑ q ∈ G19.late N, rate (level N q) * f q
def inc (N p : ℕ) :=
  ∑ q ∈ G19.late N, if q ∣ N-p then rate (level N q) else 0
lemma rate_nn (i : ℕ) : 0 ≤ rate i := by unfold rate; positivity


theorem five (hn : threshold ≤ N) (hp : p ∈ FifthRows.rows5 N) :
    cost N p ≤ inc N p := by
  refine (FifthRows.support FifthFees.check hn hp).1.trans ?_
  have h : ∀ j ∈ range 16, FifthRows.fee j ≤ fee j := by decide +kernel
  refine sum_le_sum fun q hq => ?_
  split
  · exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (h _ (mem_range.mpr
      (A100N04.small_level hn hq)))) (by norm_num)
  exact le_rfl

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


theorem charge_row (hn : threshold ≤ N) {i : ℕ} (hi : i = 6 ∨ i = 7)
    (hp : p ∈ fullRows N i) : cost N p ≤ inc N p := by
  obtain ⟨hl,hr⟩ := mem_filter.mp hp
  have hc : ∀ b < 12, Checked i b := by
    rcases hi with rfl|rfl
    · exact rank6
    exact rank7
  have hh := check_all (by omega : 2 ≤ i) hc ((Z18.live_labels_iff hn hl).mpr hr)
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

open GoldbachBelowTwo.Sieve
open C89N02 (term)
open R70A12 (wide)

lemma mass (hn : threshold ≤ N) : bill N (term N) ≤ 3.564591015507299167222 := by
  have ht : (∑ i ∈ range 16, (fee i : ℚ) / 10^7 * A90N06.budget i) ≤
      3564591015507299167222/1000000000000000000000 := by decide +kernel
  have hr := (Rat.cast_le (K := ℝ)).mpr ht
  push_cast at hr
  have hm : ∀ q ∈ G19.late N, level N q ∈ range 16 :=
    fun _ hq ↦ mem_range.mpr (A100N04.small_level hn hq)
  rw [bill,← sum_fiberwise_of_maps_to hm]
  refine le_trans ?_ (hr.trans_eq (by norm_num))
  refine sum_le_sum fun i hi ↦ ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (A90N06.band_mass hn (mem_range.mp hi))
    (rate_nn i))
  rw [mul_sum]
  exact le_of_eq (sum_congr rfl fun q hq ↦ by rw [(mem_filter.mp hq).2]; rfl)

lemma discrepancy (hn : threshold ≤ N) (he : Even N) :
    bill N (excess N (wide N)) ≤ 8.1185984 * (0.000000000000504 * H N) := by
  have h := (sum_le_sum_of_subset_of_nonneg (A100N04.late_subset hn)
    (f := excess N (wide N)) (fun _ _ _ ↦ abs_nonneg _)).trans (C89N02.fullBV hn he)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 8.1185984))
  rw [mul_sum]
  refine sum_le_sum fun q hq ↦ mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  have hcap : ∀ i ∈ range 16, fee i ≤ 81185984 := by decide +kernel
  have hu : (fee (level N q):ℝ) ≤ 81185984 := by
    exact_mod_cast hcap _ (mem_range.mpr (A100N04.small_level hn hq))
  unfold rate
  linarith only [hu]

theorem sieve (hn : threshold ≤ N) (he : Even N) :
    bill N (S14.count N) ≤ 45.991563243421 * H N := by
  have hm : 0 ≤ BE11.base N :=
    mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  have ht : bill N (S14.count N) ≤
      bill N (term N) * BE11.base N + bill N (excess N (wide N)) := by
    unfold bill
    rw [sum_mul,← sum_add_distrib]
    refine sum_le_sum fun q hq ↦ ?_
    rw [mul_assoc,← mul_add]
    exact mul_le_mul_of_nonneg_left
      (C89N02.upper_test hn he (Prime55.facts hn hq).1) (rate_nn _)
  have hl : 0 < log N := by linarith only [K15.huge hn]
  have hc : 0 < CN N := by linarith only [Sector.cn N]
  have hb := (mul_le_mul_of_nonneg_left (R70A12.density hn he) (BL01.mass_nonneg N)).trans
    (mul_le_mul_of_nonneg_right (R66A03.mass_le hn) (by positivity))
  have hh : BE11.base N ≤ (1.000000000001 * 12.902339439024) * H N := by
    refine hb.trans_eq ?_
    unfold H
    ring
  linarith only [ht,mul_le_mul_of_nonneg_right (mass hn) hm,hh,
    discrepancy hn he,P13.hpos (above hn)]



def refund (N : ℕ) := Pool102.returned inc N

theorem refund_nn (N : ℕ) : 0 ≤ refund N :=
  add_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ => ite_nonneg (rate_nn _) le_rfl)
    (sum_nonneg fun _ _ => le_max_left _ _)

theorem no_residual (hn : threshold ≤ N) : Pool102.due inc N = 0 := by
  refine sum_eq_zero fun p hp => max_eq_left (sub_nonpos.mpr ?_)
  rcases mem_union.mp hp with h|h
  · exact charge_row hn (Or.inl rfl) h
  exact charge_row hn (Or.inr rfl) h

theorem joint (hn : threshold ≤ N) (he : Even N) :
    Rank101.last N + refund N ≤ 45.991563243421 * H N := by
  have h := Pool102.balance N inc (fun _ hp => five hn hp)
  rw [no_residual hn,add_zero] at h
  have eq : (∑ p ∈ V20.survivors N, inc N p) = bill N (S14.count N) := by
    unfold bill inc
    simp only [S14.count,mul_comm (rate _),← nsmul_eq_mul,← sum_const,sum_filter]
    exact sum_comm
  exact h.trans_le (eq.trans_le (sieve hn he))

theorem upper (hn : threshold ≤ N) (he : Even N) :
    Rank101.last N ≤ 45.991563243421 * H N :=
  (le_add_of_nonneg_right (refund_nn N)).trans (joint hn he)

def balance (N : ℕ) := Rank102.available N + refund N - 45.991563243421 * H N

theorem margin (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N + (balance N - A102N17.tally N) / 18 < (D b170 N:ℝ) := by
  unfold balance
  linarith only [Rank102.margin hn he,joint hn he,(A102N17.estimates hn).1]

theorem forced (hn : threshold ≤ N) (he : Even N)
    (h : (D b170 N:ℝ) ≤ 3439258/10^12 * H N) :
    balance N < A102N17.tally N := by
  linarith only [margin hn he,h]

theorem article (h : ∀ N : ℕ, Even N → threshold ≤ N →
    A102N17.tally N ≤ balance N) : Statement312 := by
  intro N he hn
  linarith only [margin hn he,h N he hn]


def credit (N : ℕ) := Rank101.credits N + A102N13.recovered N +
  Rank102.rebate3 N + Rank102.rebate4 N + refund N

theorem net_margin (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N + (credit N - A102N17.tally N -
      40.5517268551932695855203206823921908964431 * H N) / 18 < (D b170 N:ℝ) := by
  have h := margin hn he
  unfold balance Rank102.available at h
  unfold credit
  linarith only [h]

theorem sufficient (h : ∀ N : ℕ, Even N → threshold ≤ N →
    A102N17.tally N + 40.5517268551932695855203206823921908964431 * H N ≤ credit N) :
    Statement312 := by
  intro N he hn
  linarith only [net_margin hn he,h N he hn]

#print axioms net_margin
#print axioms sufficient

#print axioms no_residual
#print axioms joint
#print axioms upper
#print axioms margin
#print axioms article
end Article169.Wide102
