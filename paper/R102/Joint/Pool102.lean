import FifthMargin
import A101N09

/-! A common upper sieve on ranks five through seven. Each prime incurs
the larger of the two tariffs only once. Outside the purchased regions
keep just the positive part of the difference on each row. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
open scoped Classical
namespace Article169.Pool102
open Finset Real Tables Angle Pricing Sift Charge55
open A99N04 (cost)
open A101N09 (fullRows rowsAt)
open private Article169.R66A17.pool_of_live from R66A17
variable {N p q : ℕ}

def fee (i : ℕ) := max (FifthRows.fee i) (A101N09.fee i)
def rate (i : ℕ) : ℝ := (fee i:ℝ) / 10^7
def bill (N : ℕ) (f : ℕ → ℝ) := ∑ q ∈ G19.late N, rate (level N q) * f q
def inc (N p : ℕ) :=
  ∑ q ∈ G19.late N, if q ∣ N-p then rate (level N q) else 0
lemma rate_nn (i : ℕ) : 0 ≤ rate i := by unfold rate; positivity

lemma dominates (N p : ℕ) :
    FifthRows.incidence N p ≤ inc N p ∧ A101N09.inc N p ≤ inc N p := by
  constructor
  · refine sum_le_sum fun q _ => ?_
    split
    · exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (le_max_left _ _)) (by norm_num)
    exact le_rfl
  refine sum_le_sum fun q _ => ?_
  split
  · exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (le_max_right _ _)) (by norm_num)
  exact le_rfl

open GoldbachBelowTwo.Sieve
open C89N02 (term)
open R70A12 (wide)

lemma mass (hn : threshold ≤ N) : bill N (term N) ≤ 1.813375698748326248109 := by
  have ht : (∑ i ∈ range 16, (fee i : ℚ) / 10^7 * A90N06.budget i) ≤
      1813375698748326248109/1000000000000000000000 := by decide +kernel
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
    bill N (excess N (wide N)) ≤ 10.0754716 * (0.000000000000504 * H N) := by
  have h := (sum_le_sum_of_subset_of_nonneg (A100N04.late_subset hn)
    (f := excess N (wide N)) (fun _ _ _ ↦ abs_nonneg _)).trans (C89N02.fullBV hn he)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 10.0754716))
  rw [mul_sum]
  refine sum_le_sum fun q hq ↦ mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  have hcap : ∀ i ∈ range 16, fee i ≤ 100754716 := by decide +kernel
  have hu : (fee (level N q):ℝ) ≤ 100754716 := by
    exact_mod_cast hcap _ (mem_range.mpr (A100N04.small_level hn hq))
  unfold rate
  linarith only [hu]

theorem sieve (hn : threshold ≤ N) (he : Even N) :
    bill N (S14.count N) ≤ 23.396788795757 * H N := by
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


def tail (N : ℕ) := fullRows N 6 ∪ fullRows N 7
def group (N : ℕ) := FifthRows.rows5 N ∪ tail N
def shortfall (f : ℕ → ℕ → ℝ) (N p : ℕ) := max 0 (cost N p - f N p)
def returned (f : ℕ → ℕ → ℝ) (N : ℕ) :=
  (∑ p ∈ V20.survivors N \ group N, f N p) +
    ∑ p ∈ group N, max 0 (f N p - cost N p)
def due (f : ℕ → ℕ → ℝ) (N : ℕ) := ∑ p ∈ tail N, shortfall f N p

lemma subset (N : ℕ) : group N ⊆ V20.survivors N := by
  intro p hp
  have hl : p ∈ live N := by
    rcases mem_union.mp hp with h|h
    · exact (mem_filter.mp h).1
    rcases mem_union.mp h with h|h <;> exact (mem_filter.mp h).1
  exact mem_filter.mpr ⟨Article169.R66A17.pool_of_live hl,(mem_filter.mp hl).2.1⟩

lemma disj5 (N : ℕ) : Disjoint (FifthRows.rows5 N) (tail N) := by
  refine disjoint_left.mpr fun p hp h => ?_
  have h5 := (mem_filter.mp hp).2
  rcases mem_union.mp h with h|h <;> have := (mem_filter.mp h).2 <;> omega

lemma disj67 (N : ℕ) : Disjoint (fullRows N 6) (fullRows N 7) := by
  refine disjoint_left.mpr fun p hp h => ?_
  have h6 := (mem_filter.mp hp).2
  have h7 := (mem_filter.mp h).2
  omega

lemma balance (N : ℕ) (f : ℕ → ℕ → ℝ)
    (h5 : ∀ p ∈ FifthRows.rows5 N, cost N p ≤ f N p) :
    Rank101.last N + returned f N = (∑ p ∈ V20.survivors N, f N p) + due f N := by
  have hx : Rank101.last N = ∑ p ∈ group N, cost N p := by
    unfold Rank101.last group
    rw [show Ico 5 8 = ({5,6,7} : Finset ℕ) by decide,sum_union (disj5 N),
      tail,sum_union (disj67 N)]
    norm_num [sum_insert]
    rfl
  have hzero : ∑ p ∈ FifthRows.rows5 N, shortfall f N p = 0 :=
    sum_eq_zero fun p hp => max_eq_left (sub_nonpos.mpr (h5 p hp))
  have ho : due f N = ∑ p ∈ group N, shortfall f N p := by
    rw [group,sum_union (disj5 N),hzero,zero_add];rfl
  rw [hx,returned,ho,← sum_sdiff (subset N),← add_assoc,add_comm _ (∑ p ∈ _ \ _, _),
      add_assoc,add_assoc,← sum_add_distrib,← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro p _
  unfold shortfall
  rcases le_total (cost N p) (f N p) with h|h
  · rw [max_eq_right (sub_nonneg.mpr h), max_eq_left (sub_nonpos.mpr h)];ring
  rw [max_eq_left (sub_nonpos.mpr h), max_eq_right (sub_nonneg.mpr h)];ring

lemma full (N : ℕ) : (∑ p ∈ V20.survivors N, inc N p) = bill N (S14.count N) := by
  unfold bill inc
  simp only [S14.count,mul_comm (rate _),← nsmul_eq_mul,← sum_const,sum_filter]
  exact sum_comm

lemma residual (hn : threshold ≤ N) :
    due inc N ≤ A101N09.remCost N 6 + A101N09.remCost N 7 := by
  have aux (i : ℕ) (ht : (A101N09.region i).all A101N09.cert = true) :
      (∑ p ∈ fullRows N i, shortfall inc N p) ≤ A101N09.remCost N i := by
    rw [← sum_sdiff (show rowsAt N i ⊆ fullRows N i from filter_subset _ _),
      sum_eq_zero (s:=rowsAt N i) (fun p hp =>
        (show shortfall inc N p = 0 from max_eq_left (sub_nonpos.mpr
          ((A101N09.local_price hn hp ht).trans (dominates N p).2)))),add_zero]
    apply sum_le_sum
    intro p _
    exact max_le (le_max_right _ _) (sub_le_self _ (sum_nonneg fun _ _ =>
      ite_nonneg (rate_nn _) le_rfl))
  rw [due,tail,sum_union (disj67 N)]
  exact add_le_add (aux _ A101N09.six) (aux _ A101N09.seven)

#print axioms balance
#print axioms residual
#print axioms sieve
end Article169.Pool102
