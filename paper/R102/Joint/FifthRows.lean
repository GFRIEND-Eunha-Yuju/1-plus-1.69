import FifthFees

/-! A finer rank-five tariff. The certificate is a concrete Boolean test. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 10000000
open scoped Classical
namespace Article169.FifthRows
open Finset Real Tables Angle Pricing Sift Charge55
open A99N04 (cost lowKey)
open private Article169.M67.transpose from Article169.M67
variable {N p q : ℕ}


open FifthFees (Checked)
def fee (i : ℕ) := if i < 16 then FifthFees.fee i + 2 else 0

lemma mono (s : List ℕ) : (s.map FifthFees.fee).sum ≤ (s.map fee).sum := by
  have h : ∀ i, FifthFees.fee i ≤ fee i := by
    intro i
    by_cases hi : i < 16
    · simp [fee,hi]
    have hz : FifthFees.fee i = 0 := by
      unfold FifthFees.fee
      apply List.getD_eq_default
      simp; omega
    rw [hz]
    exact Nat.zero_le _
  induction s with
  | nil => exact le_rfl
  | cons i t ih =>
    simp only [List.map_cons,List.sum_cons]
    exact Nat.add_le_add (h i) ih

open private Article169.BL03.cutoff from Route55.L03
open private Article169.R66A17.pool_of_live from R66A17
open private Article169.A94N13.live_le from A94N13

def rows5 (N : ℕ) := (live N).filter fun p ↦ (N-p).primeFactorsList.length = 5
def rate (i : ℕ) : ℝ := (fee i : ℝ) / 10^7
def bill (N : ℕ) (f : ℕ → ℝ) := ∑ q ∈ G19.late N, rate (level N q) * f q
def incidence (N p : ℕ) :=
  ∑ q ∈ G19.late N, if q ∣ N-p then rate (level N q) else 0

lemma rate_nn (i : ℕ) : 0 ≤ rate i := by unfold rate; positivity

lemma factor_sum (N m : ℕ) :
    (((marks N m).map fee).sum:ℝ) / 10^7 =
      ∑ q ∈ m.primeFactors, rate (level N q) := by
  unfold marks
  rw [((List.perm_insertionSort (· ≤ ·) _).map fee).sum_eq,List.map_map]
  rw [← List.sum_toFinset _ (List.nodup_dedup _),List.toFinset_dedup,Nat.toFinset_factors,
    Nat.cast_sum,sum_div]
  rfl

lemma charged (hn : threshold ≤ N) (hp : p ∈ live N) :
    (((marks N (N-p)).map fee).sum:ℝ) / 10^7 ≤ incidence N p := by
  rw [factor_sum,incidence]
  let F := (N-p).primeFactors.filter fun q ↦ level N q < 16
  have sub : F ⊆ G19.late N := by
    intro q hq
    obtain ⟨hm,hu⟩ := mem_filter.mp hq
    have hpr := Nat.prime_of_mem_primeFactors hm
    exact mem_filter.mpr ⟨F18.mem_late.mpr ⟨hpr,
      (Article169.BL03.cutoff hn hpr).mpr ((mem_filter.mp hp).2.1.2 q hm),
      (F18.low_iff (above hn) hpr).mp hu⟩,
      F11.not_dvd_of_hit (Article169.R66A17.pool_of_live hp) hpr
        (Nat.dvd_of_mem_primeFactors hm)⟩
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f:=fun q ↦
    if q ∣ N-p then rate (level N q) else 0) sub fun q _ _ ↦ ite_nonneg (rate_nn _) le_rfl)
  have eq : (∑ q ∈ F, rate (level N q)) =
      ∑ q ∈ (N-p).primeFactors, rate (level N q) := by
    refine sum_subset (filter_subset _ _) fun q hq he ↦ ?_
    have hu : ¬ level N q < 16 := fun h ↦ he (mem_filter.mpr ⟨hq,h⟩)
    have hz : fee (level N q) = 0 := by
      unfold fee
      exact ite_eq_right hu
    simp [rate,hz]
  rw [← eq]
  exact sum_le_sum fun q hq ↦ le_of_eq
    (ite_eq_left (Nat.dvd_of_mem_primeFactors (mem_filter.mp hq).1)).symm



theorem support (hc : Checked) (hn : threshold ≤ N) (hp : p ∈ rows5 N) :
    cost N p ≤ incidence N p ∧
    (cost N p ≤ 0.0000002 ∨ ((V20.low N (N-p)).length = 4 ∧ cost N p ≤ 5.7169811)) := by
  obtain ⟨hl,h5⟩ := mem_filter.mp hp
  have ht := List.all_eq_true.mp (show (Z18.labels 5).all FifthFees.test = true from hc)
    _ ((Z18.live_labels_iff hn hl).mpr h5)
  have eq : A99N04.eval (lowKey (marks N (N-p))) = units (marks N (N-p)) := by
    rw [V20.units_low,units,Article169.M67.transpose]
    rfl
  have hi := charged hn hl
  have hpay : 0 ≤ pay (charge N) (N-p) := sum_nonneg fun i _ ↦ charge_nonneg N i _
  have hn0 : 0 ≤ incidence N p := sum_nonneg fun _ _ ↦ ite_nonneg (rate_nn _) le_rfl
  unfold FifthFees.test at ht
  dsimp only at ht
  rw [eq] at ht
  rw [cost,W,ite_eq_left (mem_filter.mp hl).2.1]
  split at ht
  · rename_i h
    have hu : (units (marks N (N-p)):ℝ) ≤ 2 := by exact_mod_cast h
    have hm : (2:ℕ) ≤ ((marks N (N-p)).map fee).sum := by
      obtain ⟨he,hb,hb'⟩ := X08.budget hl
      have hv := A101N07.price_length _ hb
      have heq : (marks N (N-p)).length = 5 := he.trans h5
      have hlow : 0 < (lowKey (marks N (N-p))).length := by omega
      obtain ⟨i,hi⟩ := List.exists_mem_of_length_pos hlow
      obtain ⟨hmem,hlt⟩ := List.mem_filter.mp hi
      refine le_trans ?_ (List.le_sum_of_mem (List.mem_map_of_mem (f:=fee) hmem))
      simp [fee,of_decide_eq_true hlt]
    have hh : (2:ℝ) ≤ (((marks N (N-p)).map fee).sum:ℝ) := by exact_mod_cast hm
    exact ⟨max_le (by linarith only [hi,hu,hh,hpay]) hn0,
      Or.inl (max_le (by linarith only [hu,hpay]) (by norm_num))⟩
  obtain ⟨hlen,hu,hsum⟩ := of_decide_eq_true ht
  have hb : (units (marks N (N-p)):ℝ) ≤ 57169811 := by exact_mod_cast hu
  have h' : (units (marks N (N-p)):ℝ) ≤ (((marks N (N-p)).map fee).sum:ℝ) := by
    have hI := (Int.cast_le (R:=ℝ)).mpr (hsum.trans (Int.ofNat_le.mpr (mono _)))
    rw [Int.cast_natCast] at hI
    exact hI
  exact ⟨max_le (by linarith only [h',hi,hpay]) hn0,
    Or.inr ⟨hlen,max_le (by linarith only [hb,hpay]) (by norm_num)⟩⟩

open GoldbachBelowTwo.Sieve
open C89N02 (term)
open R70A12 (wide)

lemma mass (hn : threshold ≤ N) : bill N (term N) ≤ 0.811983389179318249098 := by
  have ht : (∑ i ∈ range 16, (fee i : ℚ) / 10^7 * A90N06.budget i) ≤
      405991694589659124549/500000000000000000000 := by decide +kernel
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
    bill N (excess N (wide N)) ≤ 1.6698116 * (0.000000000000504 * H N) := by
  have h := (sum_le_sum_of_subset_of_nonneg (A100N04.late_subset hn)
    (f := excess N (wide N)) (fun _ _ _ ↦ abs_nonneg _)).trans (C89N02.fullBV hn he)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 1.6698116))
  rw [mul_sum]
  refine sum_le_sum fun q hq ↦ mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  have hcap : ∀ i ∈ range 16, fee i ≤ 16698116 := by decide +kernel
  have hu : (fee (level N q):ℝ) ≤ 16698116 := by
    exact_mod_cast hcap _ (mem_range.mpr (A100N04.small_level hn hq))
  unfold rate
  linarith only [hu]

theorem sieve (hn : threshold ≤ N) (he : Even N) :
    bill N (S14.count N) ≤ 10.476485306053 * H N := by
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

def refund (N : ℕ) := ∑ p ∈ V20.survivors N \ rows5 N, incidence N p

lemma refund_nn (N : ℕ) : 0 ≤ refund N :=
  sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ ite_nonneg (rate_nn _) le_rfl

theorem rank5_refund (hc : Checked)
    (hn : threshold ≤ N) (he : Even N) :
    reduced N (charge N) 5 + refund N ≤ 10.476485306053 * H N := by
  have sub : rows5 N ⊆ V20.survivors N := by
    intro p hp
    have hl := (mem_filter.mp hp).1
    exact mem_filter.mpr ⟨Article169.R66A17.pool_of_live hl,(mem_filter.mp hl).2.1⟩
  have eq : bill N (S14.count N) = ∑ p ∈ V20.survivors N, incidence N p := by
    unfold bill incidence
    simp only [S14.count,mul_comm (rate _),← nsmul_eq_mul,← sum_const,sum_filter]
    exact sum_comm
  refine le_trans ?_ (sieve hn he)
  rw [eq,← sum_sdiff sub,add_comm]
  exact add_le_add le_rfl (sum_le_sum (s:=rows5 N) fun p hp ↦ (support hc hn hp).1)


#print axioms support
#print axioms sieve
#print axioms rank5_refund
end Article169.FifthRows
