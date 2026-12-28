import High100
import A100N04
import Article169.Z18
import Article169.M67
import Article169.M69

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 10000000
open scoped Classical
namespace Article169.A101N07
open Finset Real Tables Angle Pricing Sift Charge55
open A99N04 (cost lowKey)
open private Article169.M67.transpose from Article169.M67
variable {N p q : ℕ}

open private Article169.M69.bin Article169.M69.envelope Article169.M69.part
  Article169.M69.check₁ Article169.M69.check₂ Article169.M69.check₃
  Article169.M69.part_le Article169.M69.fourth_le Article169.M69.sub_map
  Article169.M69.regroup Article169.M69.fourth Article169.M69.coeff
  Article169.M69.pair Article169.M69.upper Article169.M69.mem_words
  Article169.M69.words from Article169.M69
open M69

def tariff (i : ℕ) : ℕ := [105849057,90000002,45056603,18377359,42264151].getD i 0
def fee (i : ℕ) : ℕ := if i < 16 then tariff (Article169.M69.bin i) else 0

lemma price_length (s : List ℕ) (hb : ∀ i ∈ s, i < 25) :
    338 * s.length ≤ (s.map X08.pr).sum + 238 * (lowKey s).length := by
  induction s with
  | nil => simp
  | cons i s ih =>
    have hi := hb i (by simp)
    have h := ih fun j hj ↦ hb j (by simp [hj])
    unfold lowKey at *
    simp only [List.length_cons,List.map_cons,List.sum_cons,List.filter_cons]
    by_cases he : i < 16
    · have hp : 100 ≤ X08.pr i := X08.pr_mono 0 i (Nat.zero_le _) hi
      simp [he]
      omega
    have hp : 338 ≤ X08.pr i := X08.pr_mono 16 i (by omega) hi
    simp [he]
    omega

lemma envelope5 {s : List ℕ} (hs : s.Pairwise (· ≤ ·)) (hb : ∀ i ∈ s, i < 16)
    (hl : 3 ≤ s.length) (hu : s.length ≤ 5) :
    units s ≤ (((s.map Article169.M69.bin).map tariff).sum:ℤ) := by
  have hm : (s.map Article169.M69.bin).Pairwise (· ≤ ·) := by
    rw [List.pairwise_map]
    refine hs.imp fun {i j} hij ↦ ?_
    unfold Article169.M69.bin
    split_ifs <;> omega
  have hc : ∀ i ∈ s.map Article169.M69.bin, i < 5 := by
    intro i hi
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hi
    unfold Article169.M69.bin
    split_ifs <;> decide
  have h4 : Article169.M69.part Article169.M69.coeff s 4 ≤ Article169.M69.part Article169.M69.fourth (s.map Article169.M69.bin) 4 := by
    rw [Article169.M69.part,Article169.M69.part,Article169.M69.sub_map,List.map_map]
    exact List.sum_le_sum fun k hk ↦ Article169.M69.fourth_le k (List.mem_sublistsLen.mp hk).2
  have hh : units s ≤ Article169.M69.envelope (s.map Article169.M69.bin) :=
    (Article169.M69.regroup s hb).trans (add_le_add (add_le_add (add_le_add (add_le_add le_rfl
      (Article169.M69.part_le hs hb 1 Article169.M69.coeff Article169.M69.upper Article169.M69.check₁)) (Article169.M69.part_le hs hb 2 Article169.M69.pair Article169.M69.upper Article169.M69.check₂))
      (Article169.M69.part_le hs hb 3 Article169.M69.coeff Article169.M69.upper Article169.M69.check₃)) h4)
  have ht : ∀ n ∈ [3,4,5], (Article169.M69.words 5 n).all (fun t ↦
      decide (Article169.M69.envelope t ≤ ((t.map tariff).sum:ℤ))) = true := by decide +kernel
  have hw := Article169.M69.mem_words (by decide : 5 ≤ 25) hm (List.length_map (f:=Article169.M69.bin)) hc
  exact hh.trans (of_decide_eq_true (List.all_eq_true.mp (ht s.length (by simp; omega)) _ hw))


lemma map_fee (s : List ℕ) : (((lowKey s).map Article169.M69.bin).map tariff).sum = (s.map fee).sum := by
  induction s with
  | nil => rfl
  | cons i s ih =>
    unfold lowKey at *
    simp only [List.map_map] at ih ⊢
    by_cases h : i < 16 <;> simp [fee,h,ih]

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


lemma classify (hn : threshold ≤ N) (hp : p ∈ rows5 N) : cost N p ≤ incidence N p := by
  obtain ⟨hl,h5⟩ := mem_filter.mp hp
  obtain ⟨he,hb,hu⟩ := X08.budget hl
  have hv := price_length _ hb
  have heq : (marks N (N-p)).length = 5 := he.trans h5
  have hlow : 3 ≤ (lowKey (marks N (N-p))).length := by omega
  have hs : (V20.low N (N-p)).Pairwise (· ≤ ·) :=
    (List.pairwise_insertionSort (· ≤ ·) _).sublist List.filter_sublist
  have h := envelope5 hs (fun _ hi ↦ of_decide_eq_true (List.mem_filter.mp hi).2)
    hlow ((List.length_filter_le _ _).trans heq.le)
  change units (V20.low N (N-p)) ≤ ((((lowKey (marks N (N-p))).map Article169.M69.bin).map tariff).sum:ℤ) at h
  rw [← V20.units_low,map_fee] at h
  have h' := (Int.cast_le (R:=ℝ)).mpr h
  rw [Int.cast_natCast] at h'
  have hi := charged hn hl
  have hpay : 0 ≤ pay (charge N) (N-p) := sum_nonneg fun i _ ↦ charge_nonneg N i _
  rw [cost,W,ite_eq_left (mem_filter.mp hl).2.1]
  exact max_le (by linarith only [hi,h',hpay]) (sum_nonneg fun _ _ ↦ ite_nonneg (rate_nn _) le_rfl)

open GoldbachBelowTwo.Sieve
open C89N02 (term)
open R70A12 (wide)

lemma mass (hn : threshold ≤ N) : bill N (term N) ≤ 7.55801791660519 := by
  have ht : (∑ i ∈ range 16, (fee i : ℚ) / 10^7 * A90N06.budget i) ≤
      755801791660519/10^14 := by decide +kernel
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
    bill N (excess N (wide N)) ≤ 10.5849057 * (0.000000000000504 * H N) := by
  have h := (sum_le_sum_of_subset_of_nonneg (A100N04.late_subset hn)
    (f := excess N (wide N)) (fun _ _ _ ↦ abs_nonneg _)).trans (C89N02.fullBV hn he)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 10.5849057))
  rw [mul_sum]
  refine sum_le_sum fun q hq ↦ mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  have hcap : ∀ i ∈ range 16, fee i ≤ 105849057 := by decide +kernel
  have hu : (fee (level N q):ℝ) ≤ 105849057 := by
    exact_mod_cast hcap _ (mem_range.mpr (A100N04.small_level hn hq))
  unfold rate
  linarith only [hu]

theorem sieve (hn : threshold ≤ N) (he : Even N) :
    bill N (S14.count N) ≤ 97.516112647 * H N := by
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

theorem rank5_refund
    (hn : threshold ≤ N) (he : Even N) :
    reduced N (charge N) 5 + refund N ≤ 97.516112647 * H N := by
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
  exact add_le_add le_rfl (sum_le_sum (s:=rows5 N) fun p hp ↦ classify hn hp)

theorem rank5_sieve (hn : threshold ≤ N) (he : Even N) :
    reduced N (charge N) 5 ≤ 97.516112647 * H N :=
  (le_add_of_nonneg_right (refund_nn N)).trans (rank5_refund hn he)

#print axioms classify
#print axioms rank5_refund
#print axioms rank5_sieve

end Article169.A101N07
