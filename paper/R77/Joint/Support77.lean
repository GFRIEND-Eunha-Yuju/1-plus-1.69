import Surplus77

/-! Price every positive row of rank six or more by unordered triples.
The lower bound on the remaining rows excludes all bad semiprimes. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 16000000
open scoped Classical
namespace Article169.Support77
open Finset Sift BQ16 Tables Base57 Charge55 Filter
open private Article169.BQ12.incl from Route60.Q12
open private Article169.BQ16.side_eq from Route60.Q16
variable {N p : ℕ}

def left (N : ℕ) := (Unified77.free N).filter fun p ↦
  (N-p).primeFactorsList.length ≤ 5 ∧ 0 < score N p + Unified77.side N p
def charge (N : ℕ) := ∑ p ∈ left N, (score N p + Unified77.side N p)
def sideCube (N : ℕ) := ∑ p ∈ Unified77.free N with 6 ≤ (N-p).primeFactorsList.length,
  ((Base60.b N p).choose 3:ℝ)

theorem clean (hn : threshold ≤ N) (hp : p ∈ Unified77.free N) :
    p ∈ Base57.clean N :=
  mem_inter.mpr ⟨Article169.BQ12.incl hn (mem_filter.mp hp).1,
    (mem_filter.mp (mem_filter.mp hp).1).1⟩

theorem price (hn : threshold ≤ N) (hp : p ∈ Unified77.free N) :
    score N p + Unified77.side N p ≤ 0.178 ∧
    score N p + Unified77.side N p <
      1.178 - 0.2945 * ((N-p).primeFactorsList.length:ℝ) + 0.175 * Base60.b N p := by
  have hc := clean hn hp
  have hs := (mem_inter.mp hc).1
  refine ⟨by rw [← Unified77.zero (mem_filter.mp hp).2]; exact Unified77.cap hn hs,?_⟩
  rw [Article169.BQ16.side_eq hs,Nat.cast_add,Unified77.side]
  linarith only [BG09.score_rank hc,Nat.cast_nonneg (α := ℝ) (countAt N p 2)]

theorem geometry (hn : threshold ≤ N) (hp : p ∈ left N) :
    p ∈ primes N ∧ Squarefree (N-p) ∧ ¬ Two (N-p) ∧
    3 ≤ (N-p).primeFactorsList.length ∧ (N-p).primeFactorsList.length ≤ 5 ∧
    (∀ r ∈ (N-p).primeFactors, 0.105 ≤ V04.size N r) ∧
    (N-p).primeFactorsList.length ≤ 3 + Base60.b N p := by
  obtain ⟨hf,hk,ht⟩ := mem_filter.mp hp
  obtain ⟨hl,hz⟩ := mem_filter.mp hf
  obtain ⟨hc,hr,hn2⟩ := mem_filter.mp hl
  have hs := Article169.BQ12.incl hn hl
  refine ⟨(mem_sdiff.mp hc).1,(Exceptions.conditions hc hr).2.2.2.2,hn2,
    (Pricing.live_rank hn hl).1,hk,?_,?_⟩
  · intro r h
    by_contra! hbad
    have he : level N r = 0 := (Q01.level_zero_iff N r).mpr
      (show V04.size N r < 21/200 by linarith only [hbad])
    have hm : 0 ∈ V20.low N (N-p) := by
      rw [V20.low,List.mem_filter,marks,List.mem_insertionSort]
      exact ⟨List.mem_map.mpr ⟨r,List.mem_dedup.mpr ((Nat.mem_primeFactorsList
        (Nat.mem_primeFactors.mp h).2.2).mpr ⟨Nat.prime_of_mem_primeFactors h,
          Nat.dvd_of_mem_primeFactors h⟩),he⟩,by decide⟩
    have h0 : (V20.low N (N-p)).count 0 = 0 := (BN01.band_card hs (by decide : 0 < 16)).symm.trans hz
    exact (List.count_pos_iff.mpr hm).ne' h0
  · have ht' := ht.trans (price hn hf).2
    by_contra! hbad
    have hi : (4:ℝ) + Base60.b N p ≤ (N-p).primeFactorsList.length := by
      exact_mod_cast (show 4 + Base60.b N p ≤ (N-p).primeFactorsList.length by omega)
    linarith only [ht',hi,Nat.cast_nonneg (α := ℝ) (Base60.b N p)]

theorem high (hn : threshold ≤ N) (hp : p ∈ Unified77.free N)
    (hk : 6 ≤ (N-p).primeFactorsList.length) :
    max (score N p + Unified77.side N p) 0 ≤ 0.02775 * ((Base60.b N p).choose 3:ℝ) := by
  obtain ⟨hc,hr⟩ := price hn hp
  have hk' : (6:ℝ) ≤ (N-p).primeFactorsList.length := by exact_mod_cast hk
  refine max_le ?_ (by positivity)
  rcases lt_trichotomy (Base60.b N p) 4 with h|h|h
  · have h3 : (Base60.b N p:ℝ) ≤ 3 := by exact_mod_cast (show Base60.b N p ≤ 3 by omega)
    exact le_trans (by linarith only [hr,hk',h3] : score N p + Unified77.side N p ≤ 0)
      (by positivity)
  · rw [h] at hr ⊢
    norm_num [Nat.choose] at hr ⊢
    linarith only [hr,hk']
  · have h5 : (10:ℝ) ≤ (Base60.b N p).choose 3 := by
      exact_mod_cast (show 10 ≤ (Base60.b N p).choose 3 from Nat.choose_le_choose 3 h)
    linarith only [hc,h5]

theorem separate (hn : threshold ≤ N) :
    Unified77.expense N ≤ charge N + 0.02775 * sideCube N := by
  unfold Unified77.expense charge left sideCube
  rw [sum_filter,sum_filter,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun p hp => ?_
  by_cases h : 6 ≤ (N-p).primeFactorsList.length
  · rw [ite_eq_left h,ite_eq_right (fun hc ↦ (show ¬ (N-p).primeFactorsList.length ≤ 5 by omega) hc.1),
      zero_add]
    exact high hn hp h
  have hk : (N-p).primeFactorsList.length ≤ 5 := by omega
  rw [ite_eq_right h,mul_zero,add_zero]
  by_cases he : 0 < score N p + Unified77.side N p
  · rw [ite_eq_left ⟨hk,he⟩,max_eq_left he.le]
  rw [ite_eq_right (fun h ↦ he h.2),max_eq_right (le_of_not_gt he)]

theorem charge_upper (hn : threshold ≤ N) :
    charge N ≤ 0.178 * (left N).card := by
  refine (sum_le_sum (s := left N) fun p hp ↦ (price hn (mem_filter.mp hp).1).1).trans ?_
  rw [sum_const,nsmul_eq_mul,mul_comm]

theorem cube_upper (hn : threshold ≤ N) (he : Even N) :
    sideCube N ≤ 0.072298438099715 * H N + 12 * totalErr N := by
  refine le_trans ?_ (B76N18.cube_upper hn he)
  exact sum_le_sum_of_subset_of_nonneg
    (fun _ hp ↦ Article169.BQ12.incl hn (mem_filter.mp (mem_filter.mp hp).1).1)
    (fun _ _ _ ↦ Nat.cast_nonneg _)

#print axioms geometry
#print axioms separate
end Article169.Support77
