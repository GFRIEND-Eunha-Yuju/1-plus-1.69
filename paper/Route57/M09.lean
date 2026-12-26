import Route57.Anchor57

/-! Upper bounds for the anchored mass. Only the short complements need
a uniform weight bound after the positive clean terms have been selected. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1800000
open scoped Classical

namespace Article169.BM09
open Finset Anchor57

variable {N : ℕ}

private theorem sum_cap (hw : ∀ p ∈ V20.survivors N, weight N p ≤ 0.265)
    {s : Finset ℕ} (hs : s ⊆ V20.survivors N) :
    (∑ p ∈ s, weight N p) ≤ 0.265 * (s.card : ℝ) := by
  calc
    _ ≤ ∑ _p ∈ s, (0.265 : ℝ) := sum_le_sum fun p hp => hw p (hs hp)
    _ = _ := by rw [sum_const, nsmul_eq_mul, mul_comm]

theorem survivors_subset (N : ℕ) : survivors N ⊆ V20.survivors N :=
  fun _ hp => (mem_inter.mp (mem_filter.mp hp).1).1

/-- Retain the positive clean weights. The omitted survivors outside
the clean set cost at most the cap times the exceptional count. -/
theorem mass_clean (hn : threshold ≤ N)
    (hw : ∀ p ∈ V20.survivors N, weight N p ≤ 0.265) :
    Anchor57.mass N ≤ (∑ p ∈ survivors N, weight N p) + 0.265 * (H N / 10^107) := by
  have hc : Base57.clean N ⊆ V20.survivors N := inter_subset_left
  have hr : V20.survivors N \ Base57.clean N ⊆ Exceptions.removed N := by
    intro p hp
    obtain ⟨hs, hout⟩ := mem_sdiff.mp hp
    have hpr : p ∈ primes N := (mem_filter.mp (mem_filter.mp hs).1).1
    exact by_contra fun he => hout (mem_inter.mpr ⟨hs, mem_sdiff.mpr ⟨hpr, he⟩⟩)
  have he := (sum_cap hw (s := V20.survivors N \ Base57.clean N) sdiff_subset).trans
    (mul_le_mul_of_nonneg_left ((Nat.cast_le.mpr (card_le_card hr)).trans
      (Exceptions.removed_card hn)) (by norm_num))
  rw [sum_sdiff_eq_sub hc] at he
  have hpos : (∑ p ∈ Base57.clean N, weight N p) ≤ ∑ p ∈ survivors N, weight N p := by
    rw [survivors, sum_filter]
    refine sum_le_sum fun p _ => ?_
    split
    · exact le_rfl
    · exact le_of_not_gt ‹¬ 0 < weight N p›
  unfold Anchor57.mass
  linarith only [he, hpos]

private theorem error_le (hn : threshold ≤ N) :
    0.265 * (H N / 10^107) ≤ H N / 10^107 :=
  mul_le_of_le_one_left ((Nat.cast_nonneg _).trans (Exceptions.removed_card hn)) (by norm_num)

theorem mass (hn : threshold ≤ N)
    (hw : ∀ p ∈ V20.survivors N, Anchor57.weight N p ≤ 0.265) :
    Anchor57.mass N ≤ 0.265 * ((Anchor57.survivors N).card : ℝ) + H N / 10^107 :=
  (mass_clean hn hw).trans (add_le_add (sum_cap hw (survivors_subset N)) (error_le hn))

/-- Clean survivors of rank at most two satisfy the specified ratio
as soon as the ratio test holds on two-factor complements. -/
theorem short_subset (hn : threshold ≤ N)
    (hfit : ∀ p ∈ survivors N, Two (N-p) → Fits b170 (N-p)) :
    (survivors N).filter (fun p => (N-p).primeFactorsList.length ≤ 2) ⊆
      (primes N).filter (fun p => Fits b170 (N-p)) := by
  intro p hp
  obtain ⟨hs, hlen⟩ := mem_filter.mp hp
  obtain ⟨hv, hc⟩ := mem_inter.mp (mem_filter.mp hs).1
  refine mem_filter.mpr ⟨(mem_sdiff.mp hc).1, hfit p hs ?_⟩
  by_contra ht
  have hlive : p ∈ Angle.live N := mem_filter.mpr ⟨hc, (mem_filter.mp hv).2, ht⟩
  exact (Pricing.live_rank hn hlive).1.not_gt (Nat.lt_succ_of_le hlen)

/-- Keep both higher ranks at their exact weights, including all anchor choices. -/
theorem survivors_sum (hlen : ∀ p ∈ survivors N, (N-p).primeFactorsList.length ≤ 4) :
    (∑ p ∈ survivors N, weight N p) =
      (∑ p ∈ (survivors N).filter (fun p => (N-p).primeFactorsList.length ≤ 2), weight N p) +
        charge N 3 + charge N 4 := by
  unfold charge bad
  rw [sum_filter, sum_filter, sum_filter, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun p hp => ?_
  have hl := hlen p hp
  split_ifs <;> first | omega | ring

/-- The balance has no separate high-sector term. The exceptional allowance
is scaled by the same cap as each individual weight. -/
theorem balance_sharp (hn : threshold ≤ N)
    (hw : ∀ p ∈ V20.survivors N, weight N p ≤ 0.265)
    (hlen : ∀ p ∈ survivors N, (N-p).primeFactorsList.length ≤ 4)
    (hfit : ∀ p ∈ survivors N, Two (N-p) → Fits b170 (N-p)) :
    Anchor57.mass N ≤ 0.265 * (D b170 N : ℝ) + charge N 3 + charge N 4 +
      0.265 * (H N / 10^107) := by
  refine (mass_clean hn hw).trans ?_
  rw [survivors_sum hlen]
  have hc := card_le_card (short_subset hn hfit)
  exact add_le_add (add_le_add (add_le_add
    ((sum_cap hw ((filter_subset _ _).trans (survivors_subset N))).trans
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hc) (by norm_num))) le_rfl) le_rfl) le_rfl

theorem balance (hn : threshold ≤ N)
    (hw : ∀ p ∈ V20.survivors N, Anchor57.weight N p ≤ 0.265)
    (hlen : ∀ p ∈ Anchor57.survivors N, (N-p).primeFactorsList.length ≤ 4)
    (hfit : ∀ p ∈ Anchor57.survivors N, Two (N-p) → Fits b170 (N-p)) :
    Anchor57.mass N ≤ 0.265 * (D b170 N : ℝ) + Anchor57.charge N 3 +
      Anchor57.charge N 4 + H N / 10^107 :=
  (balance_sharp hn hw hlen hfit).trans (add_le_add le_rfl (error_le hn))

end Article169.BM09
