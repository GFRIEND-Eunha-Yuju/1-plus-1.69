import Route59.Base59

/-! The ordered pair budget on a clean complement with three first-band
divisors saves 0.561 in addition to the negative weight of at least 0.288.
Further triples and triples outside the clean set are accounted for separately. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 16384
open scoped Classical
namespace Article169.BP14
open Finset Anchor57 Base57 BM19
variable {N p : ℕ}

def many (N : ℕ) := (clean N).filter fun p => 3 ≤ (start N p).card

def cleanTriples (N : ℕ) := ∑ p ∈ clean N, ((start N p).card.choose 3 : ℝ)

private theorem cap (hn : threshold ≤ N) (hp : p ∈ V20.survivors N) :
    (start N p).card ≤ 11 := by
  obtain ⟨hu,hr⟩ := mem_filter.mp hp
  obtain ⟨ha,hb⟩ := mem_filter.mp (mem_filter.mp hu).1
  have hm := Nat.sub_lt (hb.pos.trans (mem_range.mp ha)) hb.pos
  rw [BN01.card hn hp]
  exact List.count_le_length.trans ((List.length_filter_le _ _).trans
    (Q05.marks_length (tower_facts.2.1.trans hn) hm hr))

/-- For k ≥ 2 the anchor floor alone saves 0.283 k (k - 2). The rank
floor improves this at k = 10, 11. At k = 11 the saving is 29.722 on
165 triples, leaving 28.873 for the 164 triples beyond the first. -/
private theorem numeric {k : ℕ} {c : ℝ} (hk : k ≤ 11) (h : 2 ≤ k)
    (hf : (k : ℝ) * 0.1895 ≤ c) (hr : (k : ℝ) * 0.2945 - 1 ≤ c) :
    (k : ℝ) * (0.4725 - c) + 0.849 * (if 3 ≤ k then (1:ℝ) else 0) +
      28.873 / 164 * ((k.choose 3 : ℝ) - (if 3 ≤ k then 1 else 0)) ≤
        0.0935 * ((k * k - k : ℕ) : ℝ) := by
  interval_cases k <;> norm_num [Nat.choose] at hf hr ⊢ <;> linarith only [hf,hr]

private theorem point (hn : threshold ≤ N) (hp : p ∈ clean N) :
    (if 2 ≤ (start N p).card then boosted N p else 0) +
      0.849 * (if 3 ≤ (start N p).card then (1:ℝ) else 0) +
      28.873 / 164 * (((start N p).card.choose 3 : ℝ) -
        (if 3 ≤ (start N p).card then 1 else 0)) ≤
      0.0935 * ((start N p).offDiag.card : ℝ) := by
  rw [offDiag_card]
  by_cases h : 2 ≤ (start N p).card
  · rw [ite_eq_left h,boosted]
    obtain ⟨hs,hc⟩ := mem_inter.mp hp
    have hlt := (Exceptions.conditions hc (mem_filter.mp hs).2).2.1
    refine numeric (cap hn hs) h (start_cost hlt (card_pos.mp (by omega))).le ?_
    have hl : ((start N p).card : ℝ) ≤ (N-p).primeFactorsList.length := by
      rw [← (BG19.clean_sizes hp).1]
      exact Nat.cast_le.mpr (card_le_card (start_subset hlt))
    have hb := BG02.score_lt hn hp
    unfold score y at hb
    linarith only [hb,hl]
  have ht : (start N p).card < 3 := by omega
  rw [ite_eq_right h,ite_eq_right ht.not_ge,Nat.choose_eq_zero_of_lt ht]
  simp only [Nat.cast_zero,sub_zero,mul_zero,add_zero]
  positivity

private theorem clean_bound (hn : threshold ≤ N) :
    Base59.multi N + 0.849 * ((many N).card : ℝ) +
        28.873 / 164 * (cleanTriples N - ((many N).card : ℝ)) ≤
      0.0935 * ∑ p ∈ clean N, ((start N p).offDiag.card : ℝ) := by
  rw [Base59.multi,sum_filter,many,← sum_boole,cleanTriples,← sum_sub_distrib,
    mul_sum,mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
  exact sum_le_sum fun _ hp => point hn hp

/-- Even without a clean weight, the ordered pairs pay for each triple
at rate 0.187 / 3 since each pair has at most nine possible extensions. -/
private theorem outside (hn : threshold ≤ N) :
    0.187 / 3 * (Base58.triples N - cleanTriples N) ≤
      0.0935 * (block N 0 - ∑ p ∈ clean N, ((start N p).offDiag.card : ℝ)) := by
  have sub : clean N ⊆ V20.survivors N := inter_subset_left
  rw [Base58.triples,cleanTriples,BN07.block_eq,← sum_sdiff_eq_sub sub,
    ← sum_sdiff_eq_sub sub,mul_sum,mul_sum]
  refine sum_le_sum fun p hp => ?_
  have tab : ∀ i : Fin 12, 2 * i.val.choose 3 ≤ 3 * (i.val * i.val - i.val) := by
    decide +kernel
  rw [offDiag_card]
  have ht : 2 * ((start N p).card.choose 3 : ℝ) ≤
      3 * (((start N p).card * (start N p).card - (start N p).card : ℕ) : ℝ) := by
    exact_mod_cast tab ⟨_,Nat.lt_succ_of_le (cap hn (mem_sdiff.mp hp).1)⟩
  linarith only [ht]

theorem triple_bounds (N : ℕ) :
    ((many N).card : ℝ) ≤ cleanTriples N ∧ cleanTriples N ≤ Base58.triples N := by
  constructor
  · rw [many,← sum_boole,cleanTriples]
    refine sum_le_sum fun p _ => ?_
    split
    · rename_i h
      exact_mod_cast (show 1 ≤ (start N p).card.choose 3 from Nat.choose_pos h)
    · exact Nat.cast_nonneg _
  · exact sum_le_sum_of_subset_of_nonneg (show clean N ⊆ V20.survivors N from inter_subset_left)
      (fun _ _ _ => Nat.cast_nonneg _)

/-- Retain all third-moment savings, distinguishing the two supports. -/
theorem rebate_third (hn : threshold ≤ N) :
    Base59.multi N + 0.849 * ((many N).card : ℝ) +
      28.873 / 164 * (cleanTriples N - ((many N).card : ℝ)) +
      0.187 / 3 * (Base58.triples N - cleanTriples N) ≤ 0.0935 * block N 0 := by
  linarith only [clean_bound hn,outside hn]

/-- A version using only the original third moment and the clean count. -/
theorem rebate_pool (hn : threshold ≤ N) :
    Base59.multi N + 0.849 * ((many N).card : ℝ) +
      0.187 / 3 * (Base58.triples N - ((many N).card : ℝ)) ≤ 0.0935 * block N 0 := by
  linarith only [rebate_third hn,(triple_bounds N).1]

theorem rebate_sharp (hn : threshold ≤ N) :
    Base59.multi N + 0.849 * (((Base57.clean N).filter fun p =>
      3 ≤ (Anchor57.start N p).card).card : ℝ) ≤ 0.0935 * Anchor57.block N 0 := by
  change Base59.multi N + 0.849 * ((many N).card : ℝ) ≤ 0.0935 * block N 0
  obtain ⟨h₁,h₂⟩ := triple_bounds N
  linarith only [rebate_pool hn,h₁,h₂]

theorem rebate (hn : threshold ≤ N) :
    Base59.multi N + 0.288 * (((Base57.clean N).filter fun p =>
      3 ≤ (Anchor57.start N p).card).card : ℝ) ≤ 0.0935 * Anchor57.block N 0 := by
  exact le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (by norm_num : (0.288:ℝ) ≤ 0.849) (Nat.cast_nonneg _))) (rebate_sharp hn)

end Article169.BP14
