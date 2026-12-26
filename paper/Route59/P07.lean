import Route59.Base59

/-! Bound the full signed contribution of repeated anchors by a weighted
ordered pair count, retaining both logarithmic sizes. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace Article169.BP07
open Finset Anchor57 Base57 BM19
variable {N p : ℕ}

private def price (N : ℕ) (x : ℕ × ℕ) : ℝ :=
  V04.size N x.1 + V04.size N x.2 - 0.1165

private theorem nonneg (N p : ℕ) :
    0 ≤ ∑ x ∈ (start N p).offDiag, price N x := by
  refine sum_nonneg fun x hx => ?_
  obtain ⟨ha,hb,_⟩ := mem_offDiag.mp hx
  have hl := (start_size ha).1
  have hr := (start_size hb).1
  unfold Sift.ordinary at hl hr
  unfold price
  linarith only [hl,hr]

/-- Each orientation pays for one copy of the boosted summand. -/
private theorem point (hn : threshold ≤ N) (hp : p ∈ V20.survivors N)
    (hk : 2 ≤ (start N p).card) :
    boosted N p ≤ ∑ x ∈ (start N p).offDiag, price N x := by
  have hlt : p < N := by
    rw [R55.survivors_eq hn] at hp
    have hpool := (mem_filter.mp hp).1
    exact mem_range.mp (mem_filter.mp (mem_filter.mp hpool).1).1
  rcases hk.eq_or_lt with h | h
  · calc
      boosted N p = ∑ _x ∈ (start N p).offDiag, (0.4725 - cost N p) := by
        rw [boosted,sum_const,nsmul_eq_mul,offDiag_card,← h]
      _ ≤ _ := by
        refine sum_le_sum fun x hx => ?_
        obtain ⟨ha,hb,hab⟩ := mem_offDiag.mp hx
        have hs : ({x.1,x.2} : Finset ℕ) ⊆ (N-p).primeFactors :=
          insert_subset (start_subset hlt ha) (singleton_subset_iff.mpr (start_subset hlt hb))
        have hc : (∑ q ∈ ({x.1,x.2} : Finset ℕ), pay N q) ≤ cost N p :=
          sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => le_max_left _ _
        rw [sum_pair hab,start_pay ha,start_pay hb] at hc
        unfold price
        linarith only [hc]
  · exact (boosted_negative hlt h).le.trans (nonneg N p)

/-- Count the same incidences first by ordered pair, then by survivor. -/
private theorem exchange (N : ℕ) :
    (∑ x ∈ pairs N 0, price N x * actual N x) =
      ∑ p ∈ V20.survivors N, ∑ x ∈ (start N p).offDiag, price N x := by
  calc
    _ = ∑ x ∈ pairs N 0, ∑ p ∈ V20.survivors N,
        if x.1 ∣ N-p ∧ x.2 ∣ N-p then price N x else 0 := by
      refine sum_congr rfl fun x hx => ?_
      rw [BM13.actual_of_pair hx,mul_sum]
      simp only [mul_ite,mul_one,mul_zero]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun p _ => ?_
      have h : (pairs N 0).filter (fun x => x.1 ∣ N-p ∧ x.2 ∣ N-p) =
          (start N p).offDiag := by
        ext x
        simp only [pairs,start,mem_filter,mem_product,mem_offDiag]
        tauto
      rw [← sum_filter,h]

theorem multi (hn : threshold ≤ N) :
    Base59.multi N ≤ ∑ x ∈ Anchor57.pairs N 0,
      (V04.size N x.1 + V04.size N x.2 - 0.1165) * Anchor57.actual N x := by
  have hs : (clean N).filter (fun p => 2 ≤ (start N p).card) ⊆ V20.survivors N :=
    fun _ hp => (mem_inter.mp (mem_filter.mp hp).1).1
  refine le_trans ?_ (exchange N).symm.le
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs fun p _ _ => nonneg N p)
  exact sum_le_sum fun _ hp => point hn (hs hp) (mem_filter.mp hp).2

end Article169.BP07
