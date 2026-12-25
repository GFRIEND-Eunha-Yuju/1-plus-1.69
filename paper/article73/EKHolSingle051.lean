import EKHolJoint051

/-! A single weight is the difference of two adjacent integer cutoffs. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

open Filter Topology Review207.Budget.Fold.Journal.Book Z216.Fold.Print.T17
namespace GoldbachBelowTwo.Hydra051.FoldPairs.EKBlock

/-- Boundedness of individual terms requires only convergence of the ordered cutoffs. -/
theorem single_bounded (a : Weights false → ℂ)
    (lim : Tendsto (fun j : ℕ => ∑ k ∈ below false j, a k) atTop (𝓝 0)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k, ‖a k‖ ≤ C := by
  let S := fun j : ℕ => ∑ k ∈ below false j, a k
  obtain ⟨B, hB⟩ := lim.norm.bddAbove_range
  have hb (j : ℕ) : ‖S j‖ ≤ B := hB ⟨j, rfl⟩
  have h0 : 0 ≤ B := (norm_nonneg _).trans (hb 0)
  refine ⟨B + B, add_nonneg h0 h0, fun k => ?_⟩
  have hstep : below false (k.val + 1) = insert k (below false k.val) := by
    ext r
    simp only [below, Finset.mem_preimage, Finset.mem_range, Finset.mem_insert]
    constructor
    · intro hr
      by_cases e : r.val = k.val
      · exact Or.inl (Subtype.ext e)
      · exact Or.inr (by omega)
    · rintro (rfl | hr) <;> omega
  have hnot : k ∉ below false k.val := by
    simp [below]
  have hdiff : S (k.val + 1) - S k.val = a k := by
    dsimp only [S]
    rw [hstep, Finset.sum_insert hnot, add_sub_cancel_right]
  rw [← hdiff]
  exact (norm_sub_le _ _).trans (add_le_add (hb (k.val + 1)) (hb k.val))

#print axioms single_bounded
end GoldbachBelowTwo.Hydra051.FoldPairs.EKBlock
