import CalibrationGram051

/-! Discrete calibration without an identification of bases or a square transition matrix.
Only the actual parity of each row and the two measured sign pairs enter here. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
namespace GoldbachBelowTwo.Hydra051.Calibration
open Module
open scoped ComplexConjugate
variable {W ι X Y : Type*} [AddCommGroup W] [Module ℂ W] [Fintype X] [Fintype Y]

def rowParity (u : X → W) (P M : ι → Dual ℂ W) : Prop :=
  ∀ a, (∀ i, M i (u a) = P i (u a)) ∨ (∀ i, M i (u a) = -P i (u a))

private theorem opposite (u : X → W) (P M : ι → Dual ℂ W) (e : rowParity u P M)
    (i j : ι) : gram u (M i) (P j) = gram u (P i) (M j) := by
  apply Finset.sum_congr rfl
  intro a _
  rcases e a with h | h <;> simp [h]

private theorem negative (u : X → W) (P M : ι → Dual ℂ W) (e : rowParity u P M)
    (i j : ι) : gram u (M i) (M j) = gram u (P i) (P j) := by
  apply Finset.sum_congr rfl
  intro a _
  rcases e a with h | h <;> simp [h]

/-- On a discrete Maaß block one does not need one-sided separation, nor an
    orthogonal or independent second family. Both families live in the same space. -/
theorem parity_transfer [FiniteDimensional ℂ W] (u : X → W) (v : Y → W)
    (P M : ι → Dual ℂ W) (eu : rowParity u P M) (ev : rowParity v P M)
    (sep : ∀ w : W, (∀ i, P i w = 0) → (∀ i, M i w = 0) → w = 0)
    (pp : ∀ i j, gram u (P i) (P j) = gram v (P i) (P j))
    (pm : ∀ i j, gram u (P i) (M j) = gram v (P i) (M j)) : gram u = gram v := by
  let L : ι ⊕ ι → Dual ℂ W := Sum.elim P M
  have hs : ∀ w : W, (∀ i, L i w = 0) → w = 0 :=
    fun w h => sep w (fun i => h (.inl i)) (fun i => h (.inr i))
  apply extend_pair L L hs hs
  rintro (i | i) (j | j)
  · exact pp i j
  · exact pm i j
  · exact (opposite u P M eu i j).trans ((pm i j).trans (opposite v P M ev i j).symm)
  · exact (negative u P M eu i j).trans ((pp i j).trans (negative v P M ev i j).symm)

/-- A dual coordinate extracting a row of the reference basis recovers that
    row as a fixed linear combination of the other family at *every* observation. -/
theorem common_coefficients (u : X → W) (v : Y → W) (eq : gram u = gram v)
    (a : X) (d : Dual ℂ W) (ha : d (u a) = 1) (hz : ∀ b, b ≠ a → d (u b) = 0)
    (l : Dual ℂ W) : l (u a) = ∑ b, conj (d (v b)) * l (v b) := by
  change l (u a) = gram v d l
  rw [← eq]
  change l (u a) = ∑ b, conj (d (u b)) * l (u b)
  rw [Finset.sum_eq_single a]
  · simp [ha]
  · intro b _ h
    simp [hz b h]
  · simp

#print axioms parity_transfer
#print axioms common_coefficients
end GoldbachBelowTwo.Hydra051.Calibration
