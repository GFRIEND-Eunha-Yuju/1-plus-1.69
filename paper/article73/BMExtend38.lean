import EndJournal37

/-! Realize the prescribed critical-line values without a regularity assumption at poles. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
noncomputable section
open scoped Classical UpperHalfPlane
open Filter GoldbachBelowTwo.V7Port.Spectral Review208

namespace GoldbachBelowTwo.Hydra051.Bridge38

/-- Choose one meromorphic representative per point, retaining the entire convergence
half-plane and using the canonical regularized value on the critical line. -/
theorem realize {q : ℕ} (S : Review205.Seeds q)
    (he : ∀ p : ℍ, ∃ g, ExtendsHalf (Review205.heightSeries S.val p) g) :
    ∃ E : Series, (∀ p, ExtendsHalf (Review205.heightSeries S.val p) (E p)) ∧
      ∀ (t : ℝ) (p : ℍ), E p (spectral t) = Review205.wave critical S t p := by
  choose g hg using he
  let E : Series := fun p s ↦ if s.re = 1 / 2 then regularize (g p) s else g p s
  refine ⟨E, ?_, ?_⟩
  · intro p
    refine ⟨(hg p).1.congr_codiscreteWithin ?_ isOpen_univ, ?_⟩
    · filter_upwards [(hg p).1.analyticAt_mem_codiscreteWithin] with s hs
      dsimp only [E]
      split
      · exact (regularize_at (hg p).1 hs).symm
      · rfl
    · intro s
      have hne : s.val.re ≠ 1 / 2 := ne_of_gt (lt_trans (by norm_num : (1 : ℝ) / 2 < 1) s.2)
      simpa only [E, ite_eq_right hne] using (hg p).2 s
  · intro t p
    have hre : (spectral t).re = 1 / 2 := by simp [spectral]
    dsimp only [E]
    rw [ite_eq_left hre]
    exact (critical_eq (hg p) t).symm

#print axioms realize
end GoldbachBelowTwo.Hydra051.Bridge38
