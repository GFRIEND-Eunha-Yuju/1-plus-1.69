import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 125000
noncomputable section
open MeasureTheory Filter Topology Set
namespace GoldbachBelowTwo.Hydra051.Independent
namespace R17
namespace N13

variable {F : ℝ → ℂ}

/-- A compact set meets only finitely many shifted integer translates of the support. -/
private theorem finite_shifts (hF : HasCompactSupport F) (a : ℝ) {K : Set ℝ}
    (hK : IsCompact K) : {k : ℤ | ∃ x ∈ K, F (x + k + a) ≠ 0}.Finite := by
  let T := (fun p : ℝ × ℝ ↦ p.1 - p.2 - a) '' (tsupport F ×ˢ K)
  have hT : IsCompact T :=
    (hF.isCompact.prod hK).image ((continuous_fst.sub continuous_snd).sub continuous_const)
  refine (mem_cofinite.mp (Int.tendsto_coe_cofinite hT.compl_mem_cocompact)).subset ?_
  rintro k ⟨x, hx, hne⟩ hout
  change (k : ℝ) ∉ T at hout
  exact hout ⟨(x + k + a, x), ⟨subset_tsupport F hne, hx⟩,
    show x + k + a - x - a = (k : ℝ) by ring⟩

/-- One finite set of shifts suffices for all points of the closed unit interval. -/
theorem window (hF : HasCompactSupport F) (a : ℝ) :
    ∃ S : Finset ℤ, ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ k : ℤ, k ∉ S → F (x + k + a) = 0 := by
  have h := finite_shifts hF a (K := Set.Icc (0 : ℝ) 1) isCompact_Icc
  refine ⟨h.toFinset, ?_⟩
  intro x hx k hk
  by_contra hne
  exact hk (h.mem_toFinset.mpr ⟨x, hx, hne⟩)

/-- At any point only finitely many integer shifts give a nonzero value. -/
theorem finite_at (hF : HasCompactSupport F) (x a : ℝ) :
    {k : ℤ | F (x + k + a) ≠ 0}.Finite := by
  refine (finite_shifts hF a (K := {x}) isCompact_singleton).subset ?_
  exact fun _ hk ↦ ⟨x, Set.mem_singleton x, hk⟩

#print axioms window
#print axioms finite_at

end N13
end R17
end GoldbachBelowTwo.Hydra051.Independent
