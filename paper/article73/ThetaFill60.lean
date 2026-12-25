import ThetaBase60

/-! Reinsert the origin in the Gaussian sum for a single residue class. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
noncomputable section
open scoped Classical UpperHalfPlane
open Real
namespace GoldbachBelowTwo.Hydra051.ThetaBase60
open SeedMeasure60 PairGcd60
variable {q : ℕ} [NeZero q]

/-- The nonzero rows exhaust the residue fibre except for a single term of mass
one when `r = 0`. Once summability is given, positivity of `t` is not needed. -/
theorem fill (r : Res q) (z : ℍ) {t : ℝ} (ht : 0 < t)
    (hs : Summable (fun v : Rows r ↦ Real.exp (-π * t * lam r z v))) :
    HasSum (fun v : {v : ℤ × ℤ // reduce q v = r} ↦ Real.exp (-π * t * form z v.val))
      (theta r z t) := by
  clear ht
  let X := {v : ℤ × ℤ // reduce q v = r}
  let G : X → ℝ := fun v ↦ Real.exp (-π * t * form z v.val)
  let δ : X → ℝ := fun v ↦ if v.val = 0 then 1 else 0
  have h0 : reduce q (0 : ℤ × ℤ) = 0 := Prod.ext Int.cast_zero Int.cast_zero
  have hδ : HasSum δ (const0 r) := by
    by_cases hr : r = 0
    · let o : X := ⟨0, h0.trans hr.symm⟩
      have ho : δ o = 1 := ite_eq_left rfl
      rw [const0, ite_eq_left hr, ← ho]
      exact hasSum_single o fun v hv ↦ ite_eq_right (fun e ↦ hv (Subtype.ext e))
    · rw [const0, ite_eq_right hr]
      refine hasSum_zero.congr_fun fun v ↦ ite_eq_right (fun e ↦ hr ?_)
      exact v.property.symm.trans ((congrArg (reduce q) e).trans h0)
  let j : Rows r → X := fun v ↦ ⟨v.val.val, v.property⟩
  have hj : Function.Injective j := by
    intro v w h
    have e : (j v).val = (j w).val := congrArg (fun x : X ↦ x.val) h
    exact Subtype.ext (Subtype.ext e)
  have hout : ∀ v : X, v ∉ Set.range j → G v - δ v = 0 := by
    intro v hv
    have hz : v.val = 0 := by
      by_contra hn
      exact hv ⟨⟨⟨v.val, hn⟩, v.property⟩, rfl⟩
    simp [G, δ, hz, form]
  have hm : HasSum (fun v : X ↦ G v - δ v) (modes r z t) := by
    refine (hj.hasSum_iff (f := fun v ↦ G v - δ v) hout).mp ?_
    refine hs.hasSum.congr_fun fun v ↦ ?_
    change Real.exp (-π * t * lam r z v) - (if v.val.val = 0 then 1 else 0) = _
    rw [ite_eq_right v.val.property, sub_zero]
  exact (hm.add hδ).congr_fun fun v ↦ (sub_add_cancel (G v) (δ v)).symm

#print axioms fill
end GoldbachBelowTwo.Hydra051.ThetaBase60
