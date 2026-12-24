import Mathlib
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
namespace GoldbachBelowTwo.Hydra051.Independent.R13
namespace Lines
variable {I J : Type}
theorem match_step (x : I → ℝ) (y : J → ℝ) {d : ℝ} (hd : 0 < d)
    (hx : Function.Injective (fun u : I × ℤ => x u.1 + u.2))
    (hy : Function.Injective (fun v : J × ℤ => y v.1 + v.2))
    (f : ∀ i n, ∃ j m, y j + (m:ℤ) = -(d⁻¹) * (x i + (n:ℤ)))
    (g : ∀ j m, ∃ i n, x i + (n:ℤ) = -d * (y j + (m:ℤ))) :
    ∃ e : (I × ℤ) ≃ (J × ℤ), ∀ i n, x i + (n:ℤ) = (-d*y (e (i,n)).1) + d * (e (i,n)).2 := by
  classical
  let A (u : I × ℤ) := x u.1 + u.2
  let B (v : J × ℤ) := -d*y v.1 + d * v.2
  have b (j : J) (m : ℤ) : B (j,m) = -d * (y j + ↑(-m)) := by
    simp only [B,Int.cast_neg]; ring
  have hb : Function.Injective B := by
    rintro ⟨j,m⟩ ⟨k,n⟩ h
    rw [b,b] at h
    have a := mul_left_cancel₀ (neg_ne_zero.mpr hd.ne') h
    have e : (j,-m) = (k,-n) := hy a
    simpa using e
  have ab : ∀ i, ∃ j, B j = A i := by
    rintro ⟨i,n⟩
    obtain ⟨j,m,h⟩ := f i n
    refine ⟨(j,-m),?_⟩
    rw [b,neg_neg,h]
    unfold A
    dsimp only
    field_simp
  choose e he using ab
  have bij : Function.Bijective e := by
    refine ⟨fun i j eq => hx ((he i).symm.trans ((congrArg B eq).trans (he j))),?_⟩
    rintro ⟨j,m⟩
    obtain ⟨i,n,h⟩ := g j (-m)
    refine ⟨(i,n),hb ?_⟩
    rw [he,b]
    exact h
  exact ⟨Equiv.ofBijective e bij,fun i n => (he (i,n)).symm⟩

#print axioms match_step
end Lines
end GoldbachBelowTwo.Hydra051.Independent.R13
