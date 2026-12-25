import EndJournal37

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

open scoped UpperHalfPlane Topology
open Filter GoldbachBelowTwo.V7Port.Spectral
open Review208 (Series spectral Wzero)
open Review200.PrintedRaw (AtHeight line term wk_eq poly window_top)

namespace GoldbachBelowTwo.Hydra051.Bridge38

/-- Split off the zero mode before restricting the Fourier series to symmetric windows. -/
theorem height_of_series {E : Series} {ρ : ℤ → ℝ → ℂ} {A : ℝ → ℤ → ℂ} {t : ℝ}
    (hs : ∀ v : ℍ, HasSum (fun d : ℤ => A v.im d * eAdd ((d : ℝ) * v.re))
      (E v (spectral t)))
    (hw : ∀ y : ℝ, 0 < y → ∀ d : ℤ, d ≠ 0 → A y d = ρ d t * Wzero t y d.natAbs)
    (y : ℝ) (hy : 0 < y) : AtHeight E ρ y hy t := by
  refine ⟨A y 0, fun x => ?_⟩
  have h := hs (line y hy x)
  have hi : (line y hy x).im = y := by
    change ((x : ℂ) + (y : ℂ) * Complex.I).im = y
    simp
  have hr : (line y hy x).re = x := by
    change ((x : ℂ) + (y : ℂ) * Complex.I).re = x
    simp
  rw [hi, hr] at h
  have htail : HasSum (fun d : ℤ => term ρ t y d * eAdd ((d : ℝ) * x))
      (E (line y hy x) (spectral t) - A y 0) := by
    refine (h.sub (hasSum_ite_eq (0 : ℤ) (A y 0))).congr_fun fun d => ?_
    by_cases hd : d = 0
    · subst d; simp [term, eAdd]
    · have he : term ρ t y d = A y d := by
        rw [term, if_neg hd, wk_eq, hw y hy d hd]
      simp [he, hd]
  have hwin := (show Tendsto (fun s : Finset ℤ =>
      ∑ d ∈ s, term ρ t y d * eAdd ((d : ℝ) * x)) atTop
      (𝓝 (E (line y hy x) (spectral t) - A y 0)) from htail).comp window_top
  simpa [poly, Function.comp_def, add_comm (A y 0)] using
    (tendsto_const_nhds (x := A y 0)).add hwin

#print axioms height_of_series

end GoldbachBelowTwo.Hydra051.Bridge38
