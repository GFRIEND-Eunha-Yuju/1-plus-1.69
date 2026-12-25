import Mathlib

/-! A pair of complex roots for the polynomial `X² - c X + 1`, including repeated roots. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GoldbachBelowTwo.Hydra051.Satake

/-- The two Satake parameters exist for every complex trace, with no restriction on the discriminant. -/
theorem exists_pair (c : ℂ) : ∃ α β : ℂ, α + β = c ∧ α * β = 1 := by
  let d := Complex.sqrt (c ^ 2 - 4)
  have hd : d ^ 2 = c ^ 2 - 4 := Complex.cpow_ofNat_inv_pow (c ^ 2 - 4) 2
  refine ⟨(c + d) / 2, (c - d) / 2, by ring, ?_⟩
  calc
    (c + d) / 2 * ((c - d) / 2) = (c ^ 2 - d ^ 2) / 4 := by ring
    _ = 1 := by rw [hd]; ring

end GoldbachBelowTwo.Hydra051.Satake
