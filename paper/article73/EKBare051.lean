import EKSeparation051
/-! Bounded cusp forms have bounded bare W coefficients, using *one* nonzero
radial argument for all positive frequencies in the row. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
noncomputable section
open scoped Classical UpperHalfPlane MatrixGroups
open Review207.Budget.Fold.Journal Audit236 Z216.Fold.Print.T17
open GoldbachBelowTwo.V7Port.Spectral
open Review200.PrintedRaw (line)
namespace GoldbachBelowTwo.Hydra051.FoldPairs.EKBlock
variable {x : ℝ} {a : ℤ → ℂ} {g : ℍ → ℂ} {T F : Maa} {z h : ℕ} {A B : ℕ → ℝ → ℂ}

theorem bound_at_height (hx : 0 < x) (hs : Sym150 x a g)
    {D : ℝ} (hD : ∀ v, ‖g v‖ ≤ D) {y : ℝ} (hy : 0 < y) (d : ℤ) :
    ‖mode150 x a y d‖ ≤ D := by
  have e := extract (a := mode150 x a y) (v := fun r => g (line y hy r))
    (fun r _ => by simpa only [sub_zero] using (hs y hy).hasSum (hs.abs hx hy) r) d
  have ht (r : ℝ) (_ : r ∈ Set.uIoc (0:ℝ) 1) :
      ‖g (line y hy r) * eAdd (-(d:ℝ)*r)‖ ≤ D := by
    rw [norm_mul, e_unit, mul_one]
    exact hD _
  rw [← e]
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const ht

theorem bare_bound (hx : 0 < x) (hs : Sym150 x a g)
    (hb : ∃ D : ℝ, ∀ v, ‖g v‖ ≤ D) : PosPowerAt 0 a := by
  obtain ⟨D,hD⟩ := hb
  obtain ⟨u,hu,hw⟩ := height_ne hx (show (1:ℤ) ≠ 0 by decide)
  simp only [Int.natAbs_one, Nat.cast_one, mul_one] at hw
  refine ⟨D / ‖W0 (Complex.I * spec x) (4*Real.pi*u)‖, fun n hn => ?_⟩
  have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have he := bound_at_height hx hs hD (div_pos hu hp) (n:ℤ)
  rw [mode150, ite_eq_right (show (n:ℤ) ≠ 0 by omega), Int.natAbs_natCast,
    show 4 * Real.pi * (n:ℝ) * (u/n) = 4 * Real.pi * u by field_simp,
    norm_mul] at he
  rw [Real.rpow_zero, mul_one, le_div_iff₀ (norm_pos_iff.mpr hw)]
  exact he

theorem row_posPower (et : Expansion T 1) (hp : ∀ i, 0 < T.ev i)
    (ct : ∀ i, ∃ κ : ℂ, IsMaassCuspForm z κ (T.form i)) (i : ℕ) :
    PosPower (T.rhoW i 1) := by
  obtain ⟨_,hi⟩ := ct i
  refine ⟨0,bare_bound (hp i) (et i) ?_⟩
  simpa only [one_smul] using hi.bounded

theorem Windows.table_pos (c : Windows T F h A B) (i : ℕ) : 0 < T.ev i := by
  apply pos_of_strip_spec
  have p := (c 0).1 (2*i)
  rwa [params,weave_even] at p

#print axioms bound_at_height
#print axioms bare_bound
#print axioms row_posPower
#print axioms Windows.table_pos
end GoldbachBelowTwo.Hydra051.FoldPairs.EKBlock
