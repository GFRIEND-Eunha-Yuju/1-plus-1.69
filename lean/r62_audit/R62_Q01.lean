import Base61

/-! R62-Q01. The eventual prefix estimate and the printed tower threshold. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace Article169.R62Q01
open Filter

/-- Prefix54.eventual yields a cutoff, but does not identify that cutoff. -/
theorem eventual_witness :
    ∃ n₀ : ℕ, ∀ N : ℕ, n₀ ≤ N → Prefix54.Uniform N := by
  rcases (eventually_atTop.mp Prefix54.eventual) with ⟨n₀, h₀⟩
  exact ⟨n₀, fun N hN => h₀ N hN⟩

/-- Any certified bound on the eventual cutoff transfers to the printed tower. -/
theorem transfer_of_cutoff {n₀ : ℕ}
    (hU : ∀ N : ℕ, n₀ ≤ N → Prefix54.Uniform N)
    (hcut : n₀ ≤ E 7 14000) :
    ∀ N : ℕ, E 7 14000 ≤ N → Prefix54.Uniform N := by
  intro N hN
  exact hU N (hcut.trans hN)

/-- The exact finite producer needed to turn the eventual theorem into the
printed-threshold theorem. -/
theorem explicit_threshold_of_bounded_eventual
    (hfinite : ∃ n₀ : ℕ, n₀ ≤ E 7 14000 ∧
      ∀ N : ℕ, n₀ ≤ N → Prefix54.Uniform N) :
    ∀ N : ℕ, E 7 14000 ≤ N → Prefix54.Uniform N := by
  rcases hfinite with ⟨n₀, hcut, hU⟩
  exact transfer_of_cutoff hU hcut

/-- The bounded-eventual producer is logically equivalent to the desired
explicit-threshold conclusion. Thus the unresolved finite assertion is
minimal at the level of the present interface. -/
theorem bounded_eventual_iff_explicit_threshold :
    (∃ n₀ : ℕ, n₀ ≤ E 7 14000 ∧
      ∀ N : ℕ, n₀ ≤ N → Prefix54.Uniform N) ↔
    (∀ N : ℕ, E 7 14000 ≤ N → Prefix54.Uniform N) := by
  constructor
  · exact explicit_threshold_of_bounded_eventual
  · intro hN
    exact ⟨E 7 14000, le_rfl, hN⟩

/-- The concrete threshold used by the downstream files is definitionally
E 7 14000. -/
theorem threshold_eq_tower : Article169.threshold = E 7 14000 := by
  rfl

end Article169.R62Q01
