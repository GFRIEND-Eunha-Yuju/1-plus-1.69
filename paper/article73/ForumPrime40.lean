import EndForum39
/-! Normalize the good double coset on individual lines, for both weights.
The equality on functions has no regularity, periodicity or spectral hypotheses. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1800000
noncomputable section
open scoped UpperHalfPlane
open Finset GoldbachBelowTwo.V7Port.Spectral Audit236 Audit236.GoodOp
open Z216.Fold.Print.T17
namespace GoldbachBelowTwo.Hydra051.Forum40
variable {p q : ℕ} {k : ℤ} {f : ℍ → ℂ}

/-- The two types of upper triangular representatives, with determinant-normalized slash. -/
def doubleCoset (k : ℤ) (p : ℕ) (f : ℍ → ℂ) (z : ℍ) : ℂ :=
  (((p : ℝ) ^ ((k : ℝ) / 2) : ℝ) : ℂ) * f (affineMap p 0 1 z) +
  (((p : ℝ) ^ (-(k : ℝ) / 2) : ℝ) : ℂ) *
    ∑ b ∈ range p, f (affineMap 1 b p z)

theorem two_terms (hp : p.Prime) (hc : p.Coprime q) (k : ℤ) (f : ℍ → ℂ) (z : ℍ) :
    heckeOp k q p f z = outer k p * (f (affineMap p 0 1 z) +
      factor k p * ∑ b ∈ range p, f (affineMap 1 b p z)) := by
  have ne : ((p, 1) : ℕ × ℕ) ∉ ({(1, p)} : Finset (ℕ × ℕ)) := by simp [hp.ne_one]
  rw [pack hc, prime_pairs hp, sum_insert ne, sum_singleton]
  simp [factor]

theorem normalized (hp : p.Prime) (hc : p.Coprime q) (k : ℤ) (f : ℍ → ℂ) :
    heckeOp k q p f = (((p : ℝ) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) • doubleCoset k p f := by
  have h : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have a : outer k p = (((p : ℝ) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) *
      (((p : ℝ) ^ ((k : ℝ) / 2) : ℝ) : ℂ) := by
    rw [outer, ← Complex.ofReal_mul, ← Real.rpow_add h, show ((k:ℝ)-1)/2 = -1/2+k/2 by ring]
  have b : outer k p * factor k p = (((p : ℝ) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) *
      (((p : ℝ) ^ (-(k : ℝ) / 2) : ℝ) : ℂ) := by
    rw [outer, factor, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Real.rpow_add h,
      ← Real.rpow_add h, show ((k:ℝ)-1)/2 + -k = -1/2 + -k/2 by ring]
  funext z
  rw [two_terms hp hc, Pi.smul_apply, smul_eq_mul, doubleCoset, mul_add, ← mul_assoc, b]
  rw [a, mul_add, ← mul_assoc, ← mul_assoc]

theorem line_iff (hp : p.Prime) (hc : p.Coprime q) :
    (∃ c : ℂ, heckeOp k q p f = c • f) ↔ (∃ c : ℂ, doubleCoset k p f = c • f) := by
  let t : ℂ := (((p : ℝ) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ)
  have ht : t ≠ 0 := by
    have h : (0 : ℝ) < p := by exact_mod_cast hp.pos
    exact Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos h _).ne'
  rw [normalized hp hc]
  constructor
  · rintro ⟨c, e⟩
    refine ⟨t⁻¹ * c, ?_⟩
    rw [← smul_smul, ← e]
    exact (inv_smul_smul₀ ht _).symm
  · rintro ⟨c, e⟩
    exact ⟨t * c, by rw [e, ← smul_smul]⟩

/-- Only a line, not a choice of eigenvalues or a bound for them, is required. -/
theorem line_all (per : PeriodOne f) (h : ∀ p : ℕ, p.Prime → p.Coprime q →
    ∃ c : ℂ, doubleCoset k p f = c • f) : ∃ a, GoodEigen k q f a :=
  Forum39.line per fun p hp hc ↦ (line_iff hp hc).mpr (h p hp hc)

#print axioms two_terms
#print axioms normalized
#print axioms line_iff
#print axioms line_all
end GoldbachBelowTwo.Hydra051.Forum40
