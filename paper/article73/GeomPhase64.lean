import Reverse64

/-! Geometric right-chart translation. Reduce the translated lower-right
entry back into the *same* half-open interval, keeping the upper-left entry
and the positive modulus fixed. No convergence hypothesis is needed. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
noncomputable section
open GoldbachBelowTwo.V7Port.Spectral
open Review200.PrintedRaw (fricke)
open Review205 (shift shift_sum)

namespace GoldbachBelowTwo.Hydra051.Reverse64
namespace Phase
variable {q : ℕ} {σ τ : SL2R} {t γ : ℝ}

/-- All integral lifts of the same right translation are available. -/
def Shifts (q : ℕ) (σ τ : SL2R) (t : ℝ) : Prop :=
  ∀ k : ℤ, ∃ δ : SL2R, InGamma0 q δ ∧ δ * τ = σ * shift (t - (k : ℝ))

/-- `J = T(1) W T(1/q)`. Absorb the left factor and use the actual
unit period at J, also when q = 1. -/
theorem fricke_shifts (hq : 0 < q) :
    Shifts q (fricke q hq) (sigmaCusp q 1) (1 / (q : ℝ)) := by
  intro k
  have h1 : InGamma0 q (shift 1) :=
    (Geo208.BookSieve.chart_periods hq 1).1.mpr ⟨1, by simp⟩
  have hk := (Geo208.BookSieve.chart_periods hq (-(k : ℝ))).2.mpr ⟨-k, by simp⟩
  refine ⟨_, inGamma0_mul (inGamma0_inv h1) hk, ?_⟩
  rw [FrickePoint43.sigma_decomp hq, sub_eq_add_neg, add_comm (1 / (q : ℝ)), shift_sum]
  group

theorem Shifts.reverse (H : Shifts q σ τ t) : Shifts q τ σ (-t) := by
  intro k
  obtain ⟨δ, hδ, e⟩ := H (-k)
  have hi : (shift (t - ((-k : ℤ) : ℝ)))⁻¹ = shift (-t - (k : ℝ)) := by
    apply inv_eq_of_mul_eq_one_right
    rw [← shift_sum, Int.cast_neg, show -t - (k : ℝ) + (t - -(k : ℝ)) = 0 by ring]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [shift]
  refine ⟨_, inGamma0_inv hδ, ?_⟩
  rw [← hi, eq_mul_inv_iff_mul_eq, mul_assoc, ← e, inv_mul_cancel_left]

private theorem entries (H : Shifts q σ τ t) {g : SL2R} (hg : InGamma0 q g) (k : ℤ) :
    ∃ g' : SL2R, InGamma0 q g' ∧ ent (g' * τ) 1 0 = ent (g * σ) 1 0 ∧
      ent (g' * τ) 0 0 = ent (g * σ) 0 0 ∧
      ent (g' * τ) 1 1 = ent (g * σ) 1 0 * (t - (k : ℝ)) + ent (g * σ) 1 1 := by
  obtain ⟨δ, hδ, e⟩ := H k
  refine ⟨_, inGamma0_mul hg hδ, ?_⟩
  rw [mul_assoc, e, ← mul_assoc]
  simp only [lsEnt_mul (g * σ)]
  simp [shift, ent]

private theorem moduli_sub (H : Shifts q σ τ t) :
    modulusSet q 1 σ ⊆ modulusSet q 1 τ := by
  intro c hc
  simp only [modulusSet, Set.mem_ofPred_eq, inv_one, one_mul] at hc ⊢
  obtain ⟨hc, g, hg, e⟩ := hc
  obtain ⟨g', hg', h, _⟩ := entries H hg 0
  exact ⟨hc, g', hg', h.trans e⟩

theorem moduli_eq (H : Shifts q σ τ t) : modulusSet q 1 σ = modulusSet q 1 τ :=
  Set.Subset.antisymm (moduli_sub H) (moduli_sub H.reverse)

/-- The lower-right coordinate is taken modulo γ, not left unreduced. -/
def roll (γ t : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1, Int.fract (p.2 / γ + t) * γ)

private theorem undo (t : ℝ) (hc : 0 < γ) {p : ℝ × ℝ}
    (hd : 0 ≤ p.2) (hd' : p.2 < γ) : roll γ (-t) (roll γ t p) = p := by
  have h : Int.fract (p.2 / γ + t) + -t = p.2 / γ - (⌊p.2 / γ + t⌋ : ℝ) := by
    unfold Int.fract
    ring
  have he : Int.fract (p.2 / γ) = p.2 / γ :=
    Int.fract_eq_self.mpr ⟨div_nonneg hd hc.le, (div_lt_one hc).mpr hd'⟩
  change (p.1, Int.fract (Int.fract (p.2 / γ + t) * γ / γ + -t) * γ) = p
  rw [mul_div_cancel_right₀ _ hc.ne', h, Int.fract_sub_intCast, he, div_mul_cancel₀ _ hc.ne']

private theorem maps (H : Shifts q σ τ t) (hc : 0 < γ) :
    Set.MapsTo (roll γ t) (doubleCosetReps q 1 σ γ) (doubleCosetReps q 1 τ γ) := by
  intro p hp
  simp only [doubleCosetReps, Set.mem_ofPred_eq, inv_one, one_mul] at hp ⊢
  obtain ⟨ha, ha', _, _, g, hg, ec, ea, ed⟩ := hp
  obtain ⟨g', hg', ec', ea', ed'⟩ := entries H hg ⌊p.2 / γ + t⌋
  refine ⟨ha, ha', mul_nonneg (Int.fract_nonneg _) hc.le, ?_, g', hg',
    ec'.trans ec, ea'.trans ea, ?_⟩
  · exact (mul_lt_mul_of_pos_right (Int.fract_lt_one _) hc).trans_eq (one_mul γ)
  · rw [ed', ec, ed]
    simp only [roll, Int.fract]
    field_simp
    ring

theorem reps_bij (H : Shifts q σ τ t) (hc : 0 < γ) :
    Set.BijOn (roll γ t) (doubleCosetReps q 1 σ γ) (doubleCosetReps q 1 τ γ) := by
  refine ⟨maps H hc, ?_, ?_⟩
  · intro p hp p' hp' he
    have e := congrArg (roll γ (-t)) he
    rwa [undo t hc hp.2.2.1 hp.2.2.2.1, undo t hc hp'.2.2.1 hp'.2.2.2.1] at e
  · intro p hp
    refine ⟨_, maps H.reverse hc hp, ?_⟩
    simpa only [neg_neg] using (undo (-t) hc (p := p) hp.2.2.1 hp.2.2.2.1)

/-- The discarded integer contributes exactly `e(-n*k) = 1`, for either sign. -/
theorem sum_phase (H : Shifts q σ τ t) (hc : 0 < γ) (m n : ℤ) :
    kloostermanSum q 1 τ m n γ = eAdd ((n : ℝ) * t) * kloostermanSum q 1 σ m n γ := by
  unfold kloostermanSum
  rw [mul_finsum_mem]
  symm
  refine finsum_mem_eq_of_bijOn _ (reps_bij H hc) ?_
  intro p _
  have e : ((m : ℝ) * (roll γ t p).1 + (n : ℝ) * (roll γ t p).2) / γ =
      (n : ℝ) * t + ((m : ℝ) * p.1 + (n : ℝ) * p.2) / γ +
        ((n * -⌊p.2 / γ + t⌋ : ℤ) : ℝ) := by
    simp only [roll, Int.fract, Int.cast_mul, Int.cast_neg]
    field_simp
    ring
  rw [e, Kl.eAdd_add, HoloAL.eAdd_intCast, mul_one, Kl.eAdd_add]

theorem side_phase (H : Shifts q σ τ t) (m n : ℤ) (f : ℝ → ℂ) :
    kloostermanSide q 1 τ m n f = eAdd ((n : ℝ) * t) * kloostermanSide q 1 σ m n f := by
  unfold kloostermanSide
  rw [← moduli_eq H, ← tsum_mul_left]
  refine tsum_congr fun c => ?_
  rw [sum_phase H c.property.1 m n]
  ring

end Phase

/-- The signed T17 geometric side, in the reversed pure Fricke charts. -/
theorem geom_phase (q : ℕ) (hq : 0 < q) (b : Bool) (h n : ℕ) (f : ℝ → ℂ) :
    Z216.Fold.Print.T17.geom q b h n f = eAdd ((Review101.idx b n : ℝ) / q) *
      kloostermanSide q (fricke q hq) 1 h (Review101.idx b n) f := by
  rw [Z216.Fold.Print.T17.geom_eq, side hq]
  change kloostermanSide q 1 (sigmaCusp q 1) h (Review101.idx b n) f = _
  simpa only [mul_one_div] using
    Phase.side_phase (Phase.fricke_shifts hq) (h : ℤ) (Review101.idx b n) f

#print axioms Phase.reps_bij
#print axioms Phase.sum_phase
#print axioms geom_phase
end GoldbachBelowTwo.Hydra051.Reverse64
