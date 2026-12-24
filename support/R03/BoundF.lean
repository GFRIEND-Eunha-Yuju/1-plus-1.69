import JournalFinal
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2200000
set_option maxRecDepth 125000
noncomputable section
open scoped Classical ComplexConjugate ContDiff UpperHalfPlane MatrixGroups
open MeasureTheory Filter Topology Set
open GoldbachBelowTwo.V7Port.Spectral Review207.Budget.Fold.Journal
open Review207.Budget.Fold.Journal.Book Audit236 Z216.Fold.Print.T17

open Z216.Fold.Modes.Edge051 Review200.PrintedRaw Geo208.BookSieve
open Geo208.BookSieve.Grid212 BesselPort214.Ord.T17Paper
open Z216.Fold.Print (realLine)
open GoldbachBelowTwo.Audit209.Budget (HeightDiagonals)
namespace GoldbachBelowTwo.Hydra051
open DirichletCharacter Audit217 Satake Window Paper39 FixedP WitnessMove
open Calibration Calibration.Split
open FoldPairs Transfer37
open Review207.Scalar216 (endpoint P26)
open Audit255.Paper12 (lhs)
open FoldPairs.EKBlock FoldPairs.ReadLine FoldPairs.RaySum Review208
open Bridge38
open Bridge39
open Bridge40
open Forum40 Bridge41
open Joint41
open Review207.Scalar216 (rate14)
open FoldPairs.ReadLine Review208 Bridge38 Bridge39 Bridge40 Forum40 Bridge41 Joint41
open GoldbachBelowTwo.Zhu
namespace Independent
open Review189 Review161 Cut59

/-- Change from the coefficients of √y K to the Whittaker convention.
Division by zero in ℂ makes the unused entry at n = 0 equal to zero. -/
def rhoOfK (d : ℤ → ℂ) (n : ℤ) : ℂ :=
  d n / (2 * (Real.sqrt n.natAbs : ℂ))

theorem rhoOfK_zero (d : ℤ → ℂ) : rhoOfK d 0 = 0 := by
  simp [rhoOfK]

theorem rhoOfK_cancel (d : ℤ → ℂ) {n : ℤ} (hn : n ≠ 0) :
    2 * (Real.sqrt n.natAbs : ℂ) * rhoOfK d n = d n := by
  have h : (2 : ℂ) * (Real.sqrt n.natAbs : ℂ) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr
      (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr (Int.natAbs_pos.mpr hn))))
  rw [rhoOfK, mul_comm, div_mul_cancel₀ _ h]

/-- The factorization is valid at every height, even at a zero of the K function. -/
theorem Wzero_radial_all (t y : ℝ) (n : ℤ) :
    Wzero t y n.natAbs = 2 * (Real.sqrt n.natAbs : ℂ) * Review208.radial t y n := by
  have ha : |(n : ℝ)| = (n.natAbs : ℝ) := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  rw [Wzero, Review208.radial, Real.sqrt_mul (Nat.cast_nonneg _), Complex.ofReal_mul, ha]
  simp only [mul_assoc]

/-- Insert the two powers at frequency zero into the unordered nonzero K-series. -/
theorem fourierOfK {t : ℝ} {w : ℍ → ℂ} {d : ℤ → ℂ} {p r : ℂ}
    (hs : ∀ v : ℍ, HasSum (fun n : {n : ℤ // n ≠ 0} ↦
      d n.val * Review208.radial t v.im n.val * eAdd ((n.val : ℝ) * v.re))
      (w v - dc (1/2 + (t:ℂ)*Complex.I) (1/2 - (t:ℂ)*Complex.I) p r v.im)) :
    Fourier t w (rhoOfK d) := by
  let c := dc (1/2 + (t:ℂ)*Complex.I) (1/2 - (t:ℂ)*Complex.I) p r
  let A : ℝ → ℤ → ℂ := fun y n ↦ if n = 0 then c y else d n * Review208.radial t y n
  refine ⟨A, p, r, ?_, ?_, ?_⟩
  · intro v
    let f : ℤ → ℂ := fun n ↦ d n * Review208.radial t v.im n * eAdd ((n:ℝ) * v.re)
    have h : HasSum ({n : ℤ | n ≠ 0}.indicator f) (w v - c v.im) :=
      (hasSum_subtype_iff_indicator (s := {n : ℤ | n ≠ 0}) (f := f)).mp (hs v)
    have h' := h.add (hasSum_ite_eq (0 : ℤ) (c v.im))
    rw [sub_add_cancel] at h'
    refine h'.congr_fun fun n ↦ ?_
    by_cases hn : n = 0
    · subst n
      simp [A, Set.indicator, eAdd]
    · simp [A, Set.indicator, hn, f]
  · intro y _ n hn
    change (if n = 0 then c y else _) = _
    rw [ite_eq_right hn, Wzero_radial_all, ← mul_assoc (rhoOfK d n),
      mul_comm (rhoOfK d n), rhoOfK_cancel d hn]
  · intro y _
    exact ite_eq_left rfl

/-- A linear bound on positive K-coefficients gives B = C², without any
growth assumption on the negative coefficients or any division by K. -/
theorem boundF {t : ℝ} {w : ℍ → ℂ} {d : ℤ → ℂ} {p r : ℂ} {C : ℝ}
    (hs : ∀ v : ℍ, HasSum (fun n : {n : ℤ // n ≠ 0} ↦
      d n.val * ((Real.sqrt v.im : ℂ) *
        besselK (Complex.I * (t : ℂ)) (2 * Real.pi * |(n.val : ℝ)| * v.im)) *
        eAdd ((n.val : ℝ) * v.re))
      (w v - (p * (v.im : ℂ) ^ (1/2 + (t:ℂ)*Complex.I) +
              r * (v.im : ℂ) ^ (1/2 - (t:ℂ)*Complex.I))))
    (hd : ∀ k : ℕ, k ≠ 0 → ‖d (k : ℤ)‖ ≤ C * (k:ℝ)) :
    ∃ (ρ : ℤ → ℂ) (B : ℝ), Fourier t w ρ ∧
      ∀ k : ℕ, k ≠ 0 → ‖2 * (Real.sqrt k : ℂ) * ρ (Review101.idx false k)‖^2 ≤
        B * (k:ℝ)^2 := by
  refine ⟨rhoOfK d, C^2, fourierOfK (p := p) (r := r) hs, ?_⟩
  intro k hk
  have hc := rhoOfK_cancel d (Int.ofNat_ne_zero.mpr hk)
  rw [Int.natAbs_natCast] at hc
  change ‖2 * (Real.sqrt k : ℂ) * rhoOfK d (k : ℤ)‖^2 ≤ _
  rw [hc, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (hd k hk) 2

/-- A single a.e. assertion for the seed waves suffices on both branches of actual.
Reflection preserves measure and interchanges the two powers, leaving √y K unchanged. -/
theorem classicalRowsOfK {q : ℕ}
    (h : ∀ᵐ u : ℝ, u ≠ 0 → ∀ a : Review205.Seeds q,
      SmoothRow q (Review205.wave critical a u) ∧
      ∃ (d : ℤ → ℂ) (p r : ℂ) (C : ℝ),
        (∀ v : ℍ, HasSum (fun n : {n : ℤ // n ≠ 0} ↦
          d n.val * Review208.radial u v.im n.val * eAdd ((n.val : ℝ) * v.re))
          (Review205.wave critical a u v -
            dc (1/2 + (u:ℂ)*Complex.I) (1/2 - (u:ℂ)*Complex.I) p r v.im)) ∧
        ∀ k : ℕ, k ≠ 0 → ‖d (k : ℤ)‖ ≤ C * (k:ℝ)) :
    ClassicalRows q := by
  have hneg := (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae h
  filter_upwards [h, hneg] with t ht hnt hpos i
  rcases i with ⟨a, b⟩
  cases b with
  | false =>
    obtain ⟨sm, d, p, r, C, hs, hd⟩ := ht hpos.ne' a
    exact ⟨sm, boundF (t := t) (w := Review205.wave critical a t)
      (d := d) (p := p) (r := r) (C := C) hs hd⟩
  | true =>
    obtain ⟨sm, d, p, r, C, hs, hd⟩ := hnt (neg_ne_zero.mpr hpos.ne') a
    refine ⟨sm, boundF (t := t) (w := Review205.wave critical a (-t))
      (d := d) (p := r) (r := p) (C := C) ?_ hd⟩
    intro v
    have hv := hs v
    simp only [ReadLine.rad_flip, dc, Complex.ofReal_neg, neg_mul, sub_neg_eq_add,
      ← sub_eq_add_neg] at hv
    rw [add_comm (p * _)] at hv
    exact hv

#print axioms rhoOfK_zero
#print axioms rhoOfK_cancel
#print axioms Wzero_radial_all
#print axioms fourierOfK
#print axioms boundF
#print axioms classicalRowsOfK
end Independent
end GoldbachBelowTwo.Hydra051
