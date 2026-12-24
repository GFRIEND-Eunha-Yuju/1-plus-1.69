import Same9
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 125000
noncomputable section
open scoped Classical ComplexConjugate ContDiff UpperHalfPlane MatrixGroups
open MeasureTheory Filter Topology Set
open GoldbachBelowTwo.V7Port.Spectral Review207.Budget.Fold.Journal
open Review207.Budget.Fold.Journal.Book Audit236 Z216.Fold.Print.T17
namespace GoldbachBelowTwo.Hydra051.Independent
open FoldPairs FoldPairs.EKBlock Review208 Review189 Review161
open Z216.Fold.Print (holo)
open Z216.Fold.Modes.Edge051 Review200.PrintedRaw Geo208.BookSieve
open GoldbachBelowTwo.Zhu
open GoldbachBelowTwo.Hydra051.Cut59 Shift56 Column51 Single49 Axis53 PairRead60 Gauge62 RealCut68
open FoldPairs.ReadLine FoldPairs.RaySum EKUnique

open Projective59 SeriesBridge LongBar66 T17Bridge74

open GoldbachBelowTwo.Hydra051
namespace R10
open R9
open R7 R7.Published
open R6 R6.Sources R6.Page Article4 Article5 FullTest

namespace G06

/-! T17 pp. 150–151, κ = 0. The charts are I at h and W_q at n. -/

/-- The printed factorial, including the first even weight k = 2. -/
theorem gamma_weight (k : Weights false) :
    Complex.Gamma (k.val : ℂ) = ((k.val - 1).factorial : ℂ) := by
  have hk : ((k.val - 1 : ℕ) : ℂ) + 1 = k.val := by
    exact_mod_cast Nat.sub_add_cancel (le_trans (by decide : 1 ≤ 2) k.property.2.1)
  rw [← Complex.Gamma_nat_eq_factorial, hk]

/-- The transform has the full factor 4 i^k, hence sign (-1)^(k/2). -/
theorem phase (k : Weights false) (f : ℝ → ℂ) :
    Z216.Fold.Print.holo f k.val = 4 * (-1 : ℂ) ^ (k.val / 2) *
      ∫ x in Ioi (0 : ℝ), besselJ ((k.val : ℂ) - 1) x * f x / (x : ℂ) := by
  exact R8.E11.hol_phase k f

/-- Recover both p. 150 normalizations from the cancelled denominator in a single row.
At a zero frequency Lean's totalized quotient is zero on both sides. -/
theorem row (k : Weights false) (h n : ℕ) (f : ℝ → ℂ) (u v : ℂ) :
    B7.qTerm k.val h n f u v =
      Complex.Gamma (k.val : ℂ) *
        conj (u / ((4 * Real.pi * h : ℝ) : ℂ) ^ (k.val / 2)) *
        (v / ((4 * Real.pi * n : ℝ) : ℂ) ^ (k.val / 2)) *
        (Real.sqrt ((h : ℝ) * n) : ℂ) *
        (4 * Complex.I ^ k.val *
          ∫ x in Ioi (0 : ℝ), besselJ ((k.val : ℂ) - 1) x * f x / (x : ℂ)) := by
  have he : ((k.val : ℝ) - 1) / 2 ≠ 0 := by
    have hk : (2 : ℝ) ≤ k.val := by exact_mod_cast k.property.2.1
    linarith
  rcases Nat.eq_zero_or_pos h with rfl | hh
  · simp [B7.qTerm, B7.denominator, Real.zero_rpow he]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [B7.qTerm, B7.denominator, Real.zero_rpow he]
  have hc : conj (holoScale k.val h) = holoScale k.val h := by
    rw [holoScale, map_pow, Complex.conj_ofReal]
  have hr : (Real.sqrt ((h : ℝ) * n) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  change B7.qTerm k.val h n f u v =
    Complex.Gamma (k.val : ℂ) * conj (u / holoScale k.val h) * (v / holoScale k.val n) *
      (Real.sqrt ((h : ℝ) * n) : ℂ) * Z216.Fold.Print.holo f k.val
  rw [gamma_weight, map_div₀, hc, B7.qTerm, ← mul_div_assoc _ _ (holoScale k.val h),
    div_mul_div_comm, B7.scale_pair k hh hn, div_mul_eq_mul_div _ _ (Real.sqrt _ : ℂ),
    mul_comm (Real.sqrt _ : ℂ) (B7.denominator _ _ _), mul_div_mul_right _ _ hr]

/-- Each weight block uses the same basis index at the two distinct cusps. -/
theorem block (q : ℕ) [NeZero q] (A : R7.Level q) (h n : ℕ) (f : ℝ → ℂ)
    (k : Weights false) :
    B7.qBlock (P39.slashCoeff A.H 1) (P39.slashCoeff A.H (fricke q (NeZero.pos q))) h n f k =
      ∑ j : Fin (A.H.dim k.val),
        Complex.Gamma (k.val : ℂ) *
          conj (PowerSeries.coeff h
            (UpperHalfPlane.qExpansion 1 (slashH 1 k.val (A.H.form k.val j))) /
              ((4 * Real.pi * h : ℝ) : ℂ) ^ (k.val / 2)) *
          (PowerSeries.coeff n (UpperHalfPlane.qExpansion 1
            (slashH (fricke q (NeZero.pos q)) k.val (A.H.form k.val j))) /
              ((4 * Real.pi * n : ℝ) : ℂ) ^ (k.val / 2)) *
          (Real.sqrt ((h : ℝ) * n) : ℂ) *
          (4 * Complex.I ^ k.val *
            ∫ x in Ioi (0 : ℝ), besselJ ((k.val : ℂ) - 1) x * f x / (x : ℂ)) := by
  unfold B7.qBlock P39.slashCoeff
  exact Finset.sum_congr rfl fun j _ ↦ row k h n f _ _

/-- T17 Theorem 2.3, holomorphic contribution, before cancelling sqrt(hn).
The negative sign has no holomorphic term. The rewriting needs no convergence input. -/
theorem H_explicit (q : ℕ) [NeZero q] (A : R7.Level q) (b : Bool) (h n : ℕ)
    (f : ℝ → ℂ) (_hf : FoldPairs.test f) :
    R9.Paper.H A.H q b h n f =
      if b then 0 else
        ∑' k : Weights false, ∑ j : Fin (A.H.dim k.val),
          Complex.Gamma (k.val : ℂ) *
            conj (PowerSeries.coeff h
              (UpperHalfPlane.qExpansion 1 (slashH 1 k.val (A.H.form k.val j))) /
                ((4 * Real.pi * h : ℝ) : ℂ) ^ (k.val / 2)) *
            (PowerSeries.coeff n (UpperHalfPlane.qExpansion 1
              (slashH (fricke q (NeZero.pos q)) k.val (A.H.form k.val j))) /
                ((4 * Real.pi * n : ℝ) : ℂ) ^ (k.val / 2)) *
            (Real.sqrt ((h : ℝ) * n) : ℂ) *
            (4 * Complex.I ^ k.val *
              ∫ x in Ioi (0 : ℝ), besselJ ((k.val : ℂ) - 1) x * f x / (x : ℂ)) := by
  cases b
  · simp only [R9.Paper.H, Bool.false_eq_true, ↓reduceIte]
    exact tsum_congr (block q A h n f)
  · simp only [R9.Paper.H, ↓reduceIte]

/-- The same identity after cancellation, in raw q-expansion coefficients. -/
theorem H_raw (q : ℕ) [NeZero q] (A : R7.Level q) (b : Bool) (h n : ℕ) (f : ℝ → ℂ) :
    R9.Paper.H A.H q b h n f =
      if b then 0 else
        ∑' k : Weights false, ∑ j : Fin (A.H.dim k.val),
          Complex.Gamma (k.val : ℂ) *
            conj (PowerSeries.coeff h
              (UpperHalfPlane.qExpansion 1 (slashH 1 k.val (A.H.form k.val j)))) *
            PowerSeries.coeff n (UpperHalfPlane.qExpansion 1
              (slashH (fricke q (NeZero.pos q)) k.val (A.H.form k.val j))) /
            (((4 * Real.pi : ℝ) : ℂ) ^ k.val *
              (((h : ℝ) * n) ^ (((k.val : ℝ) - 1) / 2) : ℝ)) *
            (4 * Complex.I ^ k.val *
              ∫ x in Ioi (0 : ℝ), besselJ ((k.val : ℂ) - 1) x * f x / (x : ℂ)) := by
  cases b
  · simp only [R9.Paper.H, Bool.false_eq_true, ↓reduceIte, B7.qBlock, B7.qTerm,
      B7.denominator, P39.slashCoeff, gamma_weight, Z216.Fold.Print.holo]
  · simp only [R9.Paper.H, ↓reduceIte]

#print axioms gamma_weight
#print axioms phase
#print axioms row
#print axioms block
#print axioms H_explicit
#print axioms H_raw
end G06
end R10
end GoldbachBelowTwo.Hydra051.Independent
