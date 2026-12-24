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

namespace G16

/-- BHM (2.15), p.706, upper line on the R9 basis.  At infinity the
p.704 coefficient is the ordinary Fourier coefficient divided by m^(k/2). -/
def Hol (D : Original.Bases) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ (q : ℕ) (hq : 0 < q),
    letI : NeZero q := ⟨hq.ne'⟩
    ∀ T : ℕ, 2 ≤ T → ∀ m : ℕ, 0 < m →
      let H := (D.atQ q).H
      (∑ k ∈ (Finset.Icc 2 T).filter Even,
        ((k - 1).factorial : ℝ) / (4 * Real.pi) ^ (k - 1) *
          ∑ i : Fin (H.dim k), (m : ℝ) *
            ‖PowerSeries.coeff m (UpperHalfPlane.qExpansion 1 (H.form k i)) /
              (m : ℂ) ^ (k / 2)‖ ^ 2) ≤
        C * ((q : ℝ) * T * m) ^ ε * (T : ℝ) ^ 2

/-- The quotient in the finite sum gives the actual p.704 expansion.
The area and cusp properties are already provided by the chosen level. -/
theorem expansion (D : Original.Bases) (q : ℕ) [NeZero q] {k : ℕ}
    (hk : 2 ≤ k) (ek : Even k) (i : Fin ((D.atQ q).H.dim k)) :
    let f := (D.atQ q).H.form k i
    BHM14.Expansion704 k f (fun m =>
      PowerSeries.coeff m (UpperHalfPlane.qExpansion 1 f) / (m : ℂ) ^ (k / 2)) :=
  B5.series704 (NeZero.pos q) (B2.hol_of_area (D.atQ q).area) hk ek i

/-- Exact numerical identity for any family, including zero-dimensional
weight spaces. No estimate, change of basis, or expansion is assumed. -/
theorem diagonal (H : HolData) (T : ℕ) {m : ℕ} (hm : 0 < m) :
    (∑ k ∈ (Finset.Icc 2 T).filter Even,
      ((k - 1).factorial : ℝ) / (4 * Real.pi) ^ (k - 1) *
        ∑ i : Fin (H.dim k), (m : ℝ) *
          ‖PowerSeries.coeff m (UpperHalfPlane.qExpansion 1 (H.form k i)) /
            (m : ℂ) ^ (k / 2)‖ ^ 2) =
    ∑ k ∈ (Finset.Icc 2 T).filter Even,
      ((k - 1).factorial : ℝ) / (4 * Real.pi * m) ^ (k - 1) *
        ∑ i : Fin (H.dim k),
          ‖PowerSeries.coeff m (UpperHalfPlane.qExpansion 1 (H.form k i))‖ ^ 2 := by
  refine Finset.sum_congr rfl fun k hk => ?_
  obtain ⟨hr, ek⟩ := Finset.mem_filter.mp hk
  have term (i : Fin (H.dim k)) :
      (m : ℝ) * ‖PowerSeries.coeff m (UpperHalfPlane.qExpansion 1 (H.form k i)) /
        (m : ℂ) ^ (k / 2)‖ ^ 2 =
      ‖PowerSeries.coeff m (UpperHalfPlane.qExpansion 1 (H.form k i))‖ ^ 2 /
        (m : ℝ) ^ (k - 1) :=
    B5.norm704 (Finset.mem_Icc.mp hr).1 ek hm (H.form k i)
  simp_rw [term]
  rw [← Finset.sum_div, mul_pow]
  ring

/-- The equivalence holds inside the quantifiers for ε and C. -/
theorem hol_iff (D : Original.Bases) : Hol D ↔ Original.Hol D := by
  unfold Hol Original.Hol
  refine forall_congr' fun ε => imp_congr_right fun _ =>
    exists_congr fun C => forall_congr' fun q => forall_congr' fun hq => ?_
  let : NeZero q := ⟨hq.ne'⟩
  refine forall_congr' fun T => imp_congr_right fun _ =>
    forall_congr' fun m => imp_congr_right fun hm => ?_
  exact iff_of_eq (congrArg (fun x : ℝ => x ≤ C * ((q : ℝ) * T * m) ^ ε * (T : ℝ) ^ 2)
    (diagonal (D.atQ q).H T hm))

theorem hol (D : Original.Bases) (h : Hol D) : Original.Hol D :=
  (hol_iff D).mp h

#print axioms expansion
#print axioms diagonal
#print axioms hol_iff
#print axioms hol
end G16
end R10
end GoldbachBelowTwo.Hydra051.Independent
