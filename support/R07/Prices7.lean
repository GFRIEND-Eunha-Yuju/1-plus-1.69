import Choice7
import D06
import One6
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
namespace R7
open R6 R6.Sources R6.Page Article4 Article5 FullTest

open WitnessMove Paper39

/-- Lemma 2.7 at infinity, for integer heights with inclusive cutoffs.
The test is of already normalized coefficients of actual rows. -/
def Single : Prop :=
  ∀ d : ℝ, 0 < d → ∃ C D : ℝ,
    ∀ (q : ℕ) [NeZero q] (A : Level q) (N : ℕ), 1 ≤ N → ∀ n : ℕ, 0 < n →
    ∀ I : Finset ℕ, (∀ i, i ∈ I ↔ ‖A.S.t i‖ ≤ (N:ℝ)) →
    ∀ K : Finset ((table A.S.F A.H).Hol false), (∀ i, i ∈ K ↔ (i.1.val:ℝ) ≤ (N:ℝ)) →
    let X := (N:ℝ)^2 + ((q:ℝ)*n*N)^d * Real.sqrt (q.gcd n) * Real.sqrt n / q
    (∑ i ∈ I, (n:ℝ) * ‖A.S.F.rhoW i 1 n‖^2 /
      (Complex.cosh (Real.pi * A.S.t i)).re) ≤ C * X ∧
    (∑ i ∈ K, ((i.1.val-1).factorial:ℝ) *
      ‖PowerSeries.coeff n (UpperHalfPlane.qExpansion 1 (A.H.form i.1.val i.2)) /
        holoScale i.1.val n‖^2 * n) ≤ D * X

theorem get_point (s : Large) (r : Single) : Sources.Point := by
  intro d hd
  obtain ⟨M,H,F⟩ := r d hd
  refine ⟨M,H,?_⟩
  intro q hq N hN n hn
  let A := fixed s q
  refine ⟨A.S,A.H,A.area,F q A N hN n hn _ ?_ _ (fun i => hc17_iff i)⟩
  intro i
  rw [mc17_iff (A.S.base A.H).discrete ((A.S.base A.H).pos i)
      (show (1:ℝ) ≤ N by exact_mod_cast hN),A.branch]
  rfl

/-- Lower line of BHM 2.15, using the published exponent 2θ = 7/32. -/
def Lower : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ (q : ℕ) [NeZero q] (A : Level q),
    ∀ T : ℝ, 1 ≤ T → ∀ m : ℕ, 1 ≤ m →
    ∀ I : Finset ℕ, (∀ i, i ∈ I ↔ ‖A.S.t i‖ ≤ T) →
      (∑ i ∈ I, (m : ℝ) * ‖A.S.F.rhoW i 1 m‖ ^ 2 /
        (Complex.cosh (Real.pi * A.S.t i)).re) ≤
        C * ((q : ℝ) * T * m) ^ ε * T ^ 2 * (m : ℝ) ^ (7/32 : ℝ)

theorem get_maass (s : Large) (m : Lower) : Sources.Maass := by
  intro d hd
  obtain ⟨C,p⟩ := m d hd
  refine ⟨C,?_⟩
  intro q hq T hT n hn
  refine ⟨(fixed s q).S,?_⟩
  rw [show (2 * (7/64) : ℝ) = 7/32 by norm_num]
  exact p q (fixed s q) T hT n hn

/-- Upper line of BHM 2.15. Normalization is m^(k/2) as on p.704. -/
def Upper : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ (q : ℕ) [NeZero q] (A : Level q),
    ∀ T : ℕ, 2 ≤ T → ∀ m : ℕ, 0 < m →
      BHM14.moment A.H (fun k i n => bhmRho72 k n (A.H.form k i)) T m ≤
        C * ((q : ℝ) * T * m)^ε * (T : ℝ)^2

theorem get_hol (s : Large) (h : Upper) : Sources.Hol := by
  intro d hd
  obtain ⟨C,p⟩ := h d hd
  refine ⟨C,?_⟩
  intro q hq T hT n hn
  let : NeZero q := ⟨hq.ne'⟩
  let A := fixed s q
  refine ⟨A.H,A.area,?_⟩
  rw [← B5.exact215 A.H T hn]
  exact p q A T hT n hn

/-- Spectral-gap formulation of the Kim-Sarnak estimate at weight zero. -/
def First : Prop := ∀ q : ℕ, 1 ≤ q →
    Real.sqrt (max 0 (1/4 - firstValue q)) ≤ 7/64

theorem get_gap (k : First) : Sources.Gap := D06.from_first k

#print axioms get_point
#print axioms get_maass
#print axioms get_hol
#print axioms get_gap
#check hc17_iff
#print BHM14.moment
#print firstValue
end R7
end GoldbachBelowTwo.Hydra051.Independent
