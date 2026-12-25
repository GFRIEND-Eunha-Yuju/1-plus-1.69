import PascadiTransfer37
import PrimeRoot236
/-! The full good-index eigenrelations are conclusions, not hypotheses.
The first positive eigenvalue is the infimum of actual cusp values. Its
attainment and positivity are obtained from the unrotated trace frame. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 5500000
set_option maxRecDepth 130000
noncomputable section
open scoped UpperHalfPlane MatrixGroups Classical ContDiff ComplexConjugate
open Filter Topology MeasureTheory GoldbachBelowTwo.V7Port.Spectral
open Review207.Budget.Fold.Journal Review207.Budget.Fold.Journal.Book
open Z216.Fold.Print.T17 Z216.Fold.Modes.Edge051 Review200.PrintedRaw Geo208.BookSieve
open Audit236 Geo208.BookSieve.Grid212 BesselPort214.Ord.T17Paper
open Review207.Scalar216 (P26 p26_iff)
namespace GoldbachBelowTwo.Hydra051.Transfer37
variable (frames : ∀ q : ℕ, 1 ≤ q → ∃ (F : Maa) (K : HolData),
    (table F K).BasisAt q ∧ Expansion F 1 ∧ Expansion F (sigmaCusp q 1) ∧
    Petersson (areaAt q) q K)
include frames

theorem first_pos (q : ℕ) (hq : 1 ≤ q) : 0 < firstValue q := by
  obtain ⟨F,K,hb,_⟩ := frames q hq
  exact (firstValue_least hb).1.1

/-- From the scalar supremum of P, Theorem 3.3 and the good prime operators.
Only the forms are changed, not the eigenvalues or their multiplicities. -/
theorem maa (primeM : ∀ q : ℕ, 1 ≤ q → PrimeMaa q) (gap : P26 firstValue) :
    ∀ q : ℕ, 1 ≤ q → ∃ D : Family, PeterssonONB q D ∧
      (∀ i, ∃ a, GoodEigen 0 q (D.form i) a) ∧ (∀ i, 975/4096 ≤ D.ev i) := by
  intro q hq
  obtain ⟨F,K,hb,_⟩ := frames q hq
  have lower := bound150_floor.mp ((first_floor hb).mpr
    ((p26_iff (first_pos frames)).mp gap q hq))
  obtain ⟨D,he,hu,hev⟩ := ((primeM q hq).laws hb).select hb
  refine ⟨D.fullList hu.discrete,hu.canonical.full_onb hu.full,hev,?_⟩
  change ∀ i, 975/4096 ≤ D.ev i
  rwa [he]

theorem hol (primeH : ∀ q : ℕ, 1 ≤ q → PrimeHol (areaAt q) q) :
    ∀ q : ℕ, 1 ≤ q → ∃ H : HolData, Petersson (areaAt q) q H ∧ EigenH q H := by
  intro q hq
  obtain ⟨F,K,_,_,_,hk⟩ := frames q hq
  exact hk.diagonalize ((primeH q hq).laws hk)

#print axioms first_pos
#print axioms maa
#print axioms hol
end GoldbachBelowTwo.Hydra051.Transfer37
