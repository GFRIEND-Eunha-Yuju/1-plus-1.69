import Weyl9
import Finish8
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
namespace R9
open R7 R7.Published
open R6 R6.Sources R6.Page Article4 Article5 FullTest

namespace Spatial
open WitnessMove Paper39 P39 B2 C18 Finset
variable {q : ℕ}

/-- The Parseval identity for a smooth rapidly decreasing test class is not needed.
    We use the identity on the smooth bounded L² subspace with all constant terms zero. -/
def Parseval (q : ℕ) (F : ℕ → ℍ → ℂ) : Prop :=
  ∀ u : ℍ → ℂ, ContDiffOn ℝ ∞ (u ∘ UpperHalfPlane.ofComplex) {z : ℂ | 0 < z.im} →
    Invar q u → (∃ B : ℝ, ∀ z, ‖u z‖ ≤ B) → MemLp u 2 (areaAt q) →
    (∀ σ, IsScalingMatrix q σ → ∀ y : ℝ, ∀ hy : 0 < y,
      (∫ x in (0:ℝ)..1, u (σ • hpt x y hy)) = 0) →
    HasSum (fun i => ((‖∫ z, u z * conj (F i z) ∂areaAt q‖ ^ 2 : ℝ) : ℂ))
      (∫ z, u z * conj (u z) ∂areaAt q)

theorem complete {F : ℕ → ℍ → ℂ} (p : Parseval q F) : Orthogonal q F := by
  intro u hu inv b l z ort
  have sum := p u hu inv b l z
  simp only [ort,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,Complex.ofReal_zero] at sum
  exact sum.unique hasSum_zero

/-- Weight zero, trivial nebentypus, eigenvalues repeated with multiplicity. -/
structure CuspBasis (q : ℕ) where
  ev : ℕ → ℝ
  form : ℕ → ℍ → ℂ
  positive : ∀ i, 0 < ev i
  sorted : Monotone ev
  count : Weyl ev
  eig : ∀ i, Eigen q (ev i) (form i)
  gram : ∀ i j, (∫ z, form i z * conj (form j z) ∂areaAt q) = if i = j then 1 else 0
  parseval : Parseval q form

def CuspBasis.rows (D : CuspBasis q) : Roster q :=
  ⟨D.ev,D.form,D.positive,summable_of_weyl D.positive D.sorted D.count,D.eig,D.gram,complete D.parseval⟩

def SpectralBases : Prop := ∀ (q : ℕ) [NeZero q], Nonempty (CuspBasis q)

def DI : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ (q : ℕ) [NeZero q] (D : CuspBasis q),
  ∀ w σ, P39.Chart q w σ → ∀ m : ℕ, 1 ≤ m → ∀ N : ℝ, 1/2 ≤ N →
  ∀ u : ℕ → ℂ, (∀ n, u n ≠ 0 → N < (n:ℝ) ∧ (n:ℝ) ≤ 2*N) →
    D.rows.numeric σ m N u (C * (((m:ℝ)^2 + (1/(q:ℝ)) * N^(1+ε)) * bandNorm N u ^ 2))

theorem sieve (b : SpectralBases) (di : DI) : LargeSieve := by
  intro ε he
  obtain ⟨C,hC,r⟩ := di ε he
  refine ⟨C,hC,?_⟩
  intro q hq w σ ch m L hm hL u hu
  let : NeZero q := ⟨hq.ne'⟩
  obtain ⟨D⟩ := b q
  refine ⟨D.rows,?_⟩
  rw [(P39.chart_data hq ch).2]
  exact r q D w σ ch m hm ((L:ℝ)/2)
    (div_le_div_of_nonneg_right (by exact_mod_cast hL) (by norm_num)) u hu.1

#print axioms complete
#print axioms CuspBasis.rows
#print axioms sieve
end Spatial

end R9
end GoldbachBelowTwo.Hydra051.Independent
