import Separation9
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

structure Roster (q : ℕ) where
  ev : ℕ → ℝ
  form : ℕ → ℍ → ℂ
  positive : ∀ i, 0 < ev i
  sum : Summable (fun i => (ev i ^ 2)⁻¹)
  eig : ∀ i, Eigen q (ev i) (form i)
  gram : ∀ i j, (∫ z, form i z * conj (form j z) ∂areaAt q) = if i = j then 1 else 0
  orth : Orthogonal q form

def Roster.catalogue [NeZero q] (D : Roster q) : Catalogue q :=
  ⟨D.ev,D.form,D.positive,D.sum,fun i => row (D.positive i) (D.eig i),D.gram,D.orth⟩
def Roster.level [NeZero q] (D : Roster q) : Level q := (at_level D.catalogue.data).choose

def priceCoeff (r : ℤ → ℂ) (n : ℤ) : ℂ := r n * (2 * (Real.sqrt (n.natAbs:ℝ) : ℂ))

theorem changeCoeff {a : ℝ} {r : ℤ → ℂ} {g : ℍ → ℂ}
    (h : B9.Fourier (spec a) r g) : DIseries (spec a) (priceCoeff r) g := by
  intro z
  have step (n : ℤ) : priceCoeff r n * maassWhittaker (spec a) n z =
      mode150 a r z.im n * eAdd ((n:ℝ) * z.re) := by
    rw [term_DI (spec_sq a), ← B9.term_eq (spec_sq a), ← B9.term_eq (spec_sq a)]
    by_cases hn : n = 0
    · simp [B9.term,hn]
    have hpos : 0 < (n.natAbs:ℝ) := by exact_mod_cast Int.natAbs_pos.mpr hn
    have nz : (2 * (Real.sqrt (n.natAbs:ℝ) : ℂ)) ≠ 0 := by
      exact mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hpos).ne')
    simp only [B9.term,ite_eq_right hn,Book.wh,priceCoeff,mul_div_cancel_right₀ _ nz]
  have E (N : ℕ) := B9.poly_eq (spec_sq a) r z N
  simp only [Review200.PrintedRaw.poly,zero_add] at E
  simp_rw [step,E]
  exact h z

def Roster.coeff [NeZero q] (D : Roster q) (σ : SL2R) (i : ℕ) : ℤ → ℂ :=
  priceCoeff (D.level.S.F.rhoW i σ)
theorem Roster.series [NeZero q] (D : Roster q) {σ : SL2R} (hs : IsScalingMatrix q σ) (i : ℕ) :
    DIseries (spec (D.ev i)) (D.coeff σ i) (fun z ↦ D.form i (σ • z)) := by
  have E : D.level.S.F.ev = D.ev ∧ D.level.S.F.form = D.form :=
    (at_level D.catalogue.data).choose_spec
  apply changeCoeff
  have b := D.level.spatial σ hs i
  rw [D.level.branch,Function.comp_apply,E.1,E.2] at b
  exact b

#print axioms Roster.series
end Spatial

end R9
end GoldbachBelowTwo.Hydra051.Independent
