import Roster9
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

variable [NeZero q]

theorem Roster.low (D : Roster q) (m : ℕ) :
    {i | ‖spec (D.ev i)‖ ≤ (m:ℝ)}.Finite := by
  refine (D.catalogue.finite (‖(1/4:ℂ)‖ + (m:ℝ)^2)).subset ?_
  intro i h
  change ‖spec (D.ev i)‖ ≤ (m:ℝ) at h
  change D.ev i ≤ _
  calc
    D.ev i = ‖(D.ev i:ℂ)‖ := by rw [Complex.norm_real, Real.norm_of_nonneg (D.positive i).le]
    _ = ‖1/4 + spec (D.ev i)^2‖ := by rw [spec_sq]
    _ ≤ ‖(1/4:ℂ)‖ + ‖spec (D.ev i)^2‖ := norm_add_le _ _
    _ ≤ _ := by rw [norm_pow]; gcongr

def Roster.cut (D : Roster q) (m : ℕ) : Finset ℕ := (D.low m).toFinset

theorem Roster.hol (D : Roster q) {σ : SL2R} (hs : IsScalingMatrix q σ) :
    B7.Ordered D.level.H σ (P39.slashCoeff D.level.H σ) :=
  (B7.ordered_iff_coeff (B2.hol_of_area D.level.area) hs).mpr (fun _ _ _ _ => rfl)

def Roster.numeric (D : Roster q) (σ : SL2R) (m : ℕ) (N : ℝ) (u : ℕ → ℂ) (A : ℝ) : Prop :=
    holSum D.level.H (P39.slashCoeff D.level.H σ) m N u ≤ A ∧
    ∑ i ∈ D.cut m, ((Complex.cosh (Real.pi * spec (D.ev i)))⁻¹).re *
      ‖∑ n ∈ dyadic N, u n * D.coeff σ i n‖^2 ≤ A

/-- A restricted numerical large sieve with ordinary spectral bases.
    No spatial series or choice of Fourier coefficients is assumed. -/
def LargeSieve : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ (q : ℕ) (hq : 0 < q),
  ∀ w σ, P39.Chart q w σ → ∀ m L : ℕ, 1 ≤ m → 1 ≤ L →
  ∀ u, UnitTest ((L:ℝ)/2) u →
    letI : NeZero q := ⟨hq.ne'⟩
    ∃ D : Roster q, D.numeric σ m ((L:ℝ)/2) u
      (C * (((m:ℝ)^2 + P39.mu q w * ((L:ℝ)/2)^(1+ε)) * bandNorm ((L:ℝ)/2) u ^ 2))

theorem restore (s : LargeSieve) : R7.Published.Sieve := by
  intro ε he
  obtain ⟨C,hC,b⟩ := s ε he
  refine ⟨C,hC,?_⟩
  intro q hq w σ ch m L hm hL u hu
  let : NeZero q := ⟨hq.ne'⟩
  obtain ⟨D,hHol,hM⟩ := b q hq w σ ch m L hm hL u hu
  have hs := (P39.chart_data hq ch).1
  refine ⟨⟨D.level.H,D.level.area,_,D.hol hs,hHol⟩,
     D.catalogue,fun i => spec (D.ev i),D.coeff σ,D.cut m,
     fun i => spec_sq _,D.series hs,?_,hM⟩
  intro i
  exact Set.Finite.mem_toFinset _

#print axioms restore
#check @restore
end Spatial

end R9
end GoldbachBelowTwo.Hydra051.Independent
