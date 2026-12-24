import Anchor17
import Printed17
import Final17
import Pinned16
import Disjoint15
import Article15
import Journal14
import Printed13
import I14
import H13
import H18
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
namespace R18
open R17
open R16
open R15
open R14
open R13
open R12
open R9 R10 R11
open R7 R7.Published
open R6 R6.Sources R6.Page Article4 Article5 FullTest

open GoldbachBelowTwo.External.Zhu.A10.CuspPair
open GoldbachBelowTwo.Spectral.R1
open Reverse64.Phase R8 R10.Journal R10.Kuz R11.Sampling R11.H10 R14.Fixed14
open Pairing ClassicalSeries Moves Papers
namespace P16

variable {q : ℕ} [NeZero q]

/-- Ordinary paired Fourier sums for the given basis in both T17 charts. -/
theorem maass (C : Spatial.CuspBasis q) (w : Bool) :
    ∃ ρ ρ' : ℕ → ℤ → ℂ,
      (∀ i, B9.Fourier (spec (C.ev i)) (ρ i) (fun z => C.form i ((1 : SL2R) • z))) ∧
      (∀ i, B9.Fourier (spec (C.ev i)) (ρ' i)
        (fun z => C.form i (TwoCusps.chart q w • z))) := by
  have E : C.rows.level.S.F.ev = C.ev ∧ C.rows.level.S.F.form = C.form :=
    (R7.at_level C.rows.catalogue.data).choose_spec
  have expand (σ : SL2R) (hs : IsScalingMatrix q σ) (i : ℕ) :
      B9.Fourier (spec (C.ev i)) (C.rows.level.S.F.rhoW i σ)
        (fun z => C.form i (σ • z)) := by
    have ht : C.rows.level.S.t i = spec (C.ev i) :=
      (congrFun C.rows.level.branch i).trans (congrArg spec (congrFun E.1 i))
    have hf := C.rows.level.spatial σ hs i
    rw [ht, E.2] at hf
    exact hf
  have hI : IsScalingMatrix q 1 := (charts (NeZero.pos q)).1
  have hσ : IsScalingMatrix q (TwoCusps.chart q w) := by
    cases w
    · exact hI
    · exact B7.scalingW (NeZero.pos q)
  exact ⟨fun i => C.rows.level.S.F.rhoW i 1,
    fun i => C.rows.level.S.F.rhoW i (TwoCusps.chart q w), expand 1 hI, expand _ hσ⟩

/-- The T17 normalization only needs cancellation on the positive summation range. -/
theorem hol (H : HolData) (a : B2.AreaHol q H) (w : Bool) :
    ∃ ψ ψ' : B7.Columns H, B7.Printed H 1 ψ ∧ B7.Printed H (TwoCusps.chart q w) ψ' := by
  let coeff : SL2R → B7.Columns H := fun σ k i m =>
    P39.slashCoeff H σ k i m / holoScale k.val m
  have normalize (σ : SL2R) (h : B7.Ordered H σ (P39.slashCoeff H σ)) :
      B7.Printed H σ (coeff σ) := by
    intro k i z
    refine (h k i z).congr' (Eventually.of_forall fun N => ?_)
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm' : 0 < m := (Finset.mem_Icc.mp hm).1
    exact congrArg (fun x : ℂ => x * Complex.exp (2 * Real.pi * Complex.I * (m:ℂ) * (z:ℂ)))
      (div_mul_cancel₀ (P39.slashCoeff H σ k i m) (B7.scale_ne k hm')).symm
  obtain ⟨hI, hW⟩ := R10.Kuz.Fiber.canon H a
  refine ⟨coeff 1, coeff (TwoCusps.chart q w), normalize 1 hI, normalize _ ?_⟩
  cases w
  · exact hI
  · exact hW

#print axioms maass
#print axioms hol

end P16
end R18
end GoldbachBelowTwo.Hydra051.Independent
