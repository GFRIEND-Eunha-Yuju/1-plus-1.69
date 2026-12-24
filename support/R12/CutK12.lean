import KBound12
import Forum11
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
namespace R12
open R9 R10 R11
open R7 R7.Published
open R6 R6.Sources R6.Page Article4 Article5 FullTest

namespace Bounds
open BesselPort214.Ord.T17Paper
def KHigh : Prop :=
  ∃ C L T : ℝ, ∀ X Y : ℝ, 0 < X → 0 < Y → C*Y < X →
    ∀ f : ℝ → ℂ, Test X Y f → ∀ t : ℝ, 0 < t → T < t →
      ‖BesselPort214.Ord.T17Paper.formula 0 true f t‖ ≤ L * ((1 + |Real.log Y|)/(1+Y))

theorem k_iff : Audit235.Printed2 true ↔ KHigh := by
  constructor
  · rintro ⟨C,L,h⟩
    exact ⟨C,L,1,fun X Y hx hy e f hf t ht _ => h X Y hx hy e f hf t ht⟩
  rintro ⟨C,L,T,h⟩
  let A := 16 * Real.cosh (Real.pi*T) * Real.log 8
  refine ⟨max C 1,max L A,?_⟩
  intro X Y hx hy e f hf t ht
  rcases lt_or_ge T t with d|d
  · exact (h X Y hx hy ((mul_le_mul_of_nonneg_right (le_max_left C 1) hy.le).trans_lt e)
      f hf t ht d).trans (mul_le_mul_of_nonneg_right (le_max_left L A) (by positivity))
  have hxy := ((mul_le_mul_of_nonneg_right (le_max_right C 1) hy.le).trans_lt e).le
  rw [one_mul] at hxy
  exact (k_local hy hxy hf ht d).trans
    (mul_le_mul_of_nonneg_right (le_max_right L A) (by positivity))

def OpenKernels : Prop := Audit235.Printed2 false ∧ KHigh ∧ Audit235.Printed3 true

theorem reduced : R10.Journal.Kernels ↔ OpenKernels := by
  rw [R10.Journal.kernels]
  exact ⟨fun ⟨a,b,_,d⟩ => ⟨a,k_iff.mp b,d⟩, fun ⟨a,b,d⟩ => ⟨a,k_iff.mpr b,j,d⟩⟩

#print axioms k_iff
#print axioms reduced
end Bounds
end R12
end GoldbachBelowTwo.Hydra051.Independent
