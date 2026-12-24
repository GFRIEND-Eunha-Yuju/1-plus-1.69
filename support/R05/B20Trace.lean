import Page151
import B20Joint
import B20P26
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 340000
set_option maxRecDepth 8000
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

namespace B20
open Article4

/-- A geometric transversal may use any normalised charts. There is a single
permutation matching the actual incoming functions, independent of z, s, the
two Fourier frequencies, the sign and the test. No trace identity is assumed. -/
theorem trace_reindex {q : ℕ} [NeZero q] {ι : Type} [Fintype ι] {σ : ι → SL2R}
    (hs : ∀ i, IsScalingMatrix q (σ i)) (hc : Review200.PrintedRaw.Covers q σ)
    (hi : ∀ i j, SameCusp q (σ i) (σ j) → i = j) :
    ∃ e : ι ≃ IndexB q,
      (∀ j, SameCusp q (σ j) (chart (e j)) ∧
        ∀ (z : ℍ) (s : HalfPlane),
          HasSum (cosetTerm (hs j) z s) (Regular60.E (e j) z s.val)) ∧
      ∀ (c d : Unscaled q) (b : Bool) (h n : ℕ) (f : ℝ → ℂ),
        (∑ j, continuous151 c d b h n f (e j)) = ∑ i, continuous151 c d b h n f i := by
  let L := Review200.PrintedRaw.labels hc hs hi
  let e := L.trans (seedEquiv q).symm
  refine ⟨e,?_,fun c d b h n f => Equiv.sum_comp e (continuous151 c d b h n f)⟩
  intro j
  have hseed : seedEquiv q (e j) = L j := (seedEquiv q).apply_symm_apply (L j)
  have eq : Review205.orbit q (σ j) = Review205.orbit q (chart (e j)) :=
    congrArg Subtype.val hseed.symm
  obtain ⟨i,⟨hSame,hSum⟩,_⟩ := incoming_at_chart (incoming_constructed q).1 (hs j)
  have ie : i = e j := by
    apply (seed_bijective q).1
    apply Subtype.ext
    exact ((same_iff_orbit (hs j) (chart_ok i).1).mp hSame).symm.trans eq
  subst i
  exact ⟨hSame,hSum⟩

def oneSixth : Review200.PrintedRaw.Lift := ⟨1,0,6,1,by decide⟩

/-- Reflection interchanges two distinct classes: 5/6 = -1/6 + 1. -/
theorem reflected_distinct : ¬ SameCusp 18 fiveSixths.mat oneSixth.mat :=
  p26_missing 1 6 (by decide) (by decide) (by decide) (by decide) oneSixth rfl rfl

#print axioms trace_reindex
#print axioms reflected_distinct
end B20
end GoldbachBelowTwo.Hydra051.Independent
