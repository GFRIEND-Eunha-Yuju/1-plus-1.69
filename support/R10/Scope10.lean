import Each10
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

set_option maxHeartbeats 1200000
namespace Kuz.Fiber
open GoldbachBelowTwo.External.Zhu.A10.CuspPair
open GoldbachBelowTwo.Spectral.R1
open Reverse64.Phase
attribute [local instance] Incident.fin

/-- Check the quantifier over spectral bases, even on the zero test. -/
theorem bases (w : OneTest) : Spatial.SpectralBases := by
  intro q hq
  have hf : FoldPairs.test (0 : ℝ → ℂ) :=
    ⟨contDiff_const, HasCompactSupport.zero, by simp⟩
  obtain ⟨C,_⟩ := w q false 1 1 one_pos one_pos 1 one_pos 0 hf (by simp) (by simp)
  exact ⟨C⟩

theorem of_all (z : Spatial.SpectralBases) (w : AllTests) : OneTest := by
  intro q hq b h n hh hn X hx f hf hd hr
  obtain ⟨C⟩ := z q
  let A := C.rows.level
  exact ⟨C,A.H,A.J,A.area,w q b h n hh hn f hf C A.H A.J A.area⟩

theorem exact_scope (u : Topa24) (s : Sieve) :
    OneTest ↔ Spatial.SpectralBases ∧ AllTests :=
  ⟨fun v => ⟨bases v,all u s v⟩, fun p => of_all p.1 p.2⟩

theorem quantified (u : Topa24) (s : Sieve) :
    OneTest ↔ ∃ D : Original.Bases, Restricted D := by
  constructor
  · intro v
    obtain ⟨D⟩ := Original.bases_iff.mpr (bases v)
    exact ⟨D,(fixed_iff D u s).mpr v⟩
  · rintro ⟨D,v⟩
    exact from_fixed D v

#print axioms bases
#print axioms exact_scope
#print axioms quantified
end Kuz.Fiber
end R10
end GoldbachBelowTwo.Hydra051.Independent
