import Frame18
import P13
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
namespace ClassicalTrace
attribute [local instance] Incident.fin
variable {q : ℕ} [NeZero q] {w : Bool}

def holPart (A : Frame q w) (b : Bool) (h n : ℕ) (f : ℝ → ℂ) (N : ℕ) : ℂ :=
  ∑ j ∈ Finset.range N, P13.printedWeight A.H A.psiI A.psiB b h n f j

theorem hol_limit (z : Spatial.SpectralBases) (s : Anchor.DI) (A : Frame q w) (b : Bool)
    {h n : ℕ} (hh : 0 < h) (hn : 0 < n) {f : ℝ → ℂ} (hf : FoldPairs.test f) :
    Tendsto (holPart A b h n f) atTop
      (𝓝 (∑' j : ℕ, N20.weightTerm q A.H w b h n f (2*j+2))) := by
  apply (P02.limit s z A.area w b hh hn hf).congr'
  exact Eventually.of_forall fun N => Finset.sum_congr rfl fun i _ =>
    (P13.printedWeight_eq _ A.area w _ _ A.expI A.expB b h n f i).symm

/-- Ordinary convergence in the four separate quantities. No unconditional
summation convention or value at the singular Bessel parameter is imposed. -/
def Identity (A : Frame q w) (b : Bool) (h n : ℕ) (f : ℝ → ℂ) : Prop :=
  ∃ g d e k : ℂ, Tendsto (geom q w b h n f) atTop (𝓝 g) ∧
    Tendsto (disc A b h n f) atTop (𝓝 d) ∧
    Tendsto (eis A b h n f) atTop (𝓝 e) ∧
    Tendsto (holPart A b h n f) atTop (𝓝 k) ∧ g = d + e + k

/-- This is the only equality left once the four convergence theorems are applied. -/
theorem identity_iff (z : Spatial.SpectralBases) (s : Anchor.DI)
    (A : Frame q w) (b : Bool) {h n : ℕ} (hh : 0 < h) (hn : 0 < n)
    {f : ℝ → ℂ} (hf : FoldPairs.test f) :
    Identity A b h n f ↔ Printed.Equation A.C A.H A.J w b h n f := by
  obtain ⟨D⟩ := Original.bases_iff.mpr z
  have g := geom_limit q w b hh hn hf
  have d := disc_limit D s A b hh hn hf
  have e := eis_limit A b h n hf
  have k := hol_limit z s A b hh hn hf
  constructor
  · rintro ⟨_,_,_,_,x,y,t,u,a⟩
    rw [tendsto_nhds_unique x g,tendsto_nhds_unique y d,
        tendsto_nhds_unique t e,tendsto_nhds_unique u k] at a
    exact a
  exact fun a => ⟨_,_,_,_,g,d,e,k,a⟩

/-- Theorem 2.3 restricted to two specified charts. Each frame is chosen
before any frequency or test is given. Both signs use the same frame. -/
def AtChart (w : Bool) : Prop :=
  ∀ (q : ℕ) [NeZero q], ∃ A : Frame q w,
    ∀ (b : Bool) (h n : ℕ), 0 < h → 0 < n → ∀ f, FoldPairs.test f → Identity A b h n f

theorem bases (v : AtChart w) : Spatial.SpectralBases := by
  intro q hq
  obtain ⟨A,_⟩ := v q
  exact ⟨A.C⟩

theorem at_test (s : Anchor.DI) (v : AtChart w) (q : ℕ) [NeZero q]
    (b : Bool) (h n : ℕ) (hh : 0 < h) (hn : 0 < n) (f : ℝ → ℂ) (hf : FoldPairs.test f) :
    Printed.InstanceAt q w b h n f := by
  obtain ⟨A,t⟩ := v q
  exact ⟨A.C,A.H,A.J,A.area,(identity_iff (bases v) s A b hh hn hf).mp (t b h n hh hn f hf)⟩

theorem mixed (s : Anchor.DI) (v : AtChart true) : Printed.Mixed :=
  fun q _ b n hn _ f hf _ _ => at_test s v q b 1 n one_pos hn f hf

theorem same (s : Anchor.DI) (v : AtChart false) : Printed.Same :=
  fun q _ _ b h n hh hn _ _ f hf _ _ => at_test s v q b h n hh hn f hf

theorem trace (s : Anchor.DI) (v : AtChart true) : Concrete23 :=
  ((Anchor.iff_trace s).mp (mixed s v)).2

theorem data (s : Anchor.DI) (v : AtChart true) (a : AtChart false) : T17Data ∧ F07Data := by
  obtain ⟨D⟩ := Original.bases_iff.mpr (bases v)
  exact Cited.data ⟨D,s D⟩ (mixed s v) (same s a)

#print axioms hol_limit
#print axioms identity_iff
#print axioms bases
#print axioms at_test
#print axioms mixed
#print axioms same
#print axioms trace
#print axioms data
end ClassicalTrace
end R18
end GoldbachBelowTwo.Hydra051.Independent
