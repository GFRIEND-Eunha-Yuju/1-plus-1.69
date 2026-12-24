import PublishedR37
import PublishedR36
import LimitR36
import GroundR35
import GroundR34
import SplitR33
import SourcesR32
import Z30U24
import FinalR30
import FinalR29
import FinalR28
import UnitGateR27
import GreenFrontR26
import FrontR25
import Front23
import Finish22
import Push21
import Finish20
import R26
import R22
import Joint20
import Opposite20
import Positive20
import OrbitSum19
import Common19
import Read19
import Finish18
import Matrices18
import Local18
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
namespace R38
open R37
open R36
open R35
open R34
open R33
open R32 R31
open R30
open R29
open R28
open R27
open R26
open R25
open R24
open R23
open R22
open R21
open R20
open R19
open R18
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
namespace Lemma04
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x

/-- Restrict the cover to the chosen side before passing to the energy limit. -/
theorem side_limit {ι : Type} [Fintype ι] (b : ℝ → ι → ℂ)
    (hb : ∀ j, MemLp (fun t ↦ b t j) 2 volume)
    (W : ℕ → Set ℝ) (hw : AECover volume atTop W) (o : Bool) :
    Tendsto (fun N ↦ SpectrumR25.factor *
      (∫ t in W N ∩ SpectrumR25.side o, SpectrumR25.energy b t)) atTop
      (𝓝 (SpectrumR25.factor * (∫ t in SpectrumR25.side o, SpectrumR25.energy b t))) := by
  have h := (hw.restrict (s := SpectrumR25.side o)).integral_tendsto_of_countably_generated
    (UpperR25.energy_all b hb).integrableOn
  simp only [Measure.restrict_restrict (hw.measurableSet _)] at h
  exact h.const_mul SpectrumR25.factor

/-- Successive inclusions suffice for nesting. An AE cover alone need not be nested. -/
theorem nested (W : ℕ → Set ℝ) (hw : ∀ n, W n ⊆ W (n + 1)) : Monotone W :=
  monotone_nat_of_le_succ hw

open Columns23 in
/-- The truncation windows expand in both the interval and the cost bound. -/
theorem window_nested {q : ℕ} [NeZero q] {X : ℍ → ℂ} (A : Frame q true)
    (hx : Space23.Good q X) : Monotone (Trunc24.window A hx) := by
  apply nested
  intro n t ht
  have hn : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := Nat.cast_le.mpr (Nat.le_succ n)
  rcases ht with ⟨⟨hl, hu⟩, hc⟩
  exact ⟨⟨(neg_le_neg hn).trans hl, hu.trans hn⟩, le_trans hc hn⟩

#print axioms side_limit
#print axioms nested
#print axioms window_nested

end Lemma04
end R38
end GoldbachBelowTwo.Hydra051.Independent
