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
namespace R34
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
namespace Lemma15
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x

/-- Identify the two cusp series by continuing their entire numerators from the spectral axis. -/
theorem regular (q : ℕ) [NeZero q] (j : (FixedR33.incident q).ι) (z : ℍ) (s : HalfPlane) :
    (FixedR33.incident q).E j z s.1 =
      Regular60.E (ExplicitR33.index (FixedR33.incident q) j) z s.1 := by
  obtain ⟨e, h, _⟩ := (R33.Lemma16.canonical_spatial q).choose_spec
  have he : (FixedR33.incident q).E j = Regular60.E (e j) := h j
  let i := ExplicitR33.index (FixedR33.incident q) j
  have hN : Regular60.N (e j) z = Regular60.N i z := by
    refine BackR33.analytic_id ((Regular60.numerator (e j)).choose_spec.1 z)
      ((Regular60.numerator i).choose_spec.1 z) ?_
    intro t
    apply (div_left_inj₀ (Regular60.denominator q t)).mp
    exact (congrFun (congrFun he z) (spectral t)).symm.trans (ActualR33.pointwise q j z t)
  rw [he]
  exact congrArg (fun n : ℂ ↦ n / Packet60.D q s.1) (congrFun hN s.1)

/-- On the half-plane the fixed incident series equals the height series of the explicit seed. -/
theorem series (q : ℕ) [NeZero q] (j : (FixedR33.incident q).ι) (z : ℍ) (s : HalfPlane) :
    (FixedR33.incident q).E j z s.1 =
      Review205.heightSeries (seed (ExplicitR33.index (FixedR33.incident q) j)).val z s :=
  (regular q j z s).trans
    ((Regular60.numerator (ExplicitR33.index (FixedR33.incident q) j)).choose_spec.2.2 z s)

/-- Integrating the fixed series along the cusp curve gives the explicit horocycle integral. -/
theorem hor (q : ℕ) [NeZero q] (j l : (FixedR33.incident q).ι) (y : ℝ) (s : HalfPlane) :
    (∫ x, (FixedR33.incident q).E j (ExplicitR33.curve (FixedR33.incident q) l y x) s.1
      ∂CollarR26.dx) = SeedR33.hor (FixedR33.incident q) j l y s := by
  unfold SeedR33.hor
  exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦
    series q j (ExplicitR33.curve (FixedR33.incident q) l y x) s)

#print axioms regular
#print axioms series
#print axioms hor

end Lemma15
end R34
end GoldbachBelowTwo.Hydra051.Independent
