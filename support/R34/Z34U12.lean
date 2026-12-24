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
namespace Lemma12
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x

theorem continuous (q : ℕ) [NeZero q] (j l : (FixedR33.incident q).ι) (s : HalfPlane) (y : ℝ) :
    Continuous (fun x : ℝ ↦ (FixedR33.incident q).E j
      (ExplicitR33.curve (FixedR33.incident q) l y x) s.1) := by
  obtain ⟨e, hE, _⟩ := (R33.Lemma16.canonical_spatial q).choose_spec
  have he : (FixedR33.incident q).E j = Regular60.E (e j) := hE j
  simp only [he]
  have hn := JointR33.curve (e j) (ExplicitR33.curve (FixedR33.incident q) l y)
    (R33.Lemma10.lineAt (FixedR33.incident q) l y)
  have hs : Continuous (fun x : ℝ ↦ (x, s.1)) := continuous_id.prodMk continuous_const
  exact (hn.comp hs).div_const (Packet60.D q s.1)

theorem integrable (q : ℕ) [NeZero q] (j l : (FixedR33.incident q).ι) (s : HalfPlane) (y : ℝ) :
    Integrable (fun x : ℝ ↦ (FixedR33.incident q).E j
      (ExplicitR33.curve (FixedR33.incident q) l y x) s.1) CollarR26.dx :=
  (continuous q j l s y).integrableOn_Ioc (μ := volume) (a := 0) (b := 1)

theorem integrable_re (q : ℕ) [NeZero q] (j l : (FixedR33.incident q).ι) (s : HalfPlane) (y : ℝ) :
    Integrable (fun x : ℝ ↦ ((FixedR33.incident q).E j
      (ExplicitR33.curve (FixedR33.incident q) l y x) s.1).re) CollarR26.dx :=
  (integrable q j l s y).re

#print axioms continuous
#print axioms integrable
#print axioms integrable_re

end Lemma12
end R34
end GoldbachBelowTwo.Hydra051.Independent
