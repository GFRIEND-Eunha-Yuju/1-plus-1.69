import PairedR41
import PublishedR40
import PublishedR39
import PublishedR38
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
namespace R42
open R41
open R40
open R39
open R38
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
namespace Lemma02
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x

/-- Extract any nonzero Fourier mode on the unit strip at every positive height. -/
theorem mode (f : ℍ → ℂ) (r : ℤ → ℂ) {t : ℝ} (h : Independent.Fourier t f r)
    (m : ℤ) (hm : m ≠ 0) :
    ∀ y : ℝ, 0 < y →
      (∫ x in Ico (0 : ℝ) 1, f (R22.Strip22.point x y) * eAdd (-(m : ℝ) * x)) =
        r m * W0 (Complex.I * (t : ℂ)) (4 * Real.pi * m.natAbs * y) := by
  obtain ⟨a, _, _, hs, hc, _⟩ := h
  intro y hy
  rw [R23.Part01.mode f a hs y hy m, hc y hy m hm, R23.Moment23.W]

#print axioms mode

/-- The cusp and the sign of the Eisenstein mode can be chosen independently. -/
theorem eis {q : ℕ} [NeZero q] (J : Incident q) (j : J.ι) (n : ℕ) (hn : 0 < n)
    (w b : Bool) :
    ∀ᵐ t : ℝ, ∀ y : ℝ, 0 < y →
      (∫ x in Ico (0 : ℝ) 1, J.E j (TwoCusps.chart q w • R22.Strip22.point x y) (spectral t) *
        eAdd (-(Kuz.signed b n : ℝ) * x)) =
        (if w then J.Y else J.X) t j (Kuz.signed b n) *
          W0 (Complex.I * (t : ℂ)) (4 * Real.pi * n * y) := by
  have hnz : Kuz.signed b n ≠ 0 := by cases b <;> simp [Kuz.signed, hn.ne']
  have hab : (Kuz.signed b n).natAbs = n := by cases b <;> simp [Kuz.signed]
  filter_upwards [J.coeff j] with t ht
  have hf : Independent.Fourier t (fun z ↦ J.E j (TwoCusps.chart q w • z) (spectral t))
      ((if w then J.Y else J.X) t j) := by
    cases w with
    | false => simpa only [TwoCusps.chart, Bool.false_eq_true, ↓reduceIte, one_smul] using ht.2.1
    | true => exact ht.2.2
  simpa only [hab] using mode _ _ hf (Kuz.signed b n) hnz

#print axioms eis

end Lemma02
end R42
end GoldbachBelowTwo.Hydra051.Independent
