import DeriveR28
import C3Green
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
namespace R28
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
namespace Lemma47
open PlaneR28

/-- The pointwise Green identity for two smooth eigenfunctions with real eigenvalues. -/
lemma div_eq (F G : ℂ → ℂ) (a b : ℝ) (hf : R9.SmoothEigen a F) (hg : R9.SmoothEigen b G)
    (w : ℍ) :
    (w.im : ℂ)^2 *
      ((F w * conj (PlaneR28.dir 1 (PlaneR28.dir 1 G) w) -
        PlaneR28.dir 1 (PlaneR28.dir 1 F) w * conj (G w)) +
       (F w * conj (PlaneR28.dir Complex.I (PlaneR28.dir Complex.I G) w) -
        PlaneR28.dir Complex.I (PlaneR28.dir Complex.I F) w * conj (G w))) =
      ((a : ℂ) - (b : ℂ)) * (F w * conj (G w)) := by
  have hw : (w : ℂ) ∈ D18.U := w.im_pos
  have ef := hf.eig w hw
  have eg := hg.eig w hw
  rw [C3.laplacian_eq_negTrace, UpperHalfPlane.coe_im, C3.negTrace,
    ← SecondR28.ddir hf.sm 1 hw, ← SecondR28.ddir hf.sm Complex.I hw] at ef
  rw [C3.laplacian_eq_negTrace, UpperHalfPlane.coe_im, C3.negTrace,
    ← SecondR28.ddir hg.sm 1 hw, ← SecondR28.ddir hg.sm Complex.I hw] at eg
  have eg' := congrArg (fun z : ℂ ↦ conj z) eg
  simp only [map_mul, map_pow, map_neg, map_add, Complex.conj_ofReal] at eg'
  linear_combination conj (G w) * ef - F w * eg'

#print axioms div_eq

end Lemma47
end R28
end GoldbachBelowTwo.Hydra051.Independent
