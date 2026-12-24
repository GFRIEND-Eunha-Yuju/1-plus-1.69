import GeoR29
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
namespace R29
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
namespace Lemma16

/-- The current is smooth in the upper half-plane for every fixed direction. -/
theorem flux_smooth (F G : ℂ → ℂ) (a b : ℝ)
    (hf : R9.SmoothEigen a F) (hg : R9.SmoothEigen b G) (v : ℂ) :
    ContDiffOn ℝ ∞ (WeakR28.one F G v) D18.U :=
  Lemma45.current_sm F G hf.sm hg.sm v

#print axioms flux_smooth

/-- The planar divergence of the current contains the hyperbolic area density. -/
theorem div (F G : ℂ → ℂ) (a b : ℝ)
    (hf : R9.SmoothEigen a F) (hg : R9.SmoothEigen b G) (z : ℂ) (hz : z ∈ D18.U) :
    PlaneR28.dir 1 (WeakR28.one F G 1) z +
      PlaneR28.dir Complex.I (WeakR28.one F G Complex.I) z =
    ((a : ℂ) - (b : ℂ)) * ((F z * conj (G z)) / (z.im : ℂ)^2) := by
  have hy : (z.im : ℂ)^2 ≠ 0 :=
    pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (show 0 < z.im from hz).ne')
  unfold WeakR28.one
  rw [Lemma45.current_der F G hf.sm hg.sm 1 z hz,
      Lemma45.current_der F G hf.sm hg.sm Complex.I z hz,
      ← mul_div_assoc, eq_div_iff hy, mul_comm _ ((z.im : ℂ)^2)]
  exact Lemma47.div_eq F G a b hf hg ⟨z, hz⟩

#print axioms div

end Lemma16
end R29
end GoldbachBelowTwo.Hydra051.Independent
