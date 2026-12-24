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
namespace R36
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
namespace Lemma11
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x
private theorem norm_pairing (q : ℕ) [NeZero q] (X f : ℍ → ℂ) :
    ‖∫ z, X z * conj (f z) ∂areaAt q‖ = ‖Reading23.pairing q f X‖ := by
  rw [← Complex.norm_conj (Reading23.pairing q f X), Reading23.pairing, ← integral_conj]
  simp only [map_mul, Complex.conj_conj, mul_comm]

theorem line {q : ℕ} [NeZero q] (J : Incident q) (X : ℍ → ℂ) (j : J.ι) :
    ∀ᵐ t : ℝ, ‖∫ z, X z * conj (Regular60.E (ExplicitR33.index J j) z (spectral t)) ∂areaAt q‖ =
      ‖Columns23.e J X t j‖ := by
  filter_upwards [ExplicitR33.agree J j] with t ht
  simp only [← ht]
  exact norm_pairing q X (RealizationR27.E J j t)

#print axioms line

theorem disc {q : ℕ} [NeZero q] (C : Spatial.CuspBasis q) (X : ℍ → ℂ) (i : ℕ) :
    ‖∫ z, X z * conj (C.form i z) ∂areaAt q‖ = ‖Columns23.d C X i‖ :=
  norm_pairing q X (C.form i)

#print axioms disc

end Lemma11
end R36
end GoldbachBelowTwo.Hydra051.Independent
