import FloorR29
import Z29U23
import SeparationR29
import Z29U24
import Z29U22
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
namespace Lemma46

/-- An upper triangular integral matrix of determinant one acts by an integer translation. -/
theorem upper_lattice {g : SL2R} (hg : ent g 1 0 = 0)
    (hi : ∃ i : SL(2,ℤ), R22.Cast22.liftZ i = g) :
    R13.J01.dil g = 1 ∧ ∃ m : ℤ, R13.J01.shift g = m := by
  obtain ⟨i, rfl⟩ := hi
  rw [R13.J01.dil_eq_div hg, R13.J01.shift]
  simp only [R22.Cast22.entry] at hg ⊢
  have hc : i 1 0 = 0 := by exact_mod_cast hg
  have hdet : i 0 0 * i 1 1 - i 0 1 * i 1 0 = 1 := by
    simpa only [Matrix.det_fin_two] using i.property
  rw [hc, mul_zero, sub_zero] at hdet
  rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hdet with ⟨ha, hd⟩ | ⟨ha, hd⟩
  · exact ⟨by simp [ha, hd], i 0 1, by simp [hd]⟩
  · exact ⟨by simp [ha, hd], -(i 0 1), by simp [hd, div_neg]⟩

#print axioms upper_lattice

end Lemma46
end R29
end GoldbachBelowTwo.Hydra051.Independent
