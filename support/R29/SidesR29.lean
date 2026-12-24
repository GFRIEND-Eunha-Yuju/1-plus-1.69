import SeparationR29
import CycleR29
import WallR29
import Z29U11
import Z29U15
import Z29U20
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
namespace SidesR29
open R18.ClassicalTrace FanR29 Lemma14
attribute [local instance] Incident.fin
variable {q : ℕ} [NeZero q] {J : Incident q} {f g : ℍ → ℂ}
variable {a b : ℝ}

open GeoR29
variable (fi : Space23.invariant q f) (gi : Space23.invariant q g)
variable (hf : SmoothEigen a (WeakR28.up f)) (hg : SmoothEigen b (WeakR28.up g))
include fi gi hf hg

open WallR29
def edge (P : Fans J) (f g : ℍ → ℂ) (u x : ℝ) (i : Tile q) :=
  wall (WeakR28.one (row i.val f) (row i.val g) 1) (FanR29.height P u i) x

theorem cancel (P : Fans J) (u : ℝ) (hu : 0 ≤ u) :
    (∑ i, (edge P f g u GeoR29.right i - edge P f g u GeoR29.left i)) = 0 := by
  rw [Lemma20.sum_equiv P.e]
  refine Finset.sum_eq_zero ?_
  intro l _
  obtain ⟨e,h⟩ := CycleR29.cycle (P.pos l) (P.c l)
  refine Lemma11.sum_diff e
    (fun k => edge P f g u GeoR29.right (P.e ⟨l,k⟩))
    (fun k => edge P f g u GeoR29.left (P.e ⟨l,k⟩)) ?_
  intro k
  have h1 := SeparationR29.across P fi l k (e k) (h k)
  have h2 := SeparationR29.across P gi l k (e k) (h k)
  have hy := high_ge P u hu (P.e ⟨l,k⟩)
  rw [at_idx] at hy
  unfold edge wall
  rw [at_idx,at_idx]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le zero_le_one] at ht
  exact (Lemma15.side_eq (Lemma14.eig _ hf).sm (Lemma14.eig _ hg).sm
    (Lemma14.eig _ hf).sm (Lemma14.eig _ hg).sm h1 h2 hy ht).symm
#print axioms cancel
end SidesR29
end R29
end GoldbachBelowTwo.Hydra051.Independent
