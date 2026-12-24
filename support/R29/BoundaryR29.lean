import UpperR29
import LowerR29
import SidesR29
import DensityR29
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
namespace BoundaryR29
open R18.ClassicalTrace FanR29 Lemma14
attribute [local instance] Incident.fin
variable {q : ℕ} [NeZero q] {J : Incident q} {f g : ℍ → ℂ}
variable {a b : ℝ}

open GeoR29
variable (fi : Space23.invariant q f) (gi : Space23.invariant q g)
variable (hf : SmoothEigen a (WeakR28.up f)) (hg : SmoothEigen b (WeakR28.up g))
include fi gi hf hg

def integral (P : Fans J) (f g : ℍ → ℂ) (u : ℝ) (i : Tile q) :=
  volumeTile (fun z => row i.val f z * conj (row i.val g z)) (FanR29.height P u i)

omit fi gi in
theorem tile (P : Fans J) (u : ℝ) (hu : 0 ≤ u) (i : Tile q) :
    ((a:ℂ)-(b:ℂ)) * integral P f g u i =
      (SidesR29.edge P f g u GeoR29.right i - SidesR29.edge P f g u GeoR29.left i) +
      (UpperR29.top P f g u i - ∫ x in GeoR29.left..GeoR29.right,
        ArcR29.lower (row i.val f) (row i.val g) x) := by
  have hh := Lemma14.eig i.val hf
  have he := Lemma14.eig i.val hg
  have hy := high_ge P u hu i
  exact (DensityR29.density hh he hy).trans
    (WallR29.divergence (Lemma16.flux_smooth _ _ a b hh he 1)
      (Lemma16.flux_smooth _ _ a b hh he Complex.I) hy)

theorem sum (P : Fans J) (u : ℝ) (hu : 0 ≤ u) :
    ((a:ℂ)-(b:ℂ)) * (∑ i, integral P f g u i) = RibbonR28.shell J f g u := by
  rw [Finset.mul_sum]
  simp_rw [tile hf hg P u hu]
  rw [Finset.sum_add_distrib, SidesR29.cancel fi gi hf hg P u hu,zero_add,
    Finset.sum_sub_distrib, LowerR29.cancel fi gi hf hg,sub_zero]
  exact UpperR29.total fi gi hf hg P u
#print axioms tile
#print axioms sum
end BoundaryR29
end R29
end GoldbachBelowTwo.Hydra051.Independent
