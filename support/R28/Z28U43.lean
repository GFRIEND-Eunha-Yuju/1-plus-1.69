import SeriesR28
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
namespace Lemma43
open SeriesR28 EKLimit

/-- Pascadi, §3.3, p. 15, Theorem 3.3. The first positive eigenvalue is row 0.
The exact cutoff is 1/4 - (7/64)^2 = 975/4096. -/
theorem thetaMax_iff_scalar (D : Original.Bases) :
    R19.Q18.thetaMax D ≤ (7 : ℝ) / 64 ↔
      ∀ (q : ℕ) [NeZero q] (i : ℕ), (975 : ℝ) / 4096 ≤ (D q).ev i :=
  (R19.Q18.iff_p26 D).symm.trans (R19.Q18.iff_rows D)

#print axioms thetaMax_iff_scalar

/-- Replace input k by the row bounds, preserving the same witness in both directions. -/
theorem gap_iff_exists_scalar :
    R19.Paper19.Gap ↔ ∃ D : Original.Bases,
      ∀ (q : ℕ) [NeZero q] (i : ℕ), (975 : ℝ) / 4096 ≤ (D q).ev i :=
  exists_congr thetaMax_iff_scalar

#print axioms gap_iff_exists_scalar

/-- Given any basis family, its row bounds suffice and follow from k by completeness. -/
theorem gap_iff_scalar (D : Original.Bases) :
    R19.Paper19.Gap ↔
      ∀ (q : ℕ) [NeZero q] (i : ℕ), (975 : ℝ) / 4096 ≤ (D q).ev i := by
  constructor
  · intro k
    exact (R19.Q18.iff_rows D).mp ((R19.Q18.iff_eigenvalues D).mpr (R19.Paper19.scalar k))
  · intro h
    exact gap_iff_exists_scalar.mpr ⟨D, h⟩

#print axioms gap_iff_scalar

end Lemma43
end R28
end GoldbachBelowTwo.Hydra051.Independent
