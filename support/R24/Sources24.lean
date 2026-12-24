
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
namespace R24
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
namespace Sources24
/-- DI, Theorem 2. The basis used for all four estimates is selected here. -/
theorem infinity (s : Mixed18.SieveInfty) :
    ∃ B : Original.Bases, Rotate.Infinity B := s

/-- Topacogullari, Lemma 2.7, first and third inequalities. -/
theorem point (r : Exchange.point) (B : Original.Bases) :
    G14.First B ∧ G14.Third B := Exchange.point_on r B

/-- Blomer, Harcos and Michel, (2.15), Maass inequality. -/
theorem maass (m : Exchange.maa) (B : Original.Bases) :
    G15.BHM215 B := Exchange.maa_on m B

/-- Blomer, Harcos and Michel, (2.15), holomorphic inequality. -/
theorem holomorphic (h : Exchange.holomorphic) (B : Original.Bases) :
    G16.Hol B := Exchange.hol_on h B

/-- Convert the exceptional spectral parameter to the eigenvalue convention. -/
theorem gap (k : Paper19.Gap) : Papers.eigenvalues := by
  obtain ⟨B,h⟩ := k
  exact (Q18.iff_eigenvalues B).mp ((Q18.iff_p26 B).mpr h)

theorem dirichlet (g : Paper19.RightGRH) : Audit217.StandardGRH :=
  d14_grh_iff.mpr (Q17.grh_iff_half_plane.mpr g)

theorem align (s : Mixed18.SieveInfty) (r : Exchange.point) (m : Exchange.maa)
    (h : Exchange.holomorphic) :
    ∃ B : Original.Bases, Rotate.Infinity B ∧ Ranges.Midpoint B ∧ Ranges.SmallM B ∧ Ranges.SmallH B := by
  obtain ⟨B,b⟩ := infinity s
  exact ⟨B,b,(Ranges.iff_all B b).mp ⟨point r B, maass m B, holomorphic h B⟩⟩

theorem estimates (s : Mixed18.SieveInfty) (r : Exchange.point) (m : Exchange.maa)
    (h : Exchange.holomorphic) (k : Paper19.Gap) (mix : Concrete23) :
    Projection.Lemma39 ∧ Projection.Lemma38 ∧ MichelRaw72 ∧ BHMRaw72 ∧ ParameterBound := by
  obtain ⟨B,b,r',m',h'⟩ := align s r m h
  exact Numeric.six B b r' m' h' (gap k) mix

#print axioms infinity
#print axioms point
#print axioms maass
#print axioms holomorphic
#print axioms gap
#print axioms dirichlet
#print axioms align
#print axioms estimates
end Sources24
end R24
end GoldbachBelowTwo.Hydra051.Independent
