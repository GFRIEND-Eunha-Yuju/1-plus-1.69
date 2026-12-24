import FrontEdgeR27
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
namespace R27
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
namespace UnitSignR27
open R18.ClassicalTrace
/-- Nonnegative real tests equal to 1 at one orbital node and zero at the rest. -/
def OneSign (b : Bool) : Prop :=
  ∀ (q : ℕ) [NeZero q] (n : ℕ), 0 < n → ∀ (c : AdmC q) (f : ℝ → ℂ),
    FoldPairs.test f → R11.Sampling.White f → R11.Sampling.UnitAt q 1 n c f →
      R17.Printed.InstanceAt q true b 1 n f

theorem of_row (s : Mixed18.SieveInfty) {b : Bool} (r : Frames21.Row b) : OneSign b := by
  intro q _ n hn c f hf _ _
  obtain ⟨D,d⟩ := s
  have di := Journals.sieve_iff.mp (Mixed18.sieve ⟨D,d⟩)
  have z := Original.bases_iff.mp ⟨D⟩
  obtain ⟨A,t⟩ := r q n hn f hf
  have l := disc_limit D di A b one_pos hn hf
  have e := eis_limit A b 1 n hf
  have k := hol_limit z di A b one_pos hn hf
  refine ⟨A.C,A.H,A.J,A.area,(R18.ClassicalTrace.identity_iff z di A b one_pos hn hf).mp ?_⟩
  refine ⟨_,_,_,_,geom_limit q true b one_pos hn hf,l,e,k,?_⟩
  rw [N06.side]
  exact tendsto_nhds_unique t ((l.add e).add k)

theorem both (s : Mixed18.SieveInfty) (d : FrontEdgeR27.Law) (p : OneSign false) :
    R17.Printed.Mixed := by
  have r := of_row s (FrontEdgeR27.minus d)
  intro q _ b
  cases b
  · exact p q
  · exact r q

theorem concrete (s : Mixed18.SieveInfty) (d : FrontEdgeR27.Law) (p : OneSign false) :
    Concrete23 :=
  ((Anchor.iff_trace (Journals.sieve_iff.mp (Mixed18.sieve s))).mp (both s d p)).2

theorem positive_iff (s : Mixed18.SieveInfty) (d : FrontEdgeR27.Law) :
    OneSign false ↔ StripGeom24.Same := by
  refine ⟨fun p => ?_, fun p => of_row s (StripGeom24.row_iff.mp p)⟩
  have v := (Trace19.at_chart s).mp ((Trace19.iff_trace s).mpr (concrete s d p))
  exact StripGeom24.row_iff.mpr (Frames21.journal_row v false)
#print axioms of_row
#print axioms both
#print axioms concrete
#print axioms positive_iff
end UnitSignR27
end R27
end GoldbachBelowTwo.Hydra051.Independent
