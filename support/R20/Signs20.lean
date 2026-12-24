import Positive20
import Opposite20
import Finish19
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
namespace R20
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
namespace Signs20
open R18.ClassicalTrace

/-- The mixed geometric sum with all even weights collected inside each
integral. At the equivalent cusps the diagonal term is retained. -/
def positiveValue (q h n : ℕ) [NeZero q] (g : ℝ → ℂ) : ℂ :=
  (∑' c : AdmC q, H10.geoWeight q false h n c *
      Positive20.orbital g (Q06.A q h n / (c.val:ℝ))) +
    (if q = 1 ∧ h = n then
      ∫ u in Ioi (0:ℝ), (∑' p : ℤ, Positive20.angularCoeff g u u p) / (u:ℂ) else 0)

theorem evaluate (q : ℕ) [NeZero q] {h n : ℕ} (hh : 0 < h) (hn : 0 < n)
    {g : ℝ → ℂ} (hg : FoldPairs.test g) :
    positiveValue q h n g = Kuz.geo q false h n g := by
  have a (u : ℝ) := (Positive20.diagonal hg u u).tsum_eq
  unfold positiveValue
  simp_rw [a,zero_div,integral_zero,ite_self,add_zero]
  exact (Positive20.mixed hg q hh hn).trans (N06.side q true false h n g)

def Positive (D : Original.Bases) : Prop :=
  ∀ (q : ℕ) [NeZero q] (n : ℕ), 0 < n → ∀ g, FoldPairs.test g →
    Tendsto (spect (Read19.row D q true) false 1 n g)
      atTop (𝓝 (positiveValue q 1 n g))

theorem positive_iff (D : Original.Bases) (s : Journals.LargeSieve) :
    Positive D ↔ Opposite20.Sign D false := by
  unfold Positive Opposite20.Sign
  refine forall_congr' fun q => forall_congr' fun _ => forall_congr' fun n =>
    forall_congr' fun hn => ?_
  rw [Read19.mixed D s false one_pos hn]
  refine forall_congr' fun g => forall_congr' fun hg => ?_
  obtain ⟨c,a,j⟩ := Read19.columns D q true
  have e := Q10.spec_mixed_of_eq (Journals.sieve_iff.mp s)
    (Original.bases_iff.mp ⟨D⟩) (Read19.row D q true) c a j false one_pos hn hg
  rw [evaluate q one_pos hn hg]
  exact ⟨fun t => tendsto_nhds_unique t e,fun b => by rw [b]; exact e⟩

/-- The two explicit analytic obligations. Neither is postulated in Lean. -/
def SpatialPair : Prop :=
  ∃ D : Original.Bases, Opposite20.Negative D ∧ Positive D

theorem assemble (s : Mixed18.SieveInfty) (v : SpatialPair) : Trace19.Mixed := by
  obtain ⟨D,n,p⟩ := v
  have a := Mixed18.sieve s
  exact Opposite20.mixed D a n ((positive_iff D a).mp p)

theorem trace (s : Mixed18.SieveInfty) (v : SpatialPair) : Concrete23 :=
  Trace19.trace s (assemble s v)

theorem of_mixed (s : Mixed18.SieveInfty) (v : Trace19.Mixed) : SpatialPair := by
  obtain ⟨D,w⟩ := v
  have a := Mixed18.sieve s
  exact ⟨D,(Opposite20.negative_iff D a).mpr (fun q _ => w q true),
    (positive_iff D a).mpr (fun q _ => w q false)⟩

theorem criterion (s : Mixed18.SieveInfty) : SpatialPair ↔ Concrete23 :=
  ⟨trace s,fun v => of_mixed s ((Trace19.iff_trace s).mpr v)⟩

theorem of_paper (s : Mixed18.SieveInfty) (v : ClassicalTrace.AtChart true) :
    SpatialPair := of_mixed s (Paper19.mixed_from_journal s v)

theorem data (s : Mixed18.SieveInfty) (v : SpatialPair)
    (a : ClassicalTrace.AtChart false) : Common19.Uniform ∧ T17Data ∧ F07Data := by
  have u := Common19.joint s (assemble s v) a
  exact ⟨u,Common19.extract_data u⟩

#print axioms evaluate
#print axioms positive_iff
#print axioms assemble
#print axioms trace
#print axioms criterion
#print axioms of_paper
#print axioms data
end Signs20
end R20
end GoldbachBelowTwo.Hydra051.Independent
