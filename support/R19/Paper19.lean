import Trace19
import Q17
import Q18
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
namespace R19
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
namespace Paper19

open ClassicalTrace Functional19 Trace19
/-- Only the twist moments and single prescribed bumps are imported here.
The conversion uses convergence and basis independence, with no call to
Concrete23 or to any Goldbach theorem. -/
theorem mixed_from_journal (s : Mixed18.SieveInfty) (v : ClassicalTrace.AtChart true) :
    Trace19.Mixed := by
  obtain ⟨D,d⟩ := s
  have L := Mixed18.sieve ⟨D,d⟩
  have sv := Rotate.sieve D d
  have di := Journals.sieve_iff.mp L
  have z := Original.bases_iff.mp ⟨D⟩
  refine ⟨D,?_⟩
  intro q _ b n hn
  obtain ⟨A,j⟩ := v q
  apply (Read19.mixed D L b one_pos hn).mpr
  intro f hf
  have e := (ClassicalTrace.intrinsic di z A b one_pos hn hf).mp (j b 1 n one_pos hn f hf)
  rw [TwoCusps.identity, TwoCusps.at_W A.C A.H A.J A.area b one_pos hn] at e
  let P := (R7.fixed (classical_large (unpack sv)) q).toPair
  exact (Sampling.frame Proven.topa sv b one_pos hn hf (D q) (D.atQ q).H
    (D.atQ q).J (D.atQ q).area P).mpr
    ((Sampling.frame Proven.topa sv b one_pos hn hf A.C A.H A.J A.area P).mp e)

theorem same_from_journal (s : Mixed18.SieveInfty) (v : ClassicalTrace.AtChart false) :
    Trace19.Same := by
  obtain ⟨D,d⟩ := s
  have L := Mixed18.sieve ⟨D,d⟩
  have sv := Rotate.sieve D d
  have di := Journals.sieve_iff.mp L
  have z := Original.bases_iff.mp ⟨D⟩
  refine ⟨D,?_⟩
  intro q _ _ b h n hh hn _
  obtain ⟨A,j⟩ := v q
  apply (Read19.same D L b hh hn).mpr
  intro f hf
  have e := (ClassicalTrace.intrinsic di z A b hh hn hf).mp (j b h n hh hn f hf)
  exact (Canon.change sv q A.C (D q) A.H (D.atQ q).H A.J (D.atQ q).J A.area
    (D.atQ q).area b hh hn hf).mp e

open DirichletCharacter
def RightGRH : Prop :=
  ∀ (n : ℕ) [NeZero n] (χ : DirichletCharacter ℂ n) (z : ℂ),
      1 / 2 < z.re → (χ ≠ 1 ∨ z ≠ 1) → LFunction χ z ≠ 0
def Gap : Prop := ∃ D : Original.Bases, Q18.thetaMax D ≤ 7 / 64

theorem scalar (k : Gap) : Papers.eigenvalues := by
  obtain ⟨D,d⟩ := k
  exact (Q18.iff_eigenvalues D).mp ((Q18.iff_p26 D).mpr d)

theorem of_bound (k : Mixed18.Bound) : Gap := by
  obtain ⟨D,v⟩ := Q18.exists_iff_bound.mpr k
  exact ⟨D,(Q18.iff_p26 D).mp v⟩

theorem estimates (s : Mixed18.SieveInfty)
    (r : Exchange.point) (m : Exchange.maa) (h : Exchange.holomorphic)
    (k : Gap) (mix : Concrete23) :
    Projection.Lemma39 ∧ Projection.Lemma38 ∧ MichelRaw72 ∧ BHMRaw72 ∧ ParameterBound := by
  obtain ⟨D,d⟩ := s
  obtain ⟨r',m',h'⟩ := (Ranges.iff_all D d).mp
    ⟨Exchange.point_on r D,Exchange.maa_on m D,Exchange.hol_on h D⟩
  exact Numeric.six D d r' m' h' (scalar k) mix

#print axioms mixed_from_journal
#print axioms same_from_journal
#print axioms estimates

end Paper19
end R19
end GoldbachBelowTwo.Hydra051.Independent
