import T07
import Measure22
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
namespace R22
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
namespace Norm22
open Review208
variable {q : ℕ} [NeZero q] {n : ℕ} {F : ℝ → ℂ}

theorem band (hf : FoldPairs.test F) :
    ∃ a d : ℝ, 0 < a ∧ a ≤ d ∧ Function.support F ⊆ Icc (a*1) (d*1) := by
  obtain ⟨a,d,ha,had,h⟩ : ∃ a d : ℝ, 0 < a ∧ a ≤ d ∧ Function.support F ⊆ Icc a d := by
    by_cases h0 : (tsupport F).Nonempty
    · obtain ⟨a,ha⟩ := hf.2.1.exists_isLeast h0
      obtain ⟨d,hd⟩ := hf.2.1.exists_isGreatest h0
      exact ⟨a,d,hf.2.2 ha.1,hd.2 ha.1,fun _ hh =>
        ⟨ha.2 (subset_tsupport F hh),hd.2 (subset_tsupport F hh)⟩⟩
    · exact ⟨1,1,one_pos,le_rfl,fun u hu => (h0 ⟨u,subset_tsupport F hu⟩).elim⟩
  exact ⟨a,d,ha,had,by simpa using h⟩

theorem abs_sum (hn : 0 < n) (hf : FoldPairs.test F) (b : Bool) (z : ℍ) :
    Summable (fun i => ‖Period21.term q n b F i z‖) := by
  obtain ⟨a,d,ha,had,h⟩ := band hf
  obtain ⟨s,_,t⟩ := Period21.finite (q := q) hn b ha had one_pos h z
  exact summable_of_ne_finset_zero (s := s) (fun i hi => by simp [t i hi])

theorem L2 (hn : 0 < n) (hf : FoldPairs.test F) (b : Bool) :
    MemLp (Period21.series q n b F) 2 (areaAt q) := by
  obtain ⟨a,d,ha,had,h⟩ := band hf
  exact (Period21.square hn b (Measure22.square q n hn b) ha had one_pos hf h).1

theorem abs_L2 (hn : 0 < n) (hf : FoldPairs.test F) (b : Bool) :
    MemLp (fun z => ∑' i, ‖Period21.term q n b F i z‖) 2 (areaAt q) :=
  Piece07.memLp_abs_periodization q n hn b F hf (Measure22.diagonal q n hn b)

theorem bound (hn : 0 < n) (hf : FoldPairs.test F) {H : ℝ → ℂ} (hh : FoldPairs.test H) :
    Integrable (fun z => ‖Period21.series q 1 false F z‖ *
      ∑' i, ‖Period21.term q n true H i z‖) (areaAt q) :=
  (L2 one_pos hf false).norm.integrable_mul (abs_L2 hn hh true)

#print axioms abs_sum
#print axioms L2
#print axioms abs_L2
#print axioms bound
end Norm22
end R22
end GoldbachBelowTwo.Hydra051.Independent
