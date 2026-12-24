import PairR25
import TailR25
import Z25U04
import Z25U12
import Z25U14
import CuspPatch24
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
namespace R25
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
namespace LowerR25
open SpectrumR25 BisectR25 R18.ClassicalTrace Columns23
attribute [local instance] Incident.fin Packet24.finite_area
variable {q : ℕ} [NeZero q] {A : Frame q true} {X : ℍ → ℂ}
variable {o : Bool} {S T : Set ℝ}

open PairR25
theorem cut_bound (ho : SpectrumR25.Orthogonal A o) (hx : Space23.Good q X)
    (hd : Summable (fun i => ‖d A.C X i‖^2))
    (he : ∀ j, MemLp (fun t => e A.J X t j) 2 volume)
    (a : ℕ → ℂ) (M : ℕ) (b : ℝ → A.J.ι → ℂ) (hs : SpectrumR25.segment S) (hs' : S ⊆ SpectrumR25.side o)
    (hb : ∀ j, MemLp (fun t => b t j) 2 volume) :
    Parse23.mass q X ≤ total A X o +
      (∫ z, ‖SpectrumR25.series A a M b S z-X z‖^2 ∂areaAt q) := by
  obtain ⟨hm,hi⟩ := Lemma14.fubini_cut A X hx b hb
  obtain ⟨V,ht,hF⟩ := Lemma04.measurable_cut (areaAt q)
    (fun t z => SpectrumR25.mode A.J b t z * conj (X z)) hm hi
  have sub (N) := sub_segment hs (hs.1.inter (ht.measurableSet N)) inter_subset_left
  have hsub (N : ℕ) : S ∩ V N ⊆ SpectrumR25.side o := inter_subset_left.trans hs'
  have hf (N) : PairR25.joint A X b (S ∩ V N) :=
    (hF N).mono_measure (Measure.prod_mono (Measure.restrict_mono inter_subset_right le_rfl) le_rfl)
  have d0 := TailR25.tail_converges ho a M b hs hs' hb V ht
  have p := (GramR25.gram ho a M b hs hs' (fun j => (hb j).restrict S)).1
  have pv := fun N => (GramR25.gram ho a M b (sub N) (hsub N)
    (fun j => (hb j).restrict _)).1
  have hl := Lemma12.approx hx.two p pv d0
  exact ge_of_tendsto (hl.const_add (total A X o)) (Eventually.of_forall
    (fun N => PairR25.bound ho hx hd he a M b (sub N) (hsub N) hb (hf N)))

theorem lower (ho : SpectrumR25.Orthogonal A o) (hx : Space23.Good q X)
    (hd : Summable (fun i => ‖d A.C X i‖^2))
    (he : ∀ j, MemLp (fun t => e A.J X t j) 2 volume)
    (hn : SpectrumR25.density A o X) : Parse23.mass q X ≤ total A X o := by
  apply le_of_forall_pos_le_add
  intro ε heps
  obtain ⟨a,M,b,S,hs,hs',hb,h⟩ := hn ε heps
  exact (cut_bound ho hx hd he a M b hs hs' hb).trans (by gcongr)
#print axioms cut_bound
#print axioms lower
end LowerR25
end R25
end GoldbachBelowTwo.Hydra051.Independent
