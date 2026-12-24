import BisectR25
import Z25U07
import Z25U08
import Z25U09
import Z25U11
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
namespace GramR25
open SpectrumR25 BisectR25 R18.ClassicalTrace Columns23
attribute [local instance] Incident.fin Packet24.finite_area
variable {q : ℕ} [NeZero q] {A : Frame q true} {X : ℍ → ℂ}
variable {o : Bool} {S T : Set ℝ}
theorem gram (ho : SpectrumR25.Orthogonal A o) (a : ℕ → ℂ) (M : ℕ)
    (b : ℝ → A.J.ι → ℂ) (hs : SpectrumR25.segment S) (hs' : S ⊆ SpectrumR25.side o) (hb : SpectrumR25.Sq S b) :
    MemLp (SpectrumR25.series A a M b S) 2 (areaAt q) ∧
    Parse23.mass q (SpectrumR25.series A a M b S) = SpectrumR25.cost a M b S := by
  obtain ⟨hd,hD⟩ := Lemma07.cusp_gram A.C M a
  obtain ⟨_,hw,hW,hw0⟩ := ho.packet b S hs hs' hb
  have he := Lemma08.orthogonal _ _ (Lemma07.cusp_L2 A.C) _ hw hw0 a M
  refine ⟨hd.add hw,?_⟩
  exact (Lemma09.mass_add hd hw he).trans (congrArg₂ (· + ·) hD hW)

theorem window_sq (A : Frame q true) (hx : Space23.Good q X) (N : ℕ) :
    SpectrumR25.Sq (W A hx N) (reflected A.J X) :=
  Lemma11.truncate_conj (e A.J X) _ (fun j =>
    (Packet24.measurable (Spectral24.joint A hx) j).restrict)
    (Adapt24.formula A hx _ N (Trunc24.local_integral A hx N)).2

theorem split_cost (A : Frame q true) (hx : Space23.Good q X) (N : ℕ) :
    (SpectrumR25.cost (left A.C X) N (reflected A.J X) (W A hx N ∩ SpectrumR25.side true) +
      SpectrumR25.cost (left A.C X) N (reflected A.J X) (W A hx N ∩ SpectrumR25.side false)) / 2 =
      Window24.cut (d A.C X) (e A.J X) (W A hx) N := by
  have sp := Lemma11.split_energy _ _ _ (side_meas true) (window_sq A hx N)
  rw [show SpectrumR25.side false = (SpectrumR25.side true)ᶜ from rfl]
  unfold SpectrumR25.cost SpectrumR25.energy
  rw [show ∀ r s t u : ℝ, (r + u*s + (r + u*t))/2 = r+u/2*(s+t) by intros; ring,
    sp, SpectrumR25.scale]
  simp only [BisectR25.left,BisectR25.reflected,Window24.cut,Complex.norm_conj,starRingEnd_apply,
    norm_star]

theorem finite_bound (A : Frame q true) (hx : Space23.Good q X)
    (ho : ∀ o, SpectrumR25.Orthogonal A o) (N : ℕ) :
    MemLp (Adapt24.partialSum A.C A.J X (W A hx) N) 2 (areaAt q) ∧
    Parse23.mass q (Adapt24.partialSum A.C A.J X (W A hx) N) ≤
      Window24.cut (d A.C X) (e A.J X) (W A hx) N := by
  let F (o : Bool) := SpectrumR25.series A (left A.C X) N (reflected A.J X) (W A hx N ∩ SpectrumR25.side o)
  have p (o : Bool) := gram (ho o) (left A.C X) N (reflected A.J X)
    (sub_segment (seg A hx N) ((seg A hx N).1.inter (side_meas o)) inter_subset_left)
    inter_subset_right (sq_sub (window_sq A hx N) inter_subset_left)
  have e0 := BisectR25.phase A hx N ho (window_sq A hx N)
  have hi : MemLp (fun z => (F true z + F false z) / 2) 2 (areaAt q) := by
    simp only [div_eq_mul_inv]
    exact ((p true).1.add (p false).1).mul_const _
  refine ⟨hi.ae_eq (EventuallyEq.symm e0), ?_⟩
  unfold Parse23.mass
  rw [show (∫ z, ‖Adapt24.partialSum A.C A.J X (W A hx) N z‖^2 ∂areaAt q) =
       (∫ z, ‖(F true z + F false z) / 2‖^2 ∂areaAt q) from
        integral_congr_ae (e0.mono fun z hz => congrArg (fun u : ℂ => ‖u‖^2) hz)]
  refine (Lemma09.average_le (p true).1 (p false).1).trans_eq ?_
  exact (congrArg₂ (fun x y : ℝ => (x+y)/2) (p true).2 (p false).2).trans (split_cost A hx N)
#print axioms gram
#print axioms window_sq
#print axioms split_cost
#print axioms finite_bound
end GramR25
end R25
end GoldbachBelowTwo.Hydra051.Independent
