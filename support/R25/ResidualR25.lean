import CuspR25
import Z25U16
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
namespace ResidualR25
open SpectrumR25 BisectR25 R18.ClassicalTrace Columns23
attribute [local instance] Incident.fin Packet24.finite_area
variable {q : ℕ} [NeZero q] {A : Frame q true} {X : ℍ → ℂ}
variable {o : Bool} {S T : Set ℝ}

open CuspR25
def residual (A : Frame q true) (o : Bool) (X : ℍ → ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (Y : ℍ → ℂ) (b : ℝ → A.J.ι → ℂ) (S : Set ℝ),
    Smooth q Y ∧ SpectrumR25.segment S ∧ S ⊆ SpectrumR25.side o ∧ (∀ j, MemLp (fun t => b t j) 2 volume) ∧
    (∫ z, ‖Y z + SpectrumR25.wave A.J b S z - X z‖^2 ∂areaAt q) < ε

def Positive : Prop :=
  ∀ (q : ℕ) [NeZero q], ∃ A : Frame q true, SpectrumR25.Orthogonal A true ∧
    ∀ X, Space23.Good q X → Small24.Small q X → residual A true X

theorem dense (h : SpectrumR25.Orthogonal A o) (hx : Space23.Good q X)
    (hr : residual A o X) : SpectrumR25.density A o X := by
  intro ε he
  obtain ⟨Y,b,S,hy,hs,ho,hb,herr⟩ := hr (ε/4) (by positivity)
  obtain ⟨N,hn⟩ := ((cusp_l2 A.C hy).eventually (gt_mem_nhds (show 0 < ε/4 by positivity))).exists
  have hw := (h.packet b S hs ho (fun j => (hb j).restrict S)).2.1
  let a := left A.C Y
  have hd : MemLp (SpectrumR25.disc A.C a N) 2 (areaAt q) := (Lemma07.cusp_gram A.C N a).1
  have tri := Lemma16.triangle_sq (areaAt q) (SpectrumR25.series A a N b S)
    (Y + SpectrumR25.wave A.J b S) X (hd.add hw) (hy.mem.add hw) hx.two
  simp only [SpectrumR25.series,Pi.add_apply,add_sub_add_right_eq_sub,a] at tri
  refine ⟨a,N,b,S,hs,ho,hb,tri.trans_lt ?_⟩
  linarith only [herr,hn]

#print axioms dense
end ResidualR25
end R25
end GoldbachBelowTwo.Hydra051.Independent
