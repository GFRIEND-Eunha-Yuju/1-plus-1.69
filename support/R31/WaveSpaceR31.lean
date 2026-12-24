import PassR31
import Z31U16
import Z30U24
import FinalR30
import FinalR29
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
namespace R31
open R30
open R29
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
namespace WaveSpaceR31
open FourierR26
open R18.ClassicalTrace
attribute [local instance] Incident.fin Packet24.finite_area
variable {q : ℕ} [NeZero q] {A : Frame q true} {ι : Type} [Fintype ι] {S T : Set ℝ}
open MixR26 ScatterR26
variable (c : HeightR31.Cut A) (b d : ℝ → A.J.ι → ℂ)
include c
theorem mem (hs : Band S) (hb : Global b) :
    MemLp (SpectrumR25.wave A.J b S) 2 (areaAt q) :=
  (PassR31.pass c b hs (fun j => (hb j).restrict S)).1

theorem wave_add (hs : Band S) (hb : Global b) (hd : Global d) :
    SpectrumR25.wave A.J (b + d) S =ᵐ[areaAt q] SpectrumR25.wave A.J b S + SpectrumR25.wave A.J d S := by
  filter_upwards [AgreeR31.summable c b hs (fun j => (hb j).restrict S),
    AgreeR31.summable c d hs (fun j => (hd j).restrict S)] with z h1 h2
  rw [Pi.add_apply]
  unfold SpectrumR25.wave
  simp_rw [MixR26.mode_add]
  rw [integral_add h1 h2, mul_add]

def space (c : HeightR31.Cut A) : Submodule ℂ (Lp ℂ 2 (areaAt q)) where
  carrier := {v | ∃ b S, ∃ hs : Band S, ∃ hb : Global b,
    (mem c b hs hb).toLp _ = v}
  zero_mem' := by
    have he : Band ∅ := ⟨⟨MeasurableSet.empty,0,empty_subset _⟩,1,one_pos,empty_subset _⟩
    have h0 : Global (0 : ℝ → A.J.ι → ℂ) := fun _ => MemLp.zero
    refine ⟨0,∅,he,h0,Eq.trans ?_ (MemLp.toLp_zero MemLp.zero)⟩
    apply MemLp.toLp_congr
    filter_upwards with z
    simp [SpectrumR25.wave]
  add_mem' := by
    rintro _ _ ⟨b,S,hs,hb,rfl⟩ ⟨d,T,ht,hd,rfl⟩
    have h1 : Global (mask S b) := fun j => (hb j).indicator hs.seg.1.nullMeasurableSet
    have h2 : Global (mask T d) := fun j => (hd j).indicator ht.seg.1.nullMeasurableSet
    refine ⟨mask S b + mask T d,S ∪ T,MixR26.union hs ht,fun j => (h1 j).add (h2 j),?_⟩
    rw [← MemLp.toLp_add]
    apply MemLp.toLp_congr
    have hw := wave_add c _ _ (MixR26.union hs ht) h1 h2
    rwa [shift A.J b hs subset_union_left,shift A.J d ht subset_union_right] at hw
  smul_mem' := by
    rintro a _ ⟨b,S,hs,hb,rfl⟩
    refine ⟨a • b,S,hs,fun j => (hb j).const_smul a,?_⟩
    rw [← MemLp.toLp_const_smul]
    exact MemLp.toLp_congr _ _ (Filter.EventuallyEq.of_eq (MixR26.scale A.J b S a))
#print axioms mem
#print axioms wave_add
#print axioms space
end WaveSpaceR31
end R31
end GoldbachBelowTwo.Hydra051.Independent
