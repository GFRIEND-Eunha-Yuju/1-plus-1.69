import GroundR33
import ContinueR33
import OscR33
import SourcesR32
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
namespace R33
open R32 R31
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
namespace SeparateR33
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x
variable {q : ℕ} [NeZero q] {A : Frame q true} {J : Incident q}
theorem recover (J : Incident q) (a : SeedR33.Seed J) (b : OscR33.Small J) :
    LowerR33.Remainder J := by
  intro j
  filter_upwards [b j, ExplicitR33.agree J j, ExplicitR33.agree_axis J j] with t h e u ht
  obtain ⟨B,hB⟩ := h ht
  refine ⟨B, ?_⟩
  filter_upwards [hB, OscR33.pos J] with r hr hy
  have z : OscR33.avg J j t r =
      PlaneR32.wave0 (ExplicitR33.axis J) j ((Fintype.equivFin J.ι).symm r.1) t r.2 := by
    let l := (Fintype.equivFin J.ι).symm r.1
    have h := ContinueR33.mean_eq a j l r.2 t hy
    simp only [ExplicitR33.mean, ExplicitR33.curve, l, Equiv.apply_symm_apply, Prod.mk.eta,
      PlaneR32.wave0,PlaneR32.value,u] at h
    unfold OscR33.avg
    simp only [e]
    exact h
  rw [z] at hr
  exact hr

def Test : Prop :=
  ∀ (q : ℕ) [NeZero q], SeedR33.Seed (FixedR33.incident q) ∧ OscR33.Small (FixedR33.incident q) ∧
    LowerR32.Complete (FixedR33.incident q)

theorem toTest (h : Test) : GroundR33.Test := by
  intro q hq
  obtain ⟨a,b,c⟩ := h q
  exact ⟨recover _ a b,c⟩

#print axioms recover
#print axioms toTest
end SeparateR33
end R33
end GoldbachBelowTwo.Hydra051.Independent
