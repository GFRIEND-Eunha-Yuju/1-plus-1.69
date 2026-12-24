import RemainderR31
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
namespace EdgesR31
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x
variable {q : ℕ} [NeZero q] {A : Frame q true} {ι : Type} [Fintype ι] {S T : Set ℝ}
open FieldR28
open PartialR28 PartsR28 EdgeR27 SlabR28
theorem eis (b : RawR31.Exterior A) (j : A.J.ι) :
    ∀ᵐ t : ℝ, 0 < t →
    (∀ l, FieldR28.Smooth (WaveR28.lift A.J (RealizationR27.E A.J j t) l) ∧
      FieldR28.PDE (WaveR28.lift A.J (RealizationR27.E A.J j t) l) (t^2)) →
    JetsR28.Trace A.J (RealizationR27.E A.J j t)
      (fun l n => FluxR26.boundary b.P j l n t) (fun l n => FluxR26.normal b.P j l n t) := by
  filter_upwards [RemainderR31.eis b j, R28.Lemma23.eis_scaled_periodic A j] with t hv hp h ht l
  obtain ⟨hs,hw⟩ := ht l
  have hb := JetsR27.bounded b.P j l t
  refine ⟨hb.1,hb.2,?_⟩
  have h0 := WaveR28.smooth b.P j l t
  apply JetsR28.of_remainder _ _ _ _ hs h0
  · exact fun n _ => R28.Lemma16.value_level b.P j l t n
  · rw [WaveR28.vert]
    exact fun n _ => R28.Lemma16.slope_level b.P j l t n
  · exact SlabR28.decay (SubR28.smooth hs h0)
      (SubR28.periodic (fun u x => hp l u x) (fun _ _ => rfl))
      (SubR28.equation hs h0 hw (WaveR28.pde b.P j l t)) (hv h l)

theorem cusp (A : Frame q true) (i : ℕ)
    (ht : ∀ l, FieldR28.Smooth (WaveR28.lift A.J (A.C.form i) l) ∧
      FieldR28.PDE (WaveR28.lift A.J (A.C.form i) l) (A.C.ev i - 1/4)) :
    JetsR28.Trace A.J (A.C.form i) (fun _ _ => 0) (fun _ _ => 0) := by
  intro l
  obtain ⟨hs,hw⟩ := ht l
  have h : LimitPairR27.Bdd (fun _ => 0) := ⟨0,le_rfl,fun _ => by simp⟩
  have hp : FieldR28.Periodic (WaveR28.lift A.J (A.C.form i) l) :=
    fun u x => R28.Lemma22.scaled_periodic A.J A.C i l u x
  have hv := SlabR28.decay hs hp hw (RemainderR31.cusp A i l)
  have he (n : ℕ) (x : ℝ) :
      der A.J (A.C.form i) l n x = FieldR28.U (WaveR28.lift A.J (A.C.form i) l) (level n) x :=
    (du hs (level n) x).deriv
  refine ⟨h,h,?_⟩
  simp only [LimitR28.Near, sub_zero, he]
  exact hv
#print axioms eis
#print axioms cusp
end EdgesR31
end R31
end GoldbachBelowTwo.Hydra051.Independent
