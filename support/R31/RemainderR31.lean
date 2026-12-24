import RawR31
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
namespace RemainderR31
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x
variable {q : ℕ} [NeZero q] {A : Frame q true} {ι : Type} [Fintype ι] {S T : Set ℝ}
open EdgeR27 LimitPairR27 AtlasR27 VolumeR27
variable (b : RawR31.Exterior A)
theorem eis (j : A.J.ι) : ∀ᵐ t : ℝ, 0 < t → ∀ l,
    SlabR28.Bound (WaveR28.lift A.J (RealizationR27.E A.J j t) l - WaveR28.wave b.P j l t) := by
  filter_upwards [R27.Lemma15.spatial q A.J j,b.modes j] with t ht h hp l
  obtain ⟨B,hB⟩ := h hp
  rw [b.measure] at hB
  let F := RealizationR27.E A.J j t
  have hf : Continuous F := ht
  have h1 : ∀ᵐ r ∂cyl A.J.ι, ∀ᵐ x ∂CollarR26.dx, OscR27.err A.J b.P F j t r x ≤ B :=
    hB.mono fun _ hr => hr.2
  have h2 (y : ℝ) := SupportR27.extend_bound (OscR27.hor A.J b.P F j t hf)
    (OscR27.vert A.J b.P F j t hf) h1 ((Fintype.equivFin A.J.ι) l) (y:=y)
  refine ⟨B,?_⟩
  intro u hu
  filter_upwards [h2 (u/(2*Real.pi)) (by positivity)] with x hx
  exact (R28.Lemma15.bdy_scaled A.J j l b.P t u x).trans_le (mul_le_mul_of_nonneg_left hx (Real.exp_pos _).le)

theorem cusp (A : Frame q true) (i : ℕ) (l : A.J.ι) :
    SlabR28.Bound (WaveR28.lift A.J (A.C.form i) l) := by
  obtain ⟨B,hB⟩ := (R27.Lemma13.smooth q A.C i).bdd
  refine ⟨B,fun u _ => Eventually.of_forall fun x => ?_⟩
  simp only [WaveR28.lift,EdgeR27.scaled,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_left (hB _) (Real.exp_pos _).le
#print axioms eis
#print axioms cusp
end RemainderR31
end R31
end GoldbachBelowTwo.Hydra051.Independent
