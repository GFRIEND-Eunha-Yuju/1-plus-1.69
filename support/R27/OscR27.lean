import FrontR27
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
namespace R27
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
namespace OscR27
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x
variable {q : ℕ} [NeZero q] {A : Frame q true} {ι : Type} [Fintype ι] {S T : Set ℝ}
open AtlasR27 VolumeR27
variable (J : Incident q) (P : Scattering J.ι) (F : ℍ → ℂ) (j : J.ι) (t : ℝ)
def err (r : Base J.ι) (x : ℝ) := ‖F (OrbitR27.point J r x) - avg0 P j t r‖
theorem hor (hf : Continuous F) (r : Base J.ι) : Continuous (err J P F j t r) := by
  have hz : Continuous (fun x => hpt x (VolumeR27.height r.2) (VolumeR27.pos r.2)) := by
    apply UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr
    change Continuous (fun x : ℝ => (x:ℂ) + (VolumeR27.height r.2 : ℂ) * Complex.I)
    fun_prop
  exact ((hf.comp (hz.const_smul (J.σ ((Fintype.equivFin J.ι).symm r.1)))).sub
    (continuous_const (y := avg0 P j t r))).norm

theorem vert (hf : Continuous F) (l : Fin (Fintype.card J.ι)) (x : ℝ) :
    Continuous (fun y => err J P F j t (l,y) x) := by
  have hz : Continuous (fun y => hpt x (VolumeR27.height y) (VolumeR27.pos y)) := by
    apply UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr
    change Continuous (fun y : ℝ => (x:ℂ) + (VolumeR27.height y : ℂ) * Complex.I)
    unfold VolumeR27.height
    fun_prop
  let c := (Fintype.equivFin J.ι).symm l
  have hc : Continuous (ConstantR27.value P j c t) :=
    continuous_iff_continuousAt.mpr fun y => (ConstantR27.d1 P j c t y).continuousAt
  have hw : Continuous (ConstantR27.wave0 P j c t) :=
    (show Continuous (fun y : ℝ => (Real.exp (Real.pi*y) : ℂ)) by fun_prop).mul hc
  exact ((hf.comp (hz.const_smul (J.σ c))).sub hw).norm

#print axioms hor
#print axioms vert
end OscR27
end R27
end GoldbachBelowTwo.Hydra051.Independent
