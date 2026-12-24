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
namespace SupportR27
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x
variable {q : ℕ} [NeZero q] {A : Frame q true} {ι : Type} [Fintype ι] {S T : Set ℝ}
open AtlasR27 VolumeR27
theorem section_ae {p : Base ι → Prop} (hp : ∀ᵐ r ∂cyl ι, p r) (l : Fin (Fintype.card ι)) :
    ∀ᵐ y ∂volume.restrict (Ioi (0:ℝ)), p (l,y) := by
  unfold cyl at hp
  rw [ae_withDensity_iff (by fun_prop)] at hp
  have h := Measure.ae_count_iff.mp (Measure.ae_ae_of_ae_prod hp) l
  filter_upwards [h] with y hy
  exact hy (by positivity)

theorem hor {u : ℝ → ℝ} (hc : Continuous u) {B : ℝ}
    (h : ∀ᵐ x ∂CollarR26.dx, u x ≤ B) {x : ℝ} (hx : x ∈ Ioc (0:ℝ) 1) : u x ≤ B := by
  have H : (fun y => max (u y) B) =ᵐ[volume.restrict (Ioc (0:ℝ) 1)] (fun _ => B) :=
    h.mono fun _ hy => max_eq_right hy
  have e := Measure.eqOn_Ioc_of_ae_eq volume H (hc.max continuous_const).continuousOn
    continuous_const.continuousOn hx
  exact max_eq_right_iff.mp e
theorem vert {u : ℝ → ℝ} (hc : Continuous u) {B : ℝ}
    (h : ∀ᵐ x ∂volume.restrict (Ioi (0:ℝ)), u x ≤ B) {x : ℝ} (hx : 0 < x) : u x ≤ B := by
  have H : (fun y => max (u y) B) =ᵐ[volume.restrict (Ioi (0:ℝ))] (fun _ => B) :=
    h.mono fun _ hy => max_eq_right hy
  have e := Measure.eqOn_open_of_ae_eq H isOpen_Ioi (hc.max continuous_const).continuousOn
    continuous_const.continuousOn (show x ∈ Ioi (0:ℝ) from hx)
  exact max_eq_right_iff.mp e

theorem extend_bound {u : Base ι → ℝ → ℝ} (hh : ∀ r, Continuous (u r))
    (hv : ∀ l x, Continuous (fun y => u (l,y) x)) {B : ℝ}
    (h : ∀ᵐ r ∂cyl ι, ∀ᵐ x ∂CollarR26.dx, u r x ≤ B) (l : Fin (Fintype.card ι)) {y : ℝ} (hy : 0 < y) :
    ∀ᵐ x ∂CollarR26.dx, u (l,y) x ≤ B := by
  have hm : ∀ᵐ x ∂CollarR26.dx, x ∈ Ioc (0:ℝ) 1 := ae_restrict_mem measurableSet_Ioc
  filter_upwards [hm] with x hx
  exact vert (hv l x) ((section_ae h l).mono fun z hz => hor (hh (l,z)) hz hx) hy
#print axioms extend_bound
end SupportR27
end R27
end GoldbachBelowTwo.Hydra051.Independent
