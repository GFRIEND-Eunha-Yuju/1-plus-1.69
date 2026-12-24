import Z34U04
import Z34U05
import Z34U13
import Z34U14
import SplitR33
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
namespace R34
open R33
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
namespace CrossR34
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x
variable {q : ℕ} [NeZero q] {A : Frame q true} {J : Incident q}
open SeedR33
set_option maxHeartbeats 650000
def det (J : Incident q) (j l : J.ι) (y r : ℝ) (s : ℂ) :=
  (num J j l y s - num J j l 0 s * powY y (1 - s)) * (powY r s - powY r (1-s))

theorem div (J : Incident q) (j l : J.ι) (y r : ℝ) (s : ℂ) :
    det J j l y r s / Packet60.D q s =
    (SeedR33.val J j l y s - SeedR33.val J j l 0 s * powY y (1-s)) *
      (powY r s - powY r (1-s)) := by
  unfold det SeedR33.val
  rw [mul_div_right_comm, sub_div, mul_div_right_comm]

theorem cross (J : Incident q) (j l : J.ι)
    (h : ∀ᵐ t : ℝ, 0 < t → ∃ a b : ℂ, ∀ y : ℝ, ExplicitR33.mean J j l y t =
      a * powY y (spectral t) + b * powY y (1-spectral t)) (y r : ℝ) :
    det J j l y r = det J j l r y := by
  apply Lemma04.continue_ae (f:=det J j l y r) (g:=det J j l r y) (Lemma14.pair J j l y r) (Lemma14.pair J j l r y)
  filter_upwards [h] with t ht hp
  obtain ⟨a,b,he⟩ := ht hp
  apply (div_left_inj₀ (Regular60.denominator q t)).mp
  have h0 : ExplicitR33.mean J j l 0 t = a+b := by simp [he,SeedR33.powY]
  rw [div,div,axis_val,axis_val,axis_val,h0,he,he]
  exact Lemma13.cross _ _ _ _ _ _

theorem seed (J : Incident q) (j l : J.ι)
    (h : ∀ y r, det J j l y r = det J j l r y)
    (s : HalfPlane)
    (lim : Tendsto (fun n : ℕ => hor J j l n s / powY n s.1) atTop (𝓝 (delta j l)))
    (y : ℝ) :
    hor J j l y s = delta j l * powY y s.val + (hor J j l 0 s - delta j l) * powY y (1 - s.val) := by
  refine Lemma13.eliminate (fun x => hor J j l x s) (fun x => powY x s.val)
    (fun x => powY x (1-s.val)) (delta j l) (Lemma05.nz s.val) ?_ ((Lemma05.decay s).comp tendsto_natCast_atTop_atTop) lim y
  intro u r
  have e := congrArg (fun c => c / Packet60.D q s.1) (congrFun (h u r) s.1)
  rw [div,div,half,half,half] at e
  exact e

#print axioms div
#print axioms cross
#print axioms seed
end CrossR34
end R34
end GoldbachBelowTwo.Hydra051.Independent
