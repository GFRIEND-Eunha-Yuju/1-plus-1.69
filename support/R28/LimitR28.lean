import SlabR28
import Z28U04
import Z28U05
import Z28U18
import Z28U19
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
namespace R28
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
namespace LimitR28
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x
variable {q : ℕ} [NeZero q] {A : Frame q true} {ι : Type} [Fintype ι] {S T : Set ℝ}
open SlabR28
variable {f g : ℕ → ℝ → ℂ} {a b : ℕ → ℂ}
def Near (u : ℕ → ℝ → ℂ) (a : ℕ → ℂ) : Prop :=
  Vanishes (fun n x => u n x - a n)
theorem normlim (hf : Vanishes f) :
    Tendsto (fun n => Real.sqrt (∫ x, ‖f n x‖^2 ∂CollarR26.dx)) atTop (𝓝 0) := by
  simpa only [Real.sqrt_zero] using hf.2.sqrt
theorem meanlim (hf : Vanishes f) :
    Tendsto (fun n => ∫ x, f n x ∂CollarR26.dx) atTop (𝓝 0) :=
  squeeze_zero_norm (fun n => Lemma18.mean_bound _ (hf.1 n)) (normlim hf)
theorem pairlim (hf : Vanishes f) (hg : Vanishes g) :
    Tendsto (fun n => ∫ x, f n x * conj (g n x) ∂CollarR26.dx) atTop (𝓝 0) := by
  refine squeeze_zero_norm (fun n => Lemma04.cauchy _ _ (hf.1 n) (hg.1 n)) ?_
  simpa only [mul_zero] using (normlim hf).mul (normlim hg)
theorem lim (hf : Near f a) (hg : Near g b) (ha : LimitPairR27.Bdd a) (hb : LimitPairR27.Bdd b) :
    Tendsto (fun n => (∫ x, f n x * conj (g n x) ∂CollarR26.dx) - a n * conj (b n)) atTop (𝓝 0) := by
  have h := Lemma19.cross_limit_add (meanlim hf) (meanlim hg) ha hb (pairlim hf hg)
  refine h.congr' (Eventually.of_forall fun n => ?_)
  have e := Lemma05.decompose _ _ (a n) (b n) (hf.1 n) (hg.1 n)
  simp only [show ∀ x y : ℂ, y + (x-y) = x from fun x y => by abel] at e
  dsimp only
  rw [e]
  abel
#print axioms meanlim
#print axioms pairlim
#print axioms lim
end LimitR28
end R28
end GoldbachBelowTwo.Hydra051.Independent
