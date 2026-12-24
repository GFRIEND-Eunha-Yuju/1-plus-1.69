import AtlasR27
import Z27U04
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
namespace CutoffR27
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x
variable {q : ℕ} [NeZero q] {A : Frame q true} {ι : Type} [Fintype ι] {S T : Set ℝ}
open AtlasR27
attribute [local instance] Atlas.sf AtlasR27.sf
variable (a : Atlas q ι)
def avg (F : ℍ → ℂ) (r : Base ι) : ℂ := ∫ x, F (a.z (r,x)) ∂dx
def cut (N : ℕ) (F : ℍ → ℂ) (w : ℍ) : ℂ :=
  if (a.r w).2 ≤ N then F w else F w - avg a F (a.r w)

theorem inner_eq (N : ℕ) (F : ℍ → ℂ) {z : ℍ} (hz : z ∈ AtlasR27.D a N) :
    cut a N F z = F z := if_pos (show (a.r z).2 ≤ N from hz)

theorem horizontal {r : Base ι} {w : ℍ} (N : ℕ) (F : ℍ → ℂ) (e : a.r w = r) :
    cut a N F w = F w - (if r.2 ≤ N then 0 else avg a F r) := by
  unfold cut
  rw [e]
  split <;> simp

theorem meas (N : ℕ) {F : ℍ → ℂ} (h : Measurable F) : Measurable (cut a N F) := by
  have hm : Measurable (avg a F) :=
    (h.comp a.mz).stronglyMeasurable.integral_prod_right'.measurable
  exact Measurable.ite (core_ms a N) h (h.sub (hm.comp a.mr))

theorem joint (N : ℕ) {E : ℝ → ℍ → ℂ} (h : Measurable (Function.uncurry E)) :
    Measurable (fun p : ℝ × ℍ => cut a N (E p.1) p.2) := by
  have hm := (Lemma04.horizontal_meas E h a.z a.mz).comp
    (measurable_fst.prodMk (a.mr.comp measurable_snd))
  exact Measurable.ite (measurable_snd (core_ms a N)) h (h.sub hm)

#print axioms inner_eq
#print axioms horizontal
#print axioms meas
#print axioms joint
end CutoffR27
end R27
end GoldbachBelowTwo.Hydra051.Independent
