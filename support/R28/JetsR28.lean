import LimitR28
import WaveR28
import SubR28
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
namespace JetsR28
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x
variable {q : ℕ} [NeZero q] {A : Frame q true} {ι : Type} [Fintype ι] {S T : Set ℝ}
open EdgeR27 LimitR28
variable (J : Incident q)
def Trace (F : ℍ → ℂ) (f g : J.ι → ℕ → ℂ) : Prop :=
  ∀ l, LimitPairR27.Bdd (f l) ∧ LimitPairR27.Bdd (g l) ∧
    Near (bdy J F l) (f l) ∧ Near (der J F l) (g l)

theorem limit (F G : ℍ → ℂ) (f g u v : J.ι → ℕ → ℂ)
    (hf : Trace J F f g) (hg : Trace J G u v) :
    Tendsto (fun N => EdgeR27.wr J F G N -
      ∑ l, (f l N * conj (v l N) - g l N * conj (u l N))) atTop (𝓝 0) := by
  have L (l : J.ι) := (LimitR28.lim (hf l).2.2.1 (hg l).2.2.2 (hf l).1 (hg l).2.1).sub
      (LimitR28.lim (hf l).2.2.2 (hg l).2.2.1 (hf l).2.1 (hg l).1)
  have H := tendsto_finsetSum Finset.univ fun l _ => L l
  simp only [sub_zero,Finset.sum_const_zero] at H
  refine H.congr' (Eventually.of_forall fun N => ?_)
  simp only [EdgeR27.wr]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  abel


open FieldR28 SlabR28 PartsR28
theorem of_remainder (F : ℍ → ℂ) (l : J.ι) (W : FieldFn)
    (hf : FieldR28.Smooth (WaveR28.lift J F l)) (hw : FieldR28.Smooth W)
    (a b : ℕ → ℂ) (w : ∀ n x, W (level n) x = a n)
    (w' : ∀ n x, FieldR28.U W (level n) x = b n)
    (h : Vanishes (SlabR28.sample (WaveR28.lift J F l - W)) ∧
      Vanishes (SlabR28.sample (FieldR28.U (WaveR28.lift J F l - W)))) :
    LimitR28.Near (bdy J F l) a ∧ LimitR28.Near (der J F l) b := by
  have he (n : ℕ) (x : ℝ) : der J F l n x = FieldR28.U (WaveR28.lift J F l) (level n) x :=
    (PartialR28.du hf (level n) x).deriv
  unfold LimitR28.Near
  have d0 : SlabR28.sample (WaveR28.lift J F l - W) = fun n x => bdy J F l n x - a n := by
    funext n x
    simp only [SlabR28.sample, Pi.sub_apply,w]
    rfl
  have d1 : SlabR28.sample (FieldR28.U (WaveR28.lift J F l - W)) =
      fun n x => der J F l n x - b n := by
    funext n x
    simp only [SlabR28.sample,SubR28.dU hf hw,Pi.sub_apply,w',he]
  rw [d0,d1] at h
  exact h
#print axioms limit
#print axioms of_remainder
end JetsR28
end R28
end GoldbachBelowTwo.Hydra051.Independent
