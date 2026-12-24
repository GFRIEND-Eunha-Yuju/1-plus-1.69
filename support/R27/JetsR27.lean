import LimitPairR27
import EdgeR27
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
namespace JetsR27
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x
variable {q : ℕ} [NeZero q] {A : Frame q true} {ι : Type} [Fintype ι] {S T : Set ℝ}
open EdgeR27 LimitPairR27
variable (J : Incident q)
def Trace (F : ℍ → ℂ) (f g : J.ι → ℕ → ℂ) : Prop :=
  ∀ l, LimitPairR27.Bdd (f l) ∧ LimitPairR27.Bdd (g l) ∧
    Near (bdy J F l) (f l) ∧ Near (der J F l) (g l)

theorem limit (F G : ℍ → ℂ) (f g u v : J.ι → ℕ → ℂ)
    (hf : Trace J F f g) (hg : Trace J G u v) :
    Tendsto (fun N => EdgeR27.wr J F G N -
      ∑ l, (f l N * conj (v l N) - g l N * conj (u l N))) atTop (𝓝 0) := by
  have L (l : J.ι) := (LimitPairR27.lim (hf l).2.2.1 (hg l).2.2.2 (hf l).1 (hg l).2.1).sub
      (LimitPairR27.lim (hf l).2.2.2 (hg l).2.2.1 (hf l).2.1 (hg l).1)
  have H := tendsto_finsetSum Finset.univ fun l _ => L l
  simp only [sub_zero,Finset.sum_const_zero] at H
  refine H.congr' (Eventually.of_forall fun N => ?_)
  simp only [EdgeR27.wr]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  abel

theorem bounded (P : Scattering ι) (j l : ι) (t : ℝ) :
    LimitPairR27.Bdd (fun N => FluxR26.boundary P j l N t) ∧
    LimitPairR27.Bdd (fun N => FluxR26.normal P j l N t) := by
  refine ⟨⟨‖delta j l‖ + ‖P.phi j l t‖, by positivity, ?_⟩,
    ⟨‖(t:ℂ)*Complex.I‖ * (‖delta j l‖ + ‖P.phi j l t‖), by positivity, ?_⟩⟩
  · intro N
    unfold FluxR26.boundary
    refine (norm_add_le _ _).trans ?_
    simp only [norm_mul,FourierR26.osc_norm,mul_one,le_refl]
  · intro N
    unfold FluxR26.normal
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) (norm_nonneg _)
    simp only [norm_mul,FourierR26.osc_norm,mul_one,le_refl]

#print axioms limit
#print axioms bounded
end JetsR27
end R27
end GoldbachBelowTwo.Hydra051.Independent
