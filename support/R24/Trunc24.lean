import Spectral24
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
namespace R24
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
namespace Trunc24
open Packet24 Small24 Columns23 R18.ClassicalTrace Cell24
attribute [local instance] Incident.fin finite_area finite_band
variable {q : ℕ} [NeZero q] {X : ℍ → ℂ}

def product (J : Incident q) (X : ℍ → ℂ) (p : ℝ × ℍ) :=
  Packet24.U J X p.1 p.2 * conj (X p.2)

theorem measurable_prod (A : Frame q true) (hx : Space23.Good q X) :
    AEStronglyMeasurable (product A.J X) (volume.prod (areaAt q)) := by
  have hm := Spectral24.joint A hx
  unfold product
  simp only [Packet24.U,Finset.sum_mul,mul_assoc]
  apply Finset.aestronglyMeasurable_fun_sum
  intro j _
  exact (Complex.continuous_conj.comp_aestronglyMeasurable
    (Packet24.measurable hm j)).comp_fst.mul (hm j)

theorem integrable_fibres (A : Frame q true) (hx : Space23.Good q X) :
    ∀ᵐ t : ℝ, Integrable (fun z => product A.J X (t,z)) (areaAt q) := by
  have ht : ∀ᵐ t : ℝ, ∀ j : A.J.ι, Space23.dual q
      (fun z => A.J.E j z (spectral t)) X := by
    rw [ae_all_iff]
    intro j
    filter_upwards [Part06.eis_reg A j] with t ht
    exact hx.test _ ht.1 ht.2
  filter_upwards [ht] with t h
  simp only [product,Packet24.U,Finset.sum_mul,mul_assoc]
  exact integrable_finsetSum _ (fun j _ => Integrable.const_mul (h j) _)

def cost (J : Incident q) (X : ℍ → ℂ) (t : ℝ) :=
  ∫ z, ‖product J X (t,z)‖ ∂areaAt q
theorem cost_meas (A : Frame q true) (hx : Space23.Good q X) :
    AEStronglyMeasurable (cost A.J X) volume :=
  (measurable_prod A hx).norm.integral_prod_right'

def window (A : Frame q true) (hx : Space23.Good q X) (N : ℕ) : Set ℝ :=
  Icc (-(N:ℝ)) N ∩ {t | (cost_meas A hx).mk (cost A.J X) t ≤ N}

theorem cover (A : Frame q true) (hx : Space23.Good q X) :
    AECover volume atTop (window A hx) := by
  refine ⟨ae_of_all _ (fun t => ?_), fun N => measurableSet_Icc.inter
    (measurableSet_le (cost_meas A hx).measurable_mk measurable_const)⟩
  have h : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [h.eventually (eventually_ge_atTop (-t)), h.eventually (eventually_ge_atTop t),
    h.eventually (eventually_ge_atTop ((cost_meas A hx).mk (cost A.J X) t))] with n a b c
  exact ⟨⟨neg_le.mp a,b⟩,c⟩

theorem local_integral (A : Frame q true) (hx : Space23.Good q X) (N : ℕ) :
    Integrable (product A.J X) ((volume.restrict (window A hx N)).prod (areaAt q)) := by
  refine (integrable_prod_iff ((measurable_prod A hx).mono_measure
    (Measure.prod_mono Measure.restrict_le_self le_rfl))).mpr
      ⟨ae_restrict_of_ae (integrable_fibres A hx),?_⟩
  have b : IntegrableOn (fun _ : ℝ => (N:ℝ)) (window A hx N) :=
    (continuous_const.integrableOn_Icc (a := -(N:ℝ)) (b := (N:ℝ))).mono_set inter_subset_left
  refine b.mono' (cost_meas A hx).restrict ?_
  filter_upwards [ae_restrict_mem ((cover A hx).measurableSet N),
    ae_restrict_of_ae (cost_meas A hx).ae_eq_mk] with t ht he
  have hn : 0 ≤ cost A.J X t := integral_nonneg fun z => norm_nonneg _
  change ‖cost A.J X t‖ ≤ (N:ℝ)
  rw [Real.norm_of_nonneg hn,he]
  exact ht.2
#print axioms measurable_prod
#print axioms integrable_fibres
#print axioms cover
#print axioms local_integral
end Trunc24
end R24
end GoldbachBelowTwo.Hydra051.Independent
