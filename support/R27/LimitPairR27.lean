import Z27U03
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
namespace LimitPairR27
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x
variable {q : ℕ} [NeZero q] {A : Frame q true} {ι : Type} [Fintype ι] {S T : Set ℝ}
def Near (u : ℕ → ℝ → ℂ) (a : ℕ → ℂ) : Prop :=
  ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ᶠ N in atTop,
    Measurable (u N) ∧ ∀ᵐ x ∂CollarR26.dx, ‖u N x - a N‖ ≤ e N
def Bdd (a : ℕ → ℂ) : Prop := ∃ C : ℝ, 0 ≤ C ∧ ∀ N, ‖a N‖ ≤ C

theorem real_one : CollarR26.dx.real univ = 1 := by
  simp [Measure.real, CollarR26.dx, Real.volume_Ioc]
theorem lim {u v : ℕ → ℝ → ℂ} {a b : ℕ → ℂ}
    (hu : Near u a) (hv : Near v b) (ha : Bdd a) (hb : Bdd b) :
    Tendsto (fun N => (∫ x, u N x * conj (v N x) ∂CollarR26.dx) - a N * conj (b N)) atTop (𝓝 0) := by
  obtain ⟨e,he,hU⟩ := hu
  obtain ⟨g,hg,hV⟩ := hv
  obtain ⟨C,hC,hA⟩ := ha
  obtain ⟨D,hD,hB⟩ := hb
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h0 : Tendsto (fun N => e N * (g N + D) + C * g N) atTop (𝓝 0) := by
    simpa using (he.mul (hg.add_const D)).add (hg.const_mul C)
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h0
  filter_upwards [hU,hV] with N hu' hv'
  have bound (x : ℝ) (h : ‖v N x - b N‖ ≤ g N) : ‖v N x‖ ≤ g N + D :=
    (norm_le_norm_sub_add _ _).trans (add_le_add h (hB _))
  have hi : Integrable (fun x => u N x * conj (v N x)) CollarR26.dx := by
    have hm : Measurable (fun x => u N x * conj (v N x)) :=
      hu'.1.mul (Complex.continuous_conj.measurable.comp hv'.1)
    apply Integrable.of_bound hm.aestronglyMeasurable ((e N+C)*(g N+D))
    filter_upwards [hu'.2,hv'.2] with x hx hy
    rw [norm_mul,Complex.norm_conj]
    exact mul_le_mul ((norm_le_norm_sub_add _ _).trans (add_le_add hx (hA _)))
      (bound x hy) (norm_nonneg _) ((norm_nonneg _).trans
        ((norm_le_norm_sub_add _ _).trans (add_le_add hx (hA _))))
  rw [← Lemma03.mean_const (a N * conj (b N)), ← integral_sub hi (integrable_const _)]
  have h : ∀ᵐ x ∂CollarR26.dx, ‖u N x * conj (v N x) - a N * conj (b N)‖ ≤
      e N * (g N+D) + C * g N := by
    filter_upwards [hu'.2,hv'.2] with x hx hy
    rw [show u N x * conj (v N x) - a N * conj (b N) =
      (u N x - a N) * conj (v N x) + a N * conj (v N x - b N) by rw [map_sub];ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_mul,Complex.norm_conj,Complex.norm_conj]
    exact add_le_add (mul_le_mul hx (bound x hy) (norm_nonneg _) ((norm_nonneg _).trans hx))
      (mul_le_mul (hA _) hy (norm_nonneg _) hC)
  simpa only [real_one,mul_one] using norm_integral_le_of_norm_le_const h

#print axioms real_one
#print axioms lim
end LimitPairR27
end R27
end GoldbachBelowTwo.Hydra051.Independent
