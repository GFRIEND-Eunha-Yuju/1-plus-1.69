import Review12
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
namespace R13
open R12
open R9 R10 R11
open R7 R7.Published
open R6 R6.Sources R6.Page Article4 Article5 FullTest

namespace Absolute
open Axis53 InvModel59 RawBridge59 Scalar208 Review101 Review119 BesselPort214.Ord.T17Paper
open DirichletCharacter
variable {q : ℕ} [NeZero q]

/-- Constants for an individual test only. -/
def PerTest : Prop :=
  ∀ {X D : ℝ} {f : ℝ → ℂ}, 0 < X → BesselBumpClass D X f →
    ∀ b : Bool, ∃ L H : ℝ, Review200.PrintedRaw.Axis 16 L H X f b

theorem combine {X : ℝ} {f : ℝ → ℂ} {b : Bool} (hx : 0 < X)
    (v : ∃ M : ℝ, ∀ t : ℝ, 0 < t → t ≤ 16 * max X 1 → ‖Scalar208.kernel b f t‖ ≤ M)
    (u : ∃ H : ℝ, ∀ t : ℝ, 0 < t → 16 * max X 1 < t →
      ‖Scalar208.kernel b f t‖ ≤ H * (1/t^(5/2:ℝ) + X/t^3)) :
    ∃ L H : ℝ, Review200.PrintedRaw.Axis 16 L H X f b := by
  obtain ⟨M,m⟩ := v
  obtain ⟨H,h⟩ := u
  let A := (1 + |Real.log X|)/(1+X)
  have ha : 0 < A := by unfold A; positivity
  refine ⟨max M (|H| * (1+X)) / A,H,?_,h⟩
  intro t ht
  change _ ≤ max M (|H| * (1+X)) / A * A
  rw [div_mul_cancel₀ _ ha.ne']
  rcases le_or_gt t (16 * max X 1) with r|r
  · exact (m t ht r).trans (le_max_left _ _)
  have t1 : 1 ≤ t := by linarith [le_max_right X (1:ℝ)]
  have d : 1 / t ^ (5/2:ℝ) ≤ 1 :=
    div_le_self (by norm_num) (Real.one_le_rpow t1 (by norm_num))
  have e : X / t^3 ≤ X := div_le_self hx.le (one_le_pow₀ t1)
  exact (h t ht r).trans ((mul_le_mul (le_abs_self H) (add_le_add d e)
    (by positivity) (abs_nonneg _)).trans (le_max_right _ _))

section Columns
theorem fixed_columns {z h n : ℕ} {f : ℝ → ℂ} (hp : PerTest) {C : ℝ} (hC : 0 < C)
    (hz : 0 < z) (hh : 0 < h) (hn : 0 < n)
    (hu : BMAt C (1/4) z h) (hv : BMAt C (1/4) z n)
    (b : Bool) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (hs : tsupport f ⊆ Set.Ioi 0) :
    ∀ i, Integrable (factor z b h n f i) := by
  suffices regular b f ∧ ∀ i, Integrable (factor z b h n f i) from this.2
  refine pieces (P := fun g => regular b g ∧ ∀ i, Integrable (factor z b h n g i)) ?_ ?_ hf hc hs
  · intro X hx D g hg
    obtain ⟨L,H,p⟩ := hp hx hg b
    have hm := hg.1.continuous.measurable
    have ht : 0 < 2*X := by positivity
    have hk := Review200.PrintedRaw.Axis.moment (Xf:=X) (η:=1/4) ht (Or.inr (by ring)) (by norm_num)
      (by norm_num) hm p
    exact ⟨regular_bump hx hg b,(bm_absolute hz hh hn hC.le (billK_nn _ _ _ _) ht hm hu hv hk).1⟩
  · intro g k hg hk
    obtain ⟨reg,add⟩ := hg.1.add hk.1
    refine ⟨reg,fun i => ?_⟩
    have eq : factor z b h n (g+k) i = factor z b h n g i + factor z b h n k i := by
      funext t
      simp only [Review200.PrintedRaw.factor,Pi.add_apply,add t,mul_add]
    rw [eq]
    exact (hg.2 i).add (hk.2 i)
end Columns

theorem mixed_of_local {E : ℝ} (hE : 0 < E) (inv : Review209.BM.PartialBound q E (1/4))
    (a : PerTest) (b : Bool) {h n : ℕ} (hh : 0 < h) (hn : 0 < n)
    {f : ℝ → ℂ} (hf : FoldPairs.test f) :
    ∀ i, Integrable (sourceTerm b h n f (infinityW q) (frickeRows (infinityW q)) i) := by
  obtain ⟨C,hC,u⟩ := F06.fixed_bm hE inv
  have col := fixed_columns a hC (NeZero.pos q) hh hn
    (u h hh) (u n hn) b hf.1 hf.2.1 hf.2.2
  obtain ⟨he,hs⟩ := incoming_constructed q
  intro i
  have nz : Fricke64.phase q b n ≠ 0 := Complex.exp_ne_zero _
  apply (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr nz) _).mp
  exact (col (seedEquiv q i)).congr (source_phase_ae19 he hs b hh hn f i)

theorem mixed (a : PerTest) (b : Bool) {h n : ℕ} (hh : 0 < h) (hn : 0 < n)
    {f : ℝ → ℂ} (hf : FoldPairs.test f) :
    ∀ i, Integrable (sourceTerm b h n f (infinityW q) (frickeRows (infinityW q)) i) := by
  obtain ⟨E,hE,e⟩ := F06.partial_fixed q
  exact mixed_of_local hE e a b hh hn hf

theorem waves (u : PerTest)
    (J : Incident q) (b : Bool) {h n : ℕ} (hh : 0 < h) (hn : 0 < n)
    {f : ℝ → ℂ} (hf : FoldPairs.test f) (j : J.ι) :
    Integrable (Page.wave J b h n f j) := by
  obtain ⟨e,he⟩ := J.matching
  apply (mixed u b hh hn hf (e j)).congr
  filter_upwards [he j,ae_value hf b] with t ht hw
  change kernel151 b f t = Scalar208.kernel b f t at hw
  rw [Page.wave, (ht h (Int.natCast_ne_zero.mpr hh.ne')).1,
      (ht (Review101.idx b n) (idx_ne b hn)).2, hw]
  rfl


#print axioms combine
#print axioms fixed_columns
#print axioms mixed
#print axioms waves
end Absolute
end R13
end GoldbachBelowTwo.Hydra051.Independent
