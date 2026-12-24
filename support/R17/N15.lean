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
namespace R17
open R16
open R15
open R14
open R13
open R12
open R9 R10 R11
open R7 R7.Published
open R6 R6.Sources R6.Page Article4 Article5 FullTest

namespace N15

variable {f : ℝ → ℂ} {A : ℝ}

/-- Adjoining 1 gives positive extrema even for the zero test function. -/
theorem test_bounds (hf : FoldPairs.test f) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ tsupport f ⊆ Icc a b := by
  let s := ({1} : Set ℝ) ∪ tsupport f
  have hk : IsCompact (tsupport f) := hf.2.1
  have hs : IsCompact s := isCompact_singleton.union hk
  have hn : s.Nonempty := ⟨1, Or.inl rfl⟩
  have hp : s ⊆ Ioi 0 := by
    rintro x (hx | hx)
    · rw [Set.mem_singleton_iff] at hx
      subst x
      exact Set.mem_Ioi.mpr (by norm_num : (0 : ℝ) < 1)
    · exact hf.2.2 hx
  obtain ⟨a, ha⟩ := hs.exists_isLeast hn
  obtain ⟨b, hb⟩ := hs.exists_isGreatest hn
  exact ⟨a, b, hp ha.1, hp hb.1, fun _ hx =>
    ⟨ha.2 (Or.inr hx), hb.2 (Or.inr hx)⟩⟩

theorem zero_near_zero (hf : FoldPairs.test f) :
    ∃ u : ℝ, 0 < u ∧ ∀ x : ℝ, 0 < x → x < u → f x = 0 := by
  obtain ⟨a, b, ha, _, h⟩ := test_bounds hf
  refine ⟨a, ha, ?_⟩
  intro x _ hx
  by_contra hn
  exact hx.not_ge (h (subset_tsupport f hn)).1

theorem support_control (hA : 0 < A) (hf : FoldPairs.test f) :
    ∃ u v : ℝ, 0 < u ∧ ∀ c : ℝ, 0 < c → f (A / c) ≠ 0 → u ≤ c ∧ c ≤ v := by
  obtain ⟨a, b, ha, hb, h⟩ := test_bounds hf
  refine ⟨A / b, A / a, div_pos hA hb, ?_⟩
  intro c hc hn
  obtain ⟨hl, hr⟩ := h (subset_tsupport f hn)
  exact ⟨(div_le_iff₀ hb).2 (by rw [mul_comm]; exact (div_le_iff₀ hc).1 hr),
    (le_div_iff₀ ha).2 (by rw [mul_comm]; exact (le_div_iff₀ hc).1 hl)⟩

/-- The reciprocal weight, with division on the whole real line. -/
def reciprocal (A : ℝ) (f : ℝ → ℂ) (c : ℝ) : ℂ :=
  ((1 / c : ℝ) : ℂ) * f (A / c)

/-- The transformed test still has topological support strictly inside the positive ray. -/
theorem reciprocal_test (hA : 0 < A) (hf : FoldPairs.test f) :
    FoldPairs.test (reciprocal A f) := by
  obtain ⟨u, v, hu, h⟩ := support_control hA hf
  have hs : tsupport (reciprocal A f) ⊆ Icc u v := by
    refine closure_minimal ?_ isClosed_Icc
    intro c hc
    have hn : f (A / c) ≠ 0 := by
      intro he
      exact hc (by simp [reciprocal, he])
    have hp : 0 < A / c := hf.2.2 (subset_tsupport f hn)
    have hc' : 0 < c := by
      by_contra! hle
      exact hp.not_ge (div_nonpos_of_nonneg_of_nonpos hA.le hle)
    exact h c hc' hn
  refine ⟨contDiff_iff_contDiffAt.mpr ?_,
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) hs,
    fun _ hc => hu.trans_le (hs hc).1⟩
  intro c
  by_cases hc : c < u
  · apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds hc] with x hx
    by_contra hn
    exact (show x < u from hx).not_ge (hs (subset_tsupport _ hn)).1
  · have hn := (hu.trans_le (le_of_not_gt hc)).ne'
    have hd (t : ℝ) : ContDiffAt ℝ ∞ (fun x : ℝ => t / x) c :=
      contDiffAt_const.div contDiffAt_id hn
    have he : ContDiff ℝ ∞ (Complex.ofReal : ℝ → ℂ) := Complex.ofRealCLM.contDiff
    exact (he.contDiffAt.comp c (hd 1)).mul (hf.1.contDiffAt.comp c (hd A))

theorem exists_extension (hA : 0 < A) (hf : FoldPairs.test f) :
    ∃ g : ℝ → ℂ, FoldPairs.test g ∧
      ∀ c : ℝ, 0 < c → g c = 1 / (c : ℂ) * f (A / c) := by
  refine ⟨reciprocal A f, reciprocal_test hA hf, ?_⟩
  intro c _
  simp only [reciprocal, Complex.ofReal_div, Complex.ofReal_one]

#print axioms test_bounds
#print axioms zero_near_zero
#print axioms support_control
#print axioms reciprocal_test
#print axioms exists_extension

end N15
end R17
end GoldbachBelowTwo.Hydra051.Independent
