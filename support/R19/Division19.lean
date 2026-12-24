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
namespace R19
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
namespace Division19

variable {u f : ℝ → ℂ}

/-- Division at a simple zero is determined by the two first derivatives. -/
def extension (u f : ℝ → ℂ) (x : ℝ) : ℂ :=
  if u x = 0 then deriv f x / deriv u x else f x / u x

theorem outside {x : ℝ} (h : x ∉ tsupport f) :
    extension u f =ᶠ[𝓝 x] 0 := by
  have e : f =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp h
  filter_upwards [e,e.deriv] with y hy dy
  simp [extension,hy,dy]

theorem smooth {x : ℝ} (hu : ContDiffAt ℝ (⊤ : ℕ∞) u x)
    (hf : ContDiffAt ℝ (⊤ : ℕ∞) f x)
    (localDiv : u x = 0 → deriv u x ≠ 0 ∧ ∃ g : ℝ → ℂ,
      ContDiffAt ℝ (⊤ : ℕ∞) g x ∧ ∀ᶠ y in 𝓝 x, f y = u y * g y) :
    ContDiffAt ℝ (⊤ : ℕ∞) (extension u f) x := by
  by_cases h : u x = 0
  · obtain ⟨d,g,hg,he⟩ := localDiv h
    have du := (hu.differentiableAt (by simp)).hasDerivAt
    have dg := (hg.differentiableAt (by simp)).hasDerivAt
    have ee : f =ᶠ[𝓝 x] (fun y => u y * g y) := he
    have dx := (du.mul dg).congr_of_eventuallyEq ee
    have ne : ∀ᶠ y in 𝓝[≠] x, u y ≠ 0 := du.eventually_ne d
    refine hg.congr_of_eventuallyEq ?_
    filter_upwards [he, eventually_nhdsWithin_iff.mp ne] with y hy yn
    by_cases e : y = x
    · subst y
      simp only [extension, h, ite_true, dx.deriv,zero_mul,add_zero]
      exact mul_div_cancel_left₀ _ d
    · have hn := yn e
      simp only [extension, ite_eq_right hn, hy]
      exact mul_div_cancel_left₀ _ hn
  · have hi : ContDiffAt ℝ (⊤ : ℕ∞) u⁻¹ x := hu.inv h
    refine (hf.mul hi).congr_of_eventuallyEq ?_
    filter_upwards [hu.continuousAt.eventually_ne h] with y hy
    simp only [extension,ite_eq_right hy,div_eq_mul_inv,Pi.inv_apply]

theorem divide (hf : FoldPairs.test f)
    (hu : ∀ x : ℝ, 0 < x → ContDiffAt ℝ (⊤ : ℕ∞) u x)
    (H : ∀ x : ℝ, 0 < x → u x = 0 → deriv u x ≠ 0 ∧ ∃ g : ℝ → ℂ,
      ContDiffAt ℝ (⊤ : ℕ∞) g x ∧ ∀ᶠ y in 𝓝 x, f y = u y * g y) :
    ∃ g : ℝ → ℂ, FoldPairs.test g ∧ tsupport g ⊆ tsupport f ∧ f = u * g := by
  have sub : tsupport (extension u f) ⊆ tsupport f := by
    intro x hx
    exact by_contra fun h => (notMem_tsupport_iff_eventuallyEq.mpr (outside h)) hx
  refine ⟨extension u f,⟨contDiff_iff_contDiffAt.mpr ?_,
    hf.2.1.of_isClosed_subset (isClosed_tsupport _) sub,sub.trans hf.2.2⟩,sub,?_⟩
  · intro x
    by_cases e : x ∈ tsupport f
    · exact smooth (hu x (hf.2.2 e)) hf.1.contDiffAt (H x (hf.2.2 e))
    · exact (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq (outside e)
  · funext x
    rw [Pi.mul_apply]
    by_cases e : x ∈ tsupport f
    · by_cases h : u x = 0
      · obtain ⟨_,g,_,hg⟩ := H x (hf.2.2 e) h
        rw [hg.self_of_nhds,h,zero_mul,zero_mul]
      · simp only [extension,ite_eq_right h]
        exact (mul_div_cancel₀ _ h).symm
    · rw [image_eq_zero_of_notMem_tsupport e,(outside (u := u) e).eq_of_nhds]
      simp

#print axioms divide

end Division19
end R19
end GoldbachBelowTwo.Hydra051.Independent
