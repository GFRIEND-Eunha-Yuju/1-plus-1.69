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

namespace Q01

/-- The extended slope at a real node is smooth there. Each finite order
may use a different interval on which the next derivative exists. -/
theorem contDiffAt_dslope {f : ℝ → ℂ} {a : ℝ}
    (hf : ContDiffAt ℝ (⊤ : ℕ∞) f a) :
    ContDiffAt ℝ (⊤ : ℕ∞) (dslope f a) a := by
  apply contDiffAt_infty.mpr
  intro n
  obtain ⟨s, hs, hfs⟩ := (contDiffAt_infty.mp hf (n + 1)).contDiffOn le_rfl (by simp)
  obtain ⟨l, r, ha, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hs
  have hI : ContDiffOn ℝ ((n : ℕ∞ω) + 1) f (Ioo l r) := by
    simpa only [Nat.cast_add, Nat.cast_one] using hfs.mono hsub
  have hd : ContDiffOn ℝ (n : ℕ∞) (deriv f) (Ioo l r) :=
    hI.deriv_of_isOpen isOpen_Ioo (by simp)
  let F : ℝ → ℝ → ℂ := fun x t => deriv f (a + (x - a) * t)
  have hF : ContDiffOn ℝ (n : ℕ∞) (Function.uncurry F)
      (Ioo l r ×ˢ uIcc (0 : ℝ) 1) := by
    have hp : ContDiff ℝ (n : ℕ∞) (fun p : ℝ × ℝ => a + (p.1 - a) * p.2) :=
      contDiff_const.add ((contDiff_fst.sub contDiff_const).mul contDiff_snd)
    refine hd.comp hp.contDiffOn ?_
    rintro ⟨x, t⟩ ⟨hx, ht⟩
    change a + (x - a) * t ∈ Ioo l r
    have ht' : t ∈ Icc (0 : ℝ) 1 := by simpa [uIcc_of_le zero_le_one] using ht
    rw [mul_comm]
    exact (convex_Ioo l r).add_smul_sub_mem ha hx ht'
  have hInt : ContDiffOn ℝ (n : ℕ∞) (fun x => ∫ t in (0 : ℝ)..1, F x t) (Ioo l r) :=
    ContDiffOn.parametric_intervalIntegral (f := F) isOpen_Ioo hF
  refine (hInt.contDiffAt (isOpen_Ioo.mem_nhds ha)).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds ha] with x hx
  change dslope f a x = ∫ t in (0 : ℝ)..1, deriv f (a + (x - a) * t)
  by_cases he : x = a
  · subst x
    simp
  have hseg : ContDiffOn ℝ 1 f (uIcc a x) :=
    (hI.of_le (le_add_self)).mono (ordConnected_Ioo.uIcc_subset ha hx)
  rw [dslope_of_ne f he, slope_def_module,
    intervalIntegral.integral_comp_add_mul (deriv f) (sub_ne_zero.mpr he) a,
    mul_zero, add_zero, mul_one, add_sub_cancel,
    intervalIntegral.integral_deriv_of_contDiffOn_uIcc hseg]

/-- Smooth division at a simple zero, using only smoothness at the node. -/
theorem smooth_division_at {u f : ℝ → ℂ} {a : ℝ}
    (hu : ContDiffAt ℝ (⊤ : ℕ∞) u a) (hf : ContDiffAt ℝ (⊤ : ℕ∞) f a)
    (hu0 : u a = 0) (hf0 : f a = 0) (hdu : deriv u a ≠ 0) :
    ∃ g : ℝ → ℂ, ContDiffAt ℝ (⊤ : ℕ∞) g a ∧
      (∀ᶠ x in 𝓝 a, f x = u x * g x) ∧ g a = deriv f a / deriv u a := by
  have hs := contDiffAt_dslope hu
  have hn : dslope u a a ≠ 0 := by rwa [dslope_same]
  refine ⟨fun x => dslope f a x / dslope u a x, ?_, ?_, by simp⟩
  · simp only [div_eq_mul_inv]
    exact (contDiffAt_dslope hf).mul (hs.inv hn)
  · filter_upwards [hs.continuousAt.eventually_ne hn] with x hx
    rw [← sub_smul_dslope_of_zero hf0 x, ← sub_smul_dslope_of_zero hu0 x,
      smul_mul_assoc, mul_comm (dslope u a x), div_mul_cancel₀ _ hx]

/-- The global smoothness specialization with the value at the node. -/
theorem smooth_division {u f : ℝ → ℂ} {a : ℝ}
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hu0 : u a = 0) (hf0 : f a = 0) (hdu : deriv u a ≠ 0) :
    ∃ g : ℝ → ℂ, ContDiffAt ℝ (⊤ : ℕ∞) g a ∧
      (∀ᶠ x in 𝓝 a, f x = u x * g x) ∧ g a = deriv f a / deriv u a :=
  smooth_division_at hu.contDiffAt hf.contDiffAt hu0 hf0 hdu

/-- Factorization interface for use after applying a smooth cutoff. -/
theorem smooth_factor {u f : ℝ → ℂ} {a : ℝ}
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hu0 : u a = 0) (hf0 : f a = 0) (hdu : deriv u a ≠ 0) :
    ∃ g : ℝ → ℂ, ContDiffAt ℝ (⊤ : ℕ∞) g a ∧ (∀ᶠ x in 𝓝 a, f x = u x * g x) := by
  obtain ⟨g, hg, he, _⟩ := smooth_division hu hf hu0 hf0 hdu
  exact ⟨g, hg, he⟩

#print axioms contDiffAt_dslope
#print axioms smooth_division_at
#print axioms smooth_division
#print axioms smooth_factor

end Q01
end R19
end GoldbachBelowTwo.Hydra051.Independent
