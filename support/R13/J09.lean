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

namespace J09

/-- The dilation weight converts the complex power of the reciprocal to its conjugate. -/
theorem mul_inv_cpow_spectral {r : ℝ} (hr : 0 < r) (t : ℝ) :
    (r : ℂ) * ((r⁻¹ : ℝ) : ℂ) ^ Review208.spectral t =
      conj ((r : ℂ) ^ Review208.spectral t) := by
  have harg : Complex.arg (r : ℂ) ≠ Real.pi := by
    simpa [Complex.arg_ofReal_of_nonneg hr.le] using Real.pi_ne_zero.symm
  have hs : 1 - Review208.spectral t = conj (Review208.spectral t) := by
    simp [Review208.spectral, map_ofNat]
    ring
  calc
    _ = (r : ℂ) ^ (1 - Review208.spectral t) := by
      rw [Complex.cpow_sub _ _ (Complex.ofReal_ne_zero.mpr hr.ne'), Complex.cpow_one,
        Complex.ofReal_inv, Complex.inv_cpow_ofReal_nonneg hr.le, div_eq_mul_inv]
    _ = _ := by rw [hs, Complex.cpow_conj _ _ harg, Complex.conj_ofReal]

variable {I J : Type*} [Fintype I] [Fintype J]

/-- Transfer a sum along reciprocal dilations using their exact real multiplicities. -/
theorem sum_eq_weighted_inv_of_multiplicity (d : I → ℝ) (e : J → ℝ)
    (hd : ∀ i, 0 < d i) (he : ∀ j, 0 < e j)
    (hm : ∀ r : ℝ, 0 < r →
      (Fintype.card {j // e j = r⁻¹} : ℝ) = r * (Fintype.card {i // d i = r} : ℝ))
    (F : ℝ → ℂ) :
    ∑ j, F (e j) = ∑ i, (d i : ℂ) * F ((d i)⁻¹) := by
  let S := Finset.univ.image d ∪ Finset.univ.image (fun j ↦ (e j)⁻¹)
  have hD : ∀ i ∈ Finset.univ, d i ∈ S :=
    fun i hi ↦ Finset.mem_union_left _ (Finset.mem_image_of_mem d hi)
  have hE : ∀ j ∈ Finset.univ, (e j)⁻¹ ∈ S :=
    fun j hj ↦ Finset.mem_union_right _ (Finset.mem_image_of_mem (fun k ↦ (e k)⁻¹) hj)
  have leftSum := Finset.sum_fiberwise_of_maps_to' (g := fun j ↦ (e j)⁻¹) hE
    (fun r ↦ F (r⁻¹))
  simp only [inv_inv] at leftSum
  rw [← leftSum, ← Finset.sum_fiberwise_of_maps_to' (g := d) hD
    (fun r ↦ (r : ℂ) * F (r⁻¹))]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hpos : 0 < r := by
    rcases Finset.mem_union.mp hr with h | h
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h
      exact hd i
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp h
      exact inv_pos.mpr (he j)
  have hc := congrArg Complex.ofReal (hm r hpos)
  simp only [Fintype.card_subtype, Complex.ofReal_mul, Complex.ofReal_natCast] at hc
  have hf : Finset.univ.filter (fun j ↦ (e j)⁻¹ = r) =
      Finset.univ.filter (fun j ↦ e j = r⁻¹) := by
    ext j
    simp only [Finset.mem_filter, inv_eq_iff_eq_inv]
  rw [hf, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, hc,
    mul_comm (r : ℂ), mul_assoc]

/-- Exact reciprocal multiplicity implies conjugacy for every real spectral parameter. -/
theorem sum_cpow_spectral_eq_conj_of_multiplicity (d : I → ℝ) (e : J → ℝ)
    (hd : ∀ i, 0 < d i) (he : ∀ j, 0 < e j)
    (hm : ∀ r : ℝ, 0 < r →
      (Fintype.card {j // e j = r⁻¹} : ℝ) = r * (Fintype.card {i // d i = r} : ℝ))
    (t : ℝ) :
    (∑ j, (e j : ℂ) ^ Review208.spectral t) =
      conj (∑ i, (d i : ℂ) ^ Review208.spectral t) := by
  rw [sum_eq_weighted_inv_of_multiplicity d e hd he hm
    (fun r ↦ (r : ℂ) ^ Review208.spectral t), map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ mul_inv_cpow_spectral (hd i) t

#print axioms mul_inv_cpow_spectral
#print axioms sum_eq_weighted_inv_of_multiplicity
#print axioms sum_cpow_spectral_eq_conj_of_multiplicity

end J09
end R13
end GoldbachBelowTwo.Hydra051.Independent
