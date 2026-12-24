import CuspPatch24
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
namespace R25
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
namespace Lemma07

theorem cusp_L2 {q : ℕ} (C : Spatial.CuspBasis q) (i : ℕ) :
    MemLp (C.form i) 2 (areaAt q) := by
  have hc : Continuous (C.form i) := by
    have h := (C.eig i).eig.sm.continuousOn.comp_continuous UpperHalfPlane.continuous_coe
      (fun z ↦ z.im_pos)
    simpa only [Function.comp_def, UpperHalfPlane.ofComplex_apply] using h
  apply (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).2
  have hi : Integrable (fun z => C.form i z * conj (C.form i z)) (areaAt q) := by
    by_contra h
    have h0 := integral_undef h
    simp [C.gram] at h0
  simpa only [norm_mul, Complex.norm_conj, pow_two] using hi.norm

theorem cusp_gram {q : ℕ} (C : Spatial.CuspBasis q) (M : ℕ) (a : ℕ → ℂ) :
    MemLp (fun z => ∑ i ∈ Finset.range M, a i * C.form i z) 2 (areaAt q) ∧
      (∫ z, ‖∑ i ∈ Finset.range M, a i * C.form i z‖ ^ 2 ∂areaAt q) =
        ∑ i ∈ Finset.range M, ‖a i‖ ^ 2 := by
  let s := Finset.range M
  let f (i : ℕ) (z : ℍ) := a i * C.form i z
  have hf (i : ℕ) : MemLp (f i) 2 (areaAt q) := (cusp_L2 C i).const_mul (a i)
  refine ⟨memLp_finsetSum s (f := f) (fun i _ => hf i), ?_⟩
  let pair (i j : ℕ) (z : ℍ) := f i z * conj (f j z)
  have hp (i j : ℕ) : Integrable (pair i j) (areaAt q) :=
    (hf i).integrable_mul (hf j).star
  have gram (i j : ℕ) : (∫ z, pair i j z ∂areaAt q) =
      a i * conj (a j) * (if i = j then 1 else 0) := by
    have he (z : ℍ) : pair i j z =
        a i * conj (a j) * (C.form i z * conj (C.form j z)) := by
      simp only [pair, f, map_mul]
      ring
    simp_rw [he]
    rw [integral_const_mul, C.gram]
  have expand (z : ℍ) : (↑(‖∑ i ∈ s, f i z‖ ^ 2) : ℂ) =
      ∑ i ∈ s, ∑ j ∈ s, pair i j z := by
    rw [Complex.sq_norm, ← Complex.mul_conj, map_sum, Finset.sum_mul]
    simp only [Finset.mul_sum, pair]
  change (∫ z, ‖∑ i ∈ s, f i z‖ ^ 2 ∂areaAt q) = ∑ i ∈ s, ‖a i‖ ^ 2
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal, Complex.ofReal_sum]
  simp_rw [expand]
  rw [integral_finsetSum s (f := fun i z => ∑ j ∈ s, pair i j z)
    (fun i _ => integrable_finsetSum s (f := pair i) (fun j _ => hp i j))]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  rw [integral_finsetSum s (f := pair i) (fun j _ => hp i j)]
  simp_rw [gram]
  simp [hi, Complex.mul_conj, Complex.sq_norm]

#print axioms cusp_L2
#print axioms cusp_gram

end Lemma07
end R25
end GoldbachBelowTwo.Hydra051.Independent
