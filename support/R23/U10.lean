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
namespace R23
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
namespace Part10

theorem continuous_part {ι : Type} [Fintype ι] (x y : ℝ → ι → ℂ)
    (hx : ∀ j, MemLp (fun t => x t j) 2 volume)
    (hy : ∀ j, MemLp (fun t => y t j) 2 volume) (c : ℂ) (hc : ‖c‖ = 1) :
    (∫ t : ℝ, ∑ j, ‖x t j + c * y t j‖ ^ 2) =
      (∫ t : ℝ, ∑ j, ‖x t j‖ ^ 2) + (∫ t : ℝ, ∑ j, ‖y t j‖ ^ 2) +
        2 * (c * (∫ t : ℝ, ∑ j, conj (x t j) * y t j)).re := by
  have scalar (z w : ℂ) :
      ‖z + c * w‖ ^ 2 = ‖z‖ ^ 2 + ‖w‖ ^ 2 + 2 * (c * (conj z * w)).re := by
    rw [add_comm z (c * w), Complex.sq_norm, Complex.normSq_add,
      Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, norm_mul, hc, one_mul,
      add_comm (‖w‖ ^ 2) (‖z‖ ^ 2), mul_assoc c w (conj z), mul_comm w (conj z)]
  have fiber (t : ℝ) :
      (∑ j, ‖x t j + c * y t j‖ ^ 2) =
        (∑ j, ‖x t j‖ ^ 2) + (∑ j, ‖y t j‖ ^ 2) +
          2 * (c * ∑ j, conj (x t j) * y t j).re := by
    simp only [scalar, Finset.sum_add_distrib, Finset.mul_sum, Complex.re_sum]
  have ex := R21.Cell20.integrable_energy_of_memLp hx
  have ey := R21.Cell20.integrable_energy_of_memLp hy
  have hp := R21.Cell20.integrable_spectral_pair
    (fun j => (hx j).aemeasurable) (fun j => (hy j).aemeasurable) ex ey
  have hsum : Integrable (fun t : ℝ => (∑ j, ‖x t j‖ ^ 2) + ∑ j, ‖y t j‖ ^ 2) :=
    ex.add ey
  have hcross : Integrable (fun t : ℝ => 2 * (c * ∑ j, conj (x t j) * y t j).re) :=
    (hp.const_mul c).re.const_mul 2
  have hr := integral_re (hp.const_mul c)
  rw [RCLike.re_eq_complex_re] at hr
  simp_rw [fiber]
  rw [integral_add hsum hcross, integral_add ex ey, integral_const_mul (2 : ℝ),
    hr, integral_const_mul c]

#print axioms continuous_part

end Part10
end R23
end GoldbachBelowTwo.Hydra051.Independent
