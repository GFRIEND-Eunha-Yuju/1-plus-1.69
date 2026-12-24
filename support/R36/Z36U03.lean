import GroundR35
import GroundR34
import SplitR33
import SourcesR32
import Z30U24
import FinalR30
import FinalR29
import FinalR28
import UnitGateR27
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
namespace R36
open R35
open R34
open R33
open R32 R31
open R30
open R29
open R28
open R27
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
namespace Lemma03
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x

theorem continuous_part {ι : Type} [Fintype ι] (x y : ℝ → ι → ℂ)
    (hx : ∀ j, MemLp (fun t => x t j) 2 volume)
    (hy : ∀ j, MemLp (fun t => y t j) 2 volume) (c : ℂ) :
    (∫ t : ℝ, ∑ j, ‖x t j + c * y t j‖ ^ 2) =
      (∫ t : ℝ, ∑ j, ‖x t j‖ ^ 2) + ‖c‖ ^ 2 * (∫ t : ℝ, ∑ j, ‖y t j‖ ^ 2) +
        2 * (c * (∫ t : ℝ, ∑ j, conj (x t j) * y t j)).re := by
  have scalar (z w : ℂ) :
      ‖z + c * w‖ ^ 2 = ‖z‖ ^ 2 + ‖c‖ ^ 2 * ‖w‖ ^ 2 + 2 * (c * (conj z * w)).re := by
    rw [add_comm z (c * w), Complex.sq_norm, Complex.normSq_add,
      Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, norm_mul, mul_pow,
      add_comm (‖c‖ ^ 2 * ‖w‖ ^ 2) (‖z‖ ^ 2),
      mul_assoc c w (conj z), mul_comm w (conj z)]
  have fiber (t : ℝ) :
      (∑ j, ‖x t j + c * y t j‖ ^ 2) =
        (∑ j, ‖x t j‖ ^ 2) + ‖c‖ ^ 2 * (∑ j, ‖y t j‖ ^ 2) +
          2 * (c * ∑ j, conj (x t j) * y t j).re := by
    simp only [scalar, Finset.sum_add_distrib, Finset.mul_sum, Complex.re_sum]
  have ex := R21.Cell20.integrable_energy_of_memLp hx
  have ey := R21.Cell20.integrable_energy_of_memLp hy
  have hp := R21.Cell20.integrable_spectral_pair
    (fun j => (hx j).aemeasurable) (fun j => (hy j).aemeasurable) ex ey
  have ecy := ey.const_mul (‖c‖ ^ 2)
  have hsum : Integrable (fun t : ℝ =>
      (∑ j, ‖x t j‖ ^ 2) + ‖c‖ ^ 2 * (∑ j, ‖y t j‖ ^ 2)) :=
    ex.add ecy
  have hcross : Integrable (fun t : ℝ => 2 * (c * ∑ j, conj (x t j) * y t j).re) :=
    (hp.const_mul c).re.const_mul 2
  have hr := integral_re (hp.const_mul c)
  rw [RCLike.re_eq_complex_re] at hr
  simp_rw [fiber]
  rw [integral_add hsum hcross, integral_add ex ecy, integral_const_mul (‖c‖ ^ 2),
    integral_const_mul (2 : ℝ), hr, integral_const_mul c]

#print axioms continuous_part

end Lemma03
end R36
end GoldbachBelowTwo.Hydra051.Independent
