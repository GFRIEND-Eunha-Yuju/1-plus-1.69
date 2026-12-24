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

namespace Lemma09

variable {α : Type} [MeasurableSpace α] {μ : Measure α} {X Y : α → ℂ}

theorem mass_add (hx : MemLp X 2 μ) (hy : MemLp Y 2 μ)
    (ho : (∫ z, X z * conj (Y z) ∂μ) = 0) :
    (∫ z, ‖X z + Y z‖ ^ 2 ∂μ) =
      (∫ z, ‖X z‖ ^ 2 ∂μ) + (∫ z, ‖Y z‖ ^ 2 ∂μ) := by
  have hi : Integrable (fun z => X z * conj (Y z)) μ :=
    hx.integrable_mul hy.star
  have hs : Integrable (fun z => ‖X z‖ ^ 2 + ‖Y z‖ ^ 2) μ :=
    hx.norm.integrable_sq.add hy.norm.integrable_sq
  have expand (z : α) : ‖X z + Y z‖ ^ 2 =
      (‖X z‖ ^ 2 + ‖Y z‖ ^ 2) + 2 * RCLike.re (X z * conj (Y z)) := by
    change _ = _ + 2 * (X z * conj (Y z)).re
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  simp_rw [expand]
  rw [integral_add hs (hi.re.const_mul 2),
    integral_add hx.norm.integrable_sq hy.norm.integrable_sq,
    integral_const_mul, integral_re hi, ho, map_zero, mul_zero, add_zero]

theorem average_le (hx : MemLp X 2 μ) (hy : MemLp Y 2 μ) :
    (∫ z, ‖(X z + Y z) / 2‖ ^ 2 ∂μ) ≤
      ((∫ z, ‖X z‖ ^ 2 ∂μ) + (∫ z, ‖Y z‖ ^ 2 ∂μ)) / 2 := by
  have hs : Integrable (fun z => ‖X z‖ ^ 2 + ‖Y z‖ ^ 2) μ :=
    hx.norm.integrable_sq.add hy.norm.integrable_sq
  rw [← integral_add hx.norm.integrable_sq hy.norm.integrable_sq, ← integral_div]
  refine integral_mono_of_nonneg (Eventually.of_forall fun z => sq_nonneg _)
    (hs.div_const 2) (Eventually.of_forall fun z => ?_)
  change ‖(X z + Y z) / 2‖ ^ 2 ≤ (‖X z‖ ^ 2 + ‖Y z‖ ^ 2) / 2
  rw [norm_div, Complex.norm_two, div_pow]
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (X z) (Y z)) 2
  nlinarith only [h, sq_nonneg (‖X z‖ - ‖Y z‖)]

#print axioms mass_add
#print axioms average_le

end Lemma09
end R25
end GoldbachBelowTwo.Hydra051.Independent
