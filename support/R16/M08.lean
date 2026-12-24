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
namespace R16
open R15
open R14
open R13
open R12
open R9 R10 R11
open R7 R7.Published
open R6 R6.Sources R6.Page Article4 Article5 FullTest

namespace M08

variable {q h n : ℕ} [NeZero q] {f g : ℝ → ℂ}

/-- Away from the origin the extension value in the transform is immaterial. -/
private theorem kernel_off_zero (b : Bool) (f : ℝ → ℂ) {t : ℂ} (ht : t ≠ 0) :
    kernel151 b f t = transform b f 0 t := by
  cases b
  · simp only [kernel151, transform, Bool.false_eq_true, ht, ↓reduceIte]
  · rfl

/-- Additivity of the continuous contribution in the first chart, for either sign. -/
theorem cont_add (J : Incident q) (b : Bool)
    (hf : FoldPairs.test f) (hg : FoldPairs.test g) :
    TwoCusps.integral J false b h n (f + g) =
      TwoCusps.integral J false b h n f + TwoCusps.integral J false b h n g := by
  obtain ⟨ifn, ef⟩ := K15.integral_eq Proven.topa J b hf h n
  obtain ⟨ign, eg⟩ := K15.integral_eq Proven.topa J b hg h n
  have efg := (K15.integral_eq Proven.topa J b (B15.test_add hf hg) h n).2
  rw [efg, ef, eg, ← mul_add, ← integral_add ifn ign]
  apply congrArg ((1 / (4 * Real.pi) : ℂ) * ·)
  apply integral_congr_ae
  filter_upwards [Measure.ae_ne (volume : Measure ℝ) 0] with t ht
  have hz : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
  have ek : kernel151 b (f + g) t = kernel151 b f t + kernel151 b g t := by
    simp only [kernel_off_zero b _ hz]
    cases b
    · exact B15.transform_add hf hg hz
    · exact B16.transform_true_add hf hg t
  unfold K15.weighted
  rw [ek, add_div, mul_add]

/-- Complex homogeneity of the continuous contribution in the first chart. -/
theorem cont_smul (J : Incident q) (b : Bool)
    (a : ℂ) (hf : FoldPairs.test f) :
    TwoCusps.integral J false b h n (a • f) = a * TwoCusps.integral J false b h n f := by
  have ef := (K15.integral_eq Proven.topa J b hf h n).2
  have eaf := (K15.integral_eq Proven.topa J b (B15.test_smul hf a) h n).2
  rw [eaf, ef, mul_left_comm a]
  apply congrArg ((1 / (4 * Real.pi) : ℂ) * ·)
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [Measure.ae_ne (volume : Measure ℝ) 0] with t ht
  have hz : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
  have ek : kernel151 b (a • f) t = a * kernel151 b f t := by
    simp only [kernel_off_zero b _ hz]
    cases b
    · exact B15.transform_smul f a hz
    · exact B16.transform_true_smul a f t
  unfold K15.weighted
  rw [ek, mul_div_assoc, mul_left_comm a]

#print axioms cont_add
#print axioms cont_smul

end M08
end R16
end GoldbachBelowTwo.Hydra051.Independent
