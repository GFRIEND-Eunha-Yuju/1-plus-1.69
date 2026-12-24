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
namespace R26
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

namespace Lemma21

theorem plus_bound {r t s B : ℝ} (hr : 0 < r) (ht : r ≤ t) (hs : r ≤ s)
    (z : ℂ) (h : ‖z‖ ≤ B) :
    ‖z / (((t + s : ℝ) : ℂ) * Complex.I)‖ ≤ B / r := by
  have hsum : r ≤ t + s := ht.trans (le_add_of_nonneg_right (hr.le.trans hs))
  rw [norm_div, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (hr.le.trans hsum)]
  exact div_le_div₀ ((norm_nonneg z).trans h) h hr hsum

theorem scattering_meas {ι : Type} [Fintype ι] [DecidableEq ι]
    (Φ : ι → ι → ℝ → ℂ) (h : ∀ j k, Measurable (Φ j k)) (j k : ι) :
    Measurable (fun p : ℝ × ℝ =>
      ((if j = k then (1 : ℂ) else 0) - (∑ l, Φ j l p.1 * conj (Φ k l p.2))) /
        (((p.1 - p.2 : ℝ) : ℂ) * Complex.I)) ∧
    Measurable (fun p : ℝ × ℝ =>
      conj (Φ k j p.2) / (((p.1 + p.2 : ℝ) : ℂ) * Complex.I)) ∧
    Measurable (fun p : ℝ × ℝ =>
      -Φ j k p.1 / (((p.1 + p.2 : ℝ) : ℂ) * Complex.I)) := by
  have hleft (l : ι) : Measurable (fun p : ℝ × ℝ => Φ j l p.1) :=
    (h j l).comp measurable_fst
  have hright (l : ι) : Measurable (fun p : ℝ × ℝ => conj (Φ k l p.2)) :=
    Complex.continuous_conj.measurable.comp ((h k l).comp measurable_snd)
  have hsum : Measurable (fun p : ℝ × ℝ => ∑ l, Φ j l p.1 * conj (Φ k l p.2)) :=
    Finset.measurable_fun_sum Finset.univ fun l _ => (hleft l).mul (hright l)
  have hminus : Measurable (fun p : ℝ × ℝ => ((p.1 - p.2 : ℝ) : ℂ) * Complex.I) :=
    (Complex.continuous_ofReal.measurable.comp (measurable_fst.sub measurable_snd)).mul_const _
  have hplus : Measurable (fun p : ℝ × ℝ => ((p.1 + p.2 : ℝ) : ℂ) * Complex.I) :=
    (Complex.continuous_ofReal.measurable.comp (measurable_fst.add measurable_snd)).mul_const _
  exact ⟨(measurable_const.sub hsum).div hminus, (hright j).div hplus,
    (hleft k).neg.div hplus⟩

#print axioms plus_bound
#print axioms scattering_meas

end Lemma21
end R26
end GoldbachBelowTwo.Hydra051.Independent
