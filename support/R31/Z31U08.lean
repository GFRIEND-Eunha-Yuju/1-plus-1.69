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
namespace R31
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
namespace Lemma08

/-- A pointwise upper bound of one bounds the weighted cost on the half-interval. -/
lemma cost (E : ℝ → ℝ) (d : ℝ) (hd : 0 < d) (h : ∀ t ∈ Set.Ioc (d / 2) d, E t ≤ 1) :
    SpectrumR25.factor * (∫ t in Set.Ioc (d / 2) d, E t) ≤ SpectrumR25.factor * d := by
  apply mul_le_mul_of_nonneg_left _ SpectrumR25.pos.le
  by_cases hi : IntegrableOn E (Set.Ioc (d / 2) d)
  · calc
      (∫ t in Set.Ioc (d / 2) d, E t) ≤ ∫ _ in Set.Ioc (d / 2) d, (1 : ℝ) :=
        setIntegral_mono_on hi (integrableOn_const measure_Ioc_lt_top.ne) measurableSet_Ioc h
      _ = d - d / 2 := by
        rw [setIntegral_one_eq_measureReal, Real.volume_real_Ioc_of_le (half_le_self hd.le)]
      _ ≤ d := sub_le_self _ (half_pos hd).le
  · exact (integral_undef hi).trans_le hd.le

#print axioms cost

/-- A nonnegative sequence bounded by the weighted widths tends to zero with them. -/
lemma tend_squeeze (x d : ℕ → ℝ) (hx : ∀ n, 0 ≤ x n ∧ x n ≤ SpectrumR25.factor * d n)
    (hd : Tendsto d atTop (𝓝 0)) : Tendsto x atTop (𝓝 0) := by
  have hu := hd.const_mul SpectrumR25.factor
  rw [mul_zero] at hu
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
    (fun n ↦ (hx n).1) (fun n ↦ (hx n).2)

#print axioms tend_squeeze

end Lemma08
end R31
end GoldbachBelowTwo.Hydra051.Independent
