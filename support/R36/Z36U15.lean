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
namespace Lemma15
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x

theorem normalize {F : ℝ → ℂ} (hf : FoldPairs.test F) (hw : White F) :
    ∃ G : ℝ → ℂ, FoldPairs.test G ∧ White G ∧ (∀ x : ℝ, ‖G x‖ ≤ 1) ∧
      ∃ c : ℂ, F = (0 : ℝ → ℂ) + c • G := by
  obtain ⟨C, hC, hbound⟩ :=
    (hf.2.1.isCompact_range hf.1.continuous).isBounded.exists_pos_norm_le
  have hi : 0 ≤ C⁻¹ := inv_nonneg.mpr hC.le
  refine ⟨(↑(C⁻¹) : ℂ) • F, R11.Sampling.const_test _ hf, ?_, ?_, (C : ℂ), ?_⟩
  · intro x
    simp only [Pi.smul_apply, smul_eq_mul, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, (hw x).2, mul_zero, zero_mul, sub_zero,
      add_zero, and_true]
    exact mul_nonneg hi (hw x).1
  · intro x
    rw [Pi.smul_apply, norm_smul, Complex.norm_of_nonneg hi]
    calc
      C⁻¹ * ‖F x‖ ≤ C⁻¹ * C := mul_le_mul_of_nonneg_left (hbound _ ⟨x, rfl⟩) hi
      _ = 1 := inv_mul_cancel₀ hC.ne'
  · rw [zero_add, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hC.ne',
      Complex.ofReal_one, one_smul]

#print axioms normalize

end Lemma15
end R36
end GoldbachBelowTwo.Hydra051.Independent
