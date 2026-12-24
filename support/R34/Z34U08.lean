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
namespace R34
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
namespace Lemma08
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x

theorem vanish (s : HalfPlane) (c d x : ℝ) (hc : c ≠ 0) :
    Tendsto (fun n : ℕ ↦
      ((((c * x + d) ^ 2 + (c * VolumeR27.height n) ^ 2)⁻¹ : ℝ) : ℂ) ^ s.1) atTop (𝓝 0) := by
  have hh : Tendsto (fun n : ℕ ↦ VolumeR27.height n) atTop atTop := by
    unfold VolumeR27.height
    exact Real.tendsto_exp_atTop.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity : 0 < 2 * Real.pi))
  have hsq : Tendsto (fun n : ℕ ↦ (c * VolumeR27.height n) ^ 2) atTop atTop := by
    simp only [mul_pow]
    exact (hh.atTop_pow₀ (by decide : (2 : ℕ) ≠ 0)).const_mul_atTop (sq_pos_of_ne_zero hc)
  have hden : Tendsto (fun n : ℕ ↦ (c * x + d) ^ 2 + (c * VolumeR27.height n) ^ 2)
      atTop atTop :=
    tendsto_atTop_mono (fun _ ↦ le_add_of_nonneg_left (sq_nonneg _)) hsq
  have hs : 0 < s.1.re := lt_trans zero_lt_one s.2
  have hs0 : s.1 ≠ 0 := ne_of_apply_ne Complex.re hs.ne'
  simpa only [Function.comp_def, Complex.ofReal_zero, Complex.zero_cpow hs0] using
    (Complex.continuousAt_ofReal_cpow_const 0 s.1 (Or.inl hs)).tendsto.comp
      (tendsto_inv_atTop_zero.comp hden)

#print axioms vanish

end Lemma08
end R34
end GoldbachBelowTwo.Hydra051.Independent
