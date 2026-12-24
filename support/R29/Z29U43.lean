import FloorR29
import Z29U23
import SeparationR29
import Z29U24
import Z29U22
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
namespace R29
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
namespace Lemma43
theorem row_cont {H : ℍ → ℂ} (h : Continuous H) (g : SL(2, ℤ)) (d : ℕ) (hd : 0 < d) :
    Continuous (fun u : ℝ => ∫ x in GeoR29.left..GeoR29.right,
      H (g • FanR29.high d hd x (2 * Real.pi * u)) / (d : ℂ)) := by
  have hz : Continuous (fun p : ℝ × ℝ => FanR29.high d hd p.2 (2 * Real.pi * p.1)) := by
    apply UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr
    change Continuous (fun p : ℝ × ℝ => D18.xy p.2 (d * Real.exp (2 * Real.pi * p.1)))
    unfold D18.xy
    fun_prop
  have hg : Continuous (fun z : ℍ => g • z) := by
    change Continuous (fun z : ℍ => (g : GL (Fin 2) ℝ) • z)
    exact continuous_const_smul _
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) (f := fun (u x : ℝ) =>
      H (g • FanR29.high d hd x (2 * Real.pi * u)) / (d : ℂ))
    ((h.comp (hg.comp hz)).div_const (d : ℂ)) GeoR29.left GeoR29.right

theorem row_cont_xy {H : ℍ → ℂ} (h : Continuous H) (g : SL(2, ℤ)) (d : ℕ) (hd : 0 < d) :
    Continuous (fun u : ℝ => ∫ x in GeoR29.left..GeoR29.right,
      Lemma14.row g H (D18.xy x (d * Real.exp (2 * Real.pi * u))) / (d : ℂ)) := by
  have he (x t : ℝ) : Lemma14.row g H (D18.xy x (d * Real.exp t)) =
      H (g • FanR29.high d hd x t) := by
    change H (g • UpperHalfPlane.ofComplex (FanR29.high d hd x t : ℂ)) = _
    rw [UpperHalfPlane.ofComplex_apply]
  simp_rw [he]
  exact row_cont h g d hd

#print axioms row_cont
#print axioms row_cont_xy

end Lemma43
end R29
end GoldbachBelowTwo.Hydra051.Independent
