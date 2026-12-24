import PairedR41
import PublishedR40
import PublishedR39
import PublishedR38
import PublishedR37
import PublishedR36
import LimitR36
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
namespace R42
open R41
open R40
open R39
open R38
open R37
open R36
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
namespace Lemma20
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x

/-- Each Fourier integrand on the strip at positive height is integrable. -/
theorem fourier_term_integrable (q : ℕ) [NeZero q] (w : Bool) (i : ℕ) (D : Original.Bases)
    (n : ℕ) (y : ℝ) (hy : 0 < y) :
    IntegrableOn (fun x : ℝ ↦
      (D q).form i (TwoCusps.chart q w • Strip22.point x y) * eAdd (-(n : ℝ) * x))
      (Ico (0 : ℝ) 1) := by
  have hf : Continuous ((D q).form i) := C14.continuous_of_smooth ((D q).eig i).eig.sm
  have hp : Continuous (fun x : ℝ ↦ Strip22.point x y) := by
    apply UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr
    change Continuous (fun x : ℝ ↦ (Strip22.point x y : ℂ))
    have hcoe (x : ℝ) : (Strip22.point x y : ℂ) = (x : ℂ) + y * Complex.I := by
      simpa only [(Atom22.coords hy x).1, (Atom22.coords hy x).2] using
        (UpperHalfPlane.re_add_im (Strip22.point x y)).symm
    simp_rw [hcoe]
    fun_prop
  have he : Continuous (fun x : ℝ ↦ eAdd (-(n : ℝ) * x)) := by
    unfold eAdd
    fun_prop
  exact ((hf.comp (hp.const_smul (TwoCusps.chart q w))).mul he).integrableOn_Icc.mono_set
    Ico_subset_Icc_self

/-- Integrating against a finite Fourier sum gives the weighted sum of the coefficients. -/
theorem fourier_sum (q : ℕ) [NeZero q] (w : Bool) (i : ℕ) (D : Original.Bases)
    (N : Finset ℕ) (a : ℕ → ℂ) (y : ℝ) (hy : 0 < y) :
    (∫ x in Ico (0 : ℝ) 1, (D q).form i (TwoCusps.chart q w • Strip22.point x y) *
      ∑ n ∈ N, a n * eAdd (-(n : ℝ) * x)) =
    ∑ n ∈ N, a n * (∫ x in Ico (0 : ℝ) 1,
      (D q).form i (TwoCusps.chart q w • Strip22.point x y) * eAdd (-(n : ℝ) * x)) := by
  have hi (n : ℕ) (_ : n ∈ N) := Integrable.const_mul
    (fourier_term_integrable q w i D n y hy) (a n)
  refine Eq.trans ?_ ((integral_finsetSum N hi).trans ?_)
  · apply integral_congr_ae
    filter_upwards with x
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun n _ ↦ mul_left_comm _ _ _
  · exact Finset.sum_congr rfl fun n _ ↦ integral_const_mul _ _

#print axioms fourier_term_integrable
#print axioms fourier_sum

end Lemma20
end R42
end GoldbachBelowTwo.Hydra051.Independent
