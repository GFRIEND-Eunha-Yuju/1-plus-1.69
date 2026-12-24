import StripR39
import Z39U09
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
namespace R39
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
namespace Lemma22
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26 RepR39
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x

theorem strip_bound (f : ℍ → ℂ) (hm : Measurable f) (hi : IntegrableOn f Measure22.strip) :
    (∫ y in Ioi (0 : ℝ), ‖(∫ x in Ico (0 : ℝ) 1, f (Strip22.point x y)) / (y : ℂ) ^ 2‖) ≤
      ∫ z in Measure22.strip, ‖f z‖ := by
  let g : ℍ → ℂ := fun z => (‖f z‖ : ℂ)
  have hgi : IntegrableOn g Measure22.strip := hi.norm.ofReal
  have hs := Lemma09.slice_int g hgi
  have he : (∫ z in Measure22.strip, g z) =
      ∫ y in Ioi (0 : ℝ), (∫ x in Ico (0 : ℝ) 1, g (Strip22.point x y)) / (y : ℂ) ^ 2 :=
    Piece11.strip_integral g hm.norm.complex_ofReal hgi
  calc
    _ ≤ ∫ y in Ioi (0 : ℝ), RCLike.re
        ((∫ x in Ico (0 : ℝ) 1, g (Strip22.point x y)) / (y : ℂ) ^ 2) := by
      refine integral_mono_ae (Lemma09.slice_int f hi).norm hs.re ?_
      filter_upwards [Lemma09.slice_ae g hgi] with y hy
      rw [← integral_div, ← integral_div, ← integral_re (hy.div_const ((y : ℂ) ^ 2))]
      refine (norm_integral_le_integral_norm _).trans_eq ?_
      apply integral_congr_ae
      filter_upwards with x
      change ‖f (Strip22.point x y) / (y : ℂ) ^ 2‖ =
        ((‖f (Strip22.point x y)‖ : ℂ) / (y : ℂ) ^ 2).re
      rw [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
        ← Complex.ofReal_pow, ← Complex.ofReal_div, Complex.ofReal_re]
    _ = _ := (integral_re hs).trans ((congrArg RCLike.re he.symm).trans (integral_re hgi).symm)

#print axioms strip_bound

end Lemma22
end R39
end GoldbachBelowTwo.Hydra051.Independent
