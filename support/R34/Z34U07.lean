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
namespace Lemma07
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x

theorem scale (s : HalfPlane) (u y : ℝ) (hu : 0 < u) :
    ((u : ℂ) ^ s.1) / SeedR33.powY y s.1 = (((u / VolumeR27.height y : ℝ) : ℂ) ^ s.1) := by
  have hy := VolumeR27.pos y
  rw [Complex.ofReal_div, Complex.div_cpow_ofReal_nonneg hu.le hy.le,
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hy.ne'),
    ← Complex.ofReal_log hy.le, VolumeR27.height, Real.log_exp, SeedR33.powY]

theorem size (s : HalfPlane) (z : ℝ) (hz : 0 < z) :
    ‖((z : ℂ) ^ s.1)‖ = z ^ s.1.re :=
  Complex.norm_cpow_eq_rpow_re_of_pos hz s.1

theorem size_le (s : HalfPlane) (z b : ℝ) (hz : 0 < z) (hzb : z ≤ b) :
    ‖((z : ℂ) ^ s.1)‖ ≤ b ^ s.1.re := by
  have hs : 1 < s.1.re := s.2
  rw [size s z hz]
  exact Real.rpow_le_rpow hz.le hzb (zero_le_one.trans hs.le)

#print axioms scale
#print axioms size
#print axioms size_le

end Lemma07
end R34
end GoldbachBelowTwo.Hydra051.Independent
