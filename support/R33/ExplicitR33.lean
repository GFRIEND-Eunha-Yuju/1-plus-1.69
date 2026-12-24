import JointR33
import Z33U08
import Z33U09
import Z33U10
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
namespace R33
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
namespace ExplicitR33
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x
variable {q : ℕ} [NeZero q] {A : Frame q true} {J : Incident q}
open Projective59
def index (J : Incident q) : J.ι ≃ IndexB q := (Lemma08.along J).choose

def curve (J : Incident q) (l : J.ι) (y : ℝ) (x : ℝ) : ℍ :=
  OrbitR27.point J ((Fintype.equivFin J.ι) l,y) x

def mean (J : Incident q) (j l : J.ι) (y t : ℝ) :=
  ∫ x, Regular60.E (index J j) (curve J l y x) (spectral t) ∂CollarR26.dx

def coeff (J : Incident q) (j l : J.ι) (t : ℝ) := mean J j l 0 t - delta j l

def axis (J : Incident q) (j l : J.ι) (t : ℝ) :=
  (∫ x, RealizationR27.E J j t (curve J l 0 x) ∂CollarR26.dx) - delta j l

theorem agree (J : Incident q) (j : J.ι) :
    ∀ᵐ t : ℝ, ∀ z, RealizationR27.E J j t z = Regular60.E (index J j) z (spectral t) :=
  (Lemma08.along J).choose_spec j

theorem agree_axis (J : Incident q) (j : J.ι) :
    ∀ᵐ t : ℝ, ∀ l, coeff J j l t = axis J j l t := by
  filter_upwards [agree J j] with t he l
  simp only [axis,coeff,mean,he]

theorem regular (J : Incident q) (j l : J.ι) (y t : ℝ) :
    AnalyticAt ℝ (mean J j l y) t :=
  Lemma09.agg _ (curve J l y) (JointR33.curve _ _ (Lemma10.lineAt J l y)) t

theorem analytic (J : Incident q) (j l : J.ι) (t : ℝ) :
    AnalyticAt ℝ (coeff J j l) t :=
  (regular J j l 0 t).sub analyticAt_const

#print axioms agree_axis
#print axioms regular
#print axioms analytic
end ExplicitR33
end R33
end GoldbachBelowTwo.Hydra051.Independent
