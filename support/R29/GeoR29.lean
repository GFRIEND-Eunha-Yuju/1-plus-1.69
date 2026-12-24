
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
namespace GeoR29
open PlaneR28
def base (x : ℝ) := Real.sqrt (1-x^2)
def slope (x : ℝ) := -x / base x
def left : ℝ := -(1/2)
def right : ℝ := 1/2
def arc := Icc left right
def box : Set (ℝ × ℝ) := arc ×ˢ Icc 0 1
def y (Y x t : ℝ) := base x + (Y - base x)*t
def z (Y x t : ℝ) := D18.xy x (y Y x t)
def side (X : ℂ → ℂ) (Y x t : ℝ) := ((Y-base x:ℝ):ℂ) * X (z Y x t)
def cap (X W : ℂ → ℂ) (Y x t : ℝ) :=
  W (z Y x t) - (((1-t)*slope x:ℝ):ℂ) * X (z Y x t)
def sideX (X : ℂ → ℂ) (Y x t : ℝ) :=
  -(slope x:ℂ) * X (z Y x t) +
  ((Y-base x:ℝ):ℂ) * (dir 1 X (z Y x t) + (((1-t)*slope x:ℝ):ℂ)*dir Complex.I X (z Y x t))
def capT (X W : ℂ → ℂ) (Y x t : ℝ) :=
  ((Y-base x:ℝ):ℂ) * dir Complex.I W (z Y x t) + (slope x:ℂ) * X (z Y x t) -
   (((1-t)*slope x:ℝ):ℂ) * (((Y-base x:ℝ):ℂ)*dir Complex.I X (z Y x t))
def rad (X W : ℂ → ℂ) (x : ℝ) :=
  W (D18.xy x (base x)) - (slope x:ℂ)*X (D18.xy x (base x))
def topRow (W : ℂ → ℂ) (Y : ℝ) :=
  ∫ x in left..right, W (D18.xy x Y)
def piece (H : ℂ → ℂ) (Y : ℝ) :=
  ∫ x in left..right, ∫ u in base x..Y, H (D18.xy x u)
def volumeTile (H : ℂ → ℂ) (Y : ℝ) :=
  piece (fun w => H w / (w.im:ℂ)^2) Y
theorem add (X W : ℂ → ℂ) (Y x t : ℝ) :
    sideX X Y x t + capT X W Y x t = ((Y-base x:ℝ):ℂ) *
      (dir 1 X (z Y x t) + dir Complex.I W (z Y x t)) := by
  unfold sideX capT
  ring
#print axioms add
end GeoR29
end R29
end GoldbachBelowTwo.Hydra051.Independent
