import D18
import Finish8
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
namespace R9
open R7 R7.Published
open R6 R6.Sources R6.Page Article4 Article5 FullTest

/-- A single normalized cusp, in real coordinates. -/
def atXY (F : ℂ → ℂ) (x y : ℝ) := F ((x : ℂ) + (y : ℂ) * Complex.I)
def slice (F : ℂ → ℂ) (n : ℤ) (y : ℝ) : ℂ :=
  ∫ x in (0:ℝ)..1, atXY F x y * eAdd (-(n:ℝ) * x)
def frequency (n : ℤ) : ℝ := 2*Real.pi*n.natAbs
def radial (a : ℝ) (n : ℤ) (y : ℝ) : ℂ :=
  W0 (Complex.I * spec a) (4*Real.pi*n.natAbs*y)
def pot (a : ℝ) (n : ℤ) (y : ℝ) : ℂ :=
  (frequency n : ℂ)^2 - (a : ℂ)/(y:ℂ)^2
def ODE (p v : ℝ → ℂ) : Prop := ∀ y : ℝ, 0 < y →
  HasDerivAt v (deriv v y) y ∧ HasDerivAt (deriv v) (p y * v y) y
structure SmoothEigen (a : ℝ) (F : ℂ → ℂ) : Prop where
  sm : ContDiffOn ℝ ∞ F {z : ℂ | 0 < z.im}
  eig : ∀ z : ℂ, 0 < z.im → laplacian F z = (a:ℂ) * F z
structure ModeData (a : ℝ) (F : ℂ → ℂ) : Prop extends SmoothEigen a F where
  per : ∀ x y : ℝ, 0 < y → atXY F (x+1) y = atXY F x y
  bound : ∃ B : ℝ, ∀ x y : ℝ, 0 < y → ‖atXY F x y‖ ≤ B
  mean : ∀ y : ℝ, 0 < y → (∫ x in (0:ℝ)..1, atXY F x y) = 0

#print W0
#print spec
#print besselK
#print R7.D18.xy
#print R7.D18.coord
#print R6.Invar
#check R7.D18.lap_xy
#check @R7.D18.eigen_xy
#check @R7.D18.smooth_xy

end R9
end GoldbachBelowTwo.Hydra051.Independent
