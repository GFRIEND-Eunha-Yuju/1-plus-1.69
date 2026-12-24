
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
namespace R28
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
namespace SeriesR28
open EKLimit
abbrev Coef := ℤ → ℂ
def Rapid (c : Coef) : Prop := c 0 = 0 ∧ ∀ b : ℝ, 0 < b →
  Summable (fun m : ℤ => ‖c m‖ * Real.exp (-(b*m.natAbs)))
def freq (m : ℤ) := 2 * Real.pi * (m.natAbs:ℝ)
def freqX (m : ℤ) : ℂ := ((2 * Real.pi * (m:ℝ) : ℝ) : ℂ) * Complex.I
def cx (c : Coef) : Coef := fun m => c m * freqX m
def cy (c : Coef) : Coef := fun m => c m * (freq m:ℂ)
def atom (c : Coef) (t : ℝ) (j : ℕ) (m : ℤ) (z : ℂ) : ℂ :=
  c m * (kMoment t j (freq m * z.im) * Spatial70.phase m z)
def total (c : Coef) (t : ℝ) (j : ℕ) (z : ℂ) := ∑' m : ℤ, atom c t j m z
def form (a b : ℂ) : ℂ →L[ℝ] ℂ :=
  Complex.reCLM.smulRight a + Complex.imCLM.smulRight b
def profile (c : Coef) (t : ℝ) (z : ℂ) := (Real.sqrt z.im : ℂ) * total c t 0 z
def mode (c : Coef) (t : ℝ) (m : ℤ) (z : ℂ) := (Real.sqrt z.im : ℂ) * atom c t 0 m z
def good (F : ℂ → ℂ) := ContDiffOn ℝ ∞ F D18.U
theorem form_apply (a b v : ℂ) : form a b v = (v.re:ℂ)*a + (v.im:ℂ)*b := by
  simp [form,Complex.real_smul]
#print axioms form_apply
end SeriesR28
end R28
end GoldbachBelowTwo.Hydra051.Independent
