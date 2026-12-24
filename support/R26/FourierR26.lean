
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
namespace R26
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
namespace FourierR26
def osc (x t : ℝ) := Complex.exp (((2 * Real.pi * x * t : ℝ) : ℂ) * Complex.I)
theorem osc_norm (x t : ℝ) : ‖osc x t‖ = 1 := Complex.norm_exp_ofReal_mul_I _
theorem osc_sub (x t s : ℝ) : osc x (t-s) = osc x t * conj (osc x s) := by
  unfold osc
  rw [← Complex.exp_conj, ← Complex.exp_add]
  simp only [map_mul,Complex.conj_ofReal,Complex.conj_I,Complex.ofReal_mul,Complex.ofReal_sub]
  ring_nf

theorem osc_add (x t s : ℝ) : osc x (t+s) = osc x t * osc x s := by
  unfold osc
  rw [← Complex.exp_add]
  simp only [Complex.ofReal_mul,Complex.ofReal_add]
  ring_nf
theorem osc_neg (x t : ℝ) : osc (-x) t = conj (osc x t) := by
  unfold osc
  rw [← Complex.exp_conj,map_mul,Complex.conj_ofReal,Complex.conj_I]
  simp only [Complex.ofReal_mul,Complex.ofReal_neg]
  ring_nf

theorem continuous_osc : Continuous (fun p : ℝ × ℝ => osc p.1 p.2) := by unfold osc;fun_prop

def theta (N : ℕ) (a c : ℝ) (p : ℝ × ℝ) :=
  osc ((N:ℝ)*a) p.1 * osc ((N:ℝ)*c) p.2

theorem unit (N : ℕ) (a c : ℝ) (p : ℝ × ℝ) : ‖theta N a c p‖ = 1 := by
  rw [theta,norm_mul,osc_norm,osc_norm,one_mul]
theorem theta_cont (N : ℕ) (a c : ℝ) : Continuous (theta N a c) := by
  unfold theta osc;fun_prop

def dirichletK (N : ℕ) (p : ℝ × ℝ) : ℂ :=
  (2 * (Real.pi:ℂ)) * ∫ x in Icc (-(N:ℝ)) N, osc x (p.1 - p.2)

def spectrum (μ : Measure ℝ) (f : ℝ → ℂ) (x : ℝ) :=
  ∫ t, osc x t * f t ∂μ

theorem cross (μ : Measure ℝ) [SFinite μ] (f g : ℝ → ℂ) (x : ℝ) :
    (∫ p, (f p.1 * conj (g p.2)) * osc x (p.1-p.2) ∂μ.prod μ) =
      spectrum μ f x * conj (spectrum μ g x) := by
  unfold spectrum
  rw [← integral_conj,← integral_prod_mul]
  apply integral_congr_ae
  filter_upwards with p
  rw [osc_sub,map_mul]
  ring

#print axioms osc_norm
#print axioms osc_sub
#print axioms osc_add
#print axioms osc_neg
#print axioms continuous_osc
#print axioms unit
#print axioms theta_cont
#print axioms cross
end FourierR26
end R26
end GoldbachBelowTwo.Hydra051.Independent
