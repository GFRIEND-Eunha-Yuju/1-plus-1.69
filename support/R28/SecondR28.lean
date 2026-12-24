import PlaneR28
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
namespace SecondR28
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x
variable {q : ℕ} [NeZero q] {A : Frame q true} {ι : Type} [Fintype ι] {S T : Set ℝ}
open FieldR28
open PlaneR28
variable {G : ℂ → ℂ}
theorem ht_der (u : ℝ) : HasDerivAt PlaneR28.ht (PlaneR28.ht u) u :=
  (Real.hasDerivAt_exp u).ofReal_comp
theorem st_der (u : ℝ) : HasDerivAt PlaneR28.st (-(1/2:ℂ) * PlaneR28.st u) u := by
  have hu := (((hasDerivAt_id' u).neg.div_const 2).exp.ofReal_comp)
  change HasDerivAt PlaneR28.st ((Real.exp (-u/2) * (-1/2) : ℝ) : ℂ) u at hu
  rw [Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_neg,Complex.ofReal_one,Complex.ofReal_ofNat] at hu
  exact (show -(1/2:ℂ) * PlaneR28.st u = (Real.exp (-u/2) : ℂ) * (-1/2) from by
    unfold PlaneR28.st;ring).symm ▸ hu

theorem once (h : ContDiffOn ℝ ∞ G D18.U) (u x : ℝ) :
    FieldR28.U (pull G) u x = -(1/2:ℂ) * pull G u x + PlaneR28.ht u * pull (dir Complex.I G) u x := by
  have hd := (st_der u).mul (PlaneR28.vertical h u x)
  refine ((PartialR28.du (PlaneR28.smooth h) u x).unique hd).trans ?_
  unfold pull
  ring
theorem twice (h : ContDiffOn ℝ ∞ G D18.U) (u x : ℝ) :
    FieldR28.U (FieldR28.U (pull G)) u x = (1/4:ℂ) * pull G u x + PlaneR28.ht u ^ 2 *
      pull (dir Complex.I (dir Complex.I G)) u x := by
  have hh := sd h Complex.I
  have h1 := PartialR28.du (PlaneR28.smooth h) u x
  have h2 := PartialR28.du (PlaneR28.smooth hh) u x
  have hd := (h1.const_mul (-(1/2:ℂ))).add ((ht_der u).mul h2)
  have e : (fun y => FieldR28.U (pull G) y x) = (fun y => -(1/2:ℂ)*pull G y x +
      PlaneR28.ht y * pull (dir Complex.I G) y x) := funext fun y => once h y x
  have h3 := PartialR28.du (PartsR28.su (PlaneR28.smooth h)) u x
  rw [e] at h3
  refine (h3.unique hd).trans ?_
  rw [once h,once hh]
  ring

theorem ddir (h : ContDiffOn ℝ ∞ G D18.U) (v : ℂ) {z : ℂ} (hz : z ∈ D18.U) :
    dir v (dir v G) z = iteratedFDeriv ℝ 2 G z ![v,v] := by
  have hc := h.contDiffAt (D18.openU.mem_nhds hz)
  rw [C3.second_apply (hc.of_le (by simp : (2:ℕ∞ω) ≤ ∞))]
  rfl
#print axioms once
#print axioms twice
#print axioms ddir
end SecondR28
end R28
end GoldbachBelowTwo.Hydra051.Independent
