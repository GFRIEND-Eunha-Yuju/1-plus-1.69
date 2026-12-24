import PartsR28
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
namespace PlaneR28
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x
variable {q : ℕ} [NeZero q] {A : Frame q true} {ι : Type} [Fintype ι] {S T : Set ℝ}
open FieldR28
def dir (v : ℂ) (G : ℂ → ℂ) (z : ℂ) := fderiv ℝ G z v
def st (u : ℝ) : ℂ := Real.exp (-u/2)
def ht (u : ℝ) : ℂ := Real.exp u
def pull (G : ℂ → ℂ) : FieldFn := fun u x => st u * G (D18.xy x (Real.exp u))
variable {G : ℂ → ℂ}
theorem sd (h : ContDiffOn ℝ ∞ G D18.U) (v : ℂ) : ContDiffOn ℝ ∞ (dir v G) D18.U :=
  (h.fderiv_of_isOpen D18.openU (m:=∞) (by simp)).clm_apply contDiffOn_const
theorem inside (x u : ℝ) : D18.xy x (Real.exp u) ∈ D18.U := by
  exact (hpt x (Real.exp u) (Real.exp_pos u)).im_pos
theorem smooth (h : ContDiffOn ℝ ∞ G D18.U) : FieldR28.Smooth (pull G) := by
  have hc : ContDiff ℝ ∞ (fun p : ℝ × ℝ => D18.xy p.2 (Real.exp p.1)) :=
    (Complex.ofRealCLM.contDiff.comp contDiff_snd).add
      ((Complex.ofRealCLM.contDiff.comp (Real.contDiff_exp.comp contDiff_fst)).mul contDiff_const)
  have hr : ContDiff ℝ ∞ (fun p : ℝ × ℝ => Real.exp (-p.1/2)) := by fun_prop
  exact (Complex.ofRealCLM.contDiff.comp hr).mul (h.comp_contDiff hc fun p => inside p.2 p.1)
theorem vertical (h : ContDiffOn ℝ ∞ G D18.U) (u x : ℝ) :
    HasDerivAt (fun r => G (D18.xy x (Real.exp r)))
      (ht u * dir Complex.I G (D18.xy x (Real.exp u))) u := by
  have hr : HasDerivAt (fun y : ℝ => (y:ℂ)) 1 (Real.exp u) := by
    simpa using (hasDerivAt_id' (Real.exp u)).ofReal_comp
  have hv : HasDerivAt (D18.xy x) Complex.I (Real.exp u) := by
    simpa only [one_mul] using! (hr.mul_const Complex.I).const_add (x:ℂ)
  have hf := ((h.contDiffAt (D18.openU.mem_nhds (inside x u))).differentiableAt
    (by simp)).hasFDerivAt.comp_hasDerivAt (Real.exp u) hv
  simpa only [Function.comp_def, Complex.real_smul] using! hf.scomp u (Real.hasDerivAt_exp u)
theorem horizontal (h : ContDiffOn ℝ ∞ G D18.U) :
    FieldR28.X (pull G) = pull (dir 1 G) := by
  funext u x
  have hr : HasDerivAt (fun y : ℝ => (y:ℂ)) 1 x := by simpa using (hasDerivAt_id' x).ofReal_comp
  have hv : HasDerivAt (fun y => D18.xy y (Real.exp u)) 1 x :=
    hr.add_const ((Real.exp u:ℂ)*Complex.I)
  have hf := ((h.contDiffAt (D18.openU.mem_nhds (inside x u))).differentiableAt
    (by simp)).hasFDerivAt.comp_hasDerivAt x hv
  exact (PartialR28.dhor (smooth h) u x).unique (hf.const_mul (st u))
#print axioms smooth
#print axioms horizontal
#print axioms vertical
end PlaneR28
end R28
end GoldbachBelowTwo.Hydra051.Independent
