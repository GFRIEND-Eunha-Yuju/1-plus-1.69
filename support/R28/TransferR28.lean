import EdgesR28
import SecondR28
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
namespace TransferR28
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x
variable {q : ℕ} [NeZero q] {A : Frame q true} {ι : Type} [Fintype ι] {S T : Set ℝ}
open FieldR28
open PlaneR28
variable {G : ℂ → ℂ} {a : ℝ}
theorem eqn (e : R9.SmoothEigen a G) : FieldR28.PDE (pull G) (a - 1/4) := by
  intro u x
  have h : ContDiffOn ℝ ∞ G D18.U := e.sm
  have hz := PlaneR28.inside x u
  have him : (D18.xy x (Real.exp u)).im = Real.exp u := by
    simp only [D18.xy,Complex.add_im,Complex.ofReal_im,Complex.mul_I_im,Complex.ofReal_re,zero_add]
  have eq := e.eig _ hz
  unfold laplacian at eq
  rw [him,← SecondR28.ddir h 1 hz,← SecondR28.ddir h Complex.I hz] at eq
  have ha : (FieldR28.weight u:ℂ) = PlaneR28.ht u ^ 2 := by
    unfold FieldR28.weight PlaneR28.ht
    rw [two_mul,Real.exp_add,Complex.ofReal_mul,pow_two]
  rw [SecondR28.twice h,PlaneR28.horizontal h,PlaneR28.horizontal (sd h 1),ha]
  unfold pull PlaneR28.ht
  rw [Complex.ofReal_sub,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat]
  linear_combination -(PlaneR28.st u) * eq
theorem chart (J : Incident q) (F : ℍ → ℂ) (l : J.ι)
    (h : R9.SmoothEigen a (F ∘ UpperHalfPlane.ofComplex)) :
    FieldR28.Smooth (WaveR28.lift J F l) ∧ FieldR28.PDE (WaveR28.lift J F l) (a-1/4) := by
  let G := fun z : ℂ => (F ∘ UpperHalfPlane.ofComplex) ↑(J.σ l • UpperHalfPlane.ofComplex z)
  have e : R9.SmoothEigen a G := R9.F09.move h (J.σ l)
  have g : WaveR28.lift J F l = pull G := by
    funext u x
    let z := hpt x (Real.exp u) (Real.exp_pos u)
    change (Real.exp (-u/2) : ℂ) * F (J.σ l • z) =
      (Real.exp (-u/2) : ℂ) * F (UpperHalfPlane.ofComplex ↑(J.σ l • UpperHalfPlane.ofComplex (z:ℂ)))
    simp only [UpperHalfPlane.ofComplex_apply]
  rw [g]
  exact ⟨PlaneR28.smooth e.sm,eqn e⟩

theorem cusp (A : Frame q true) (i : ℕ) :
    JetsR28.Trace A.J (A.C.form i) (fun _ _ => 0) (fun _ _ => 0) :=
  EdgesR28.cusp A i (fun l => chart A.J _ l (A.C.eig i).eig)
#print axioms eqn
#print axioms chart
#print axioms cusp
end TransferR28
end R28
end GoldbachBelowTwo.Hydra051.Independent
