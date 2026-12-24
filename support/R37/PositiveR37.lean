import Z37U13
import Z37U14
import Z37U15
import Z37U18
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
namespace R37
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
namespace PositiveR37
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x
variable {q : ℕ} [NeZero q] {A : Frame q true} {J : Incident q}
open R23.Columns23 R23.Parse23 R21.Cell24
open R33.FixedR33
variable {X Y : ℍ → ℂ} {F H : ℝ → ℂ}
set_option maxHeartbeats 500000

open R17.Printed
/-- A countable Maass list, a finite Eisenstein list and the finite blocks by weight.
    Each pair of coefficients can be given in a common phase for its row. -/
structure Lists (q n : ℕ) [NeZero q] where
  C : Spatial.CuspBasis q
  H : HolData
  hol : B2.AreaHol q H
  J : Incident q
  I : Type
  σ : I ≃ ℕ
  u : I → ℂ
  x : I → ℂ
  y : I → ℂ
  t : I → ℂ
  coeff : ∀ i, ‖u i‖ = 1 ∧ x i = u i * Fiber.rho C 1 (σ i) 1 ∧
    y i = u i * Fiber.rho C (TwoCusps.chart q true) (σ i) n
  ev : ∀ i, 1/4 + t i ^ 2 = (C.ev (σ i) : ℂ)
  re : ∀ i, 0 ≤ (t i).re
  im : ∀ i, (t i).im ≤ 0
  L : Type
  fin : Fintype L
  τ : L ≃ J.ι
  U : ℝ → L → ℂ
  X : ℝ → L → ℂ
  Y : ℝ → L → ℂ
  line : ∀ j, ∀ᵐ t : ℝ, ‖U t j‖ = 1 ∧ X t j = U t j * J.X t (τ j) 1 ∧
      Y t j = U t j * J.Y t (τ j) n
  B : ℕ → Type
  fb : ∀ k, Fintype (B k)
  ρ : ∀ k, B k ≃ Fin (H.dim k)
  a : ∀ k, B k → ℂ
  b : ∀ k, B k → ℂ
  v : ∀ k, B k → ℂ
  weight : ∀ k i, ‖v k i‖ = 1 ∧
    a k i = v k i * psiQ k (H.form k (ρ k i)) 1 1 ∧
    b k i = v k i * psiQ k (H.form k (ρ k i)) (TwoCusps.chart q true) n

attribute [local instance] Lists.fin Lists.fb
variable {n : ℕ}
def discrete (P : Lists q n) (f : ℝ → ℂ) : ℂ :=
  ∑' i, conj (P.x i) * P.y i * ((Real.sqrt n : ℂ) / Complex.cosh (Real.pi * P.t i)) *
    Kuz.transform false f (P.t i)
def waves (P : Lists q n) (f : ℝ → ℂ) : ℂ :=
  ∑ j, (1/(4*Real.pi):ℂ) * ∫ t : ℝ, conj (P.X t j) * P.Y t j *
    (((Real.sqrt n:ℂ) / (Real.cosh (Real.pi*t):ℂ)) * Kuz.transform false f t)
def block (P : Lists q n) (f : ℝ → ℂ) (k : ℕ) : ℂ :=
  ∑ j, B7.term151 k 1 n f (P.a k j) (P.b k j)

def Formula (P : Lists q n) (f : ℝ → ℂ) : Prop :=
  kloostermanSide q 1 (TwoCusps.chart q true) 1 n f =
    discrete P f + waves P f + ∑' l : ℕ, block P f (2*l+2)

theorem match_row (P : Lists q n) (f : ℝ → ℂ) :
    discrete P f = Printed.row P.C true false 1 n f :=
  (Lemma14.positive_trace P.C n f P.σ P.u P.x P.y P.t P.coeff P.ev P.re P.im).trans
    (Printed.row_eq _ _ _ _ _ _).symm

theorem match_block (P : Lists q n) (f : ℝ → ℂ) (k : ℕ) :
    block P f k = N20.weightTerm q P.H true false 1 n f k :=
  Lemma15.block k 1 n f (P.ρ k) (P.v k) (P.a k) (P.b k)
    (fun j => psiQ k (P.H.form k j) 1 1)
    (fun j => psiQ k (P.H.form k j) (TwoCusps.chart q true) n) (P.weight k)

theorem match_wave (P : Lists q n) (f : ℝ → ℂ) :
    waves P f = ∑ j, (1/(4*Real.pi):ℂ) * ∫ t : ℝ, conj (P.J.X t j 1) * P.J.Y t j n *
      (((Real.sqrt n:ℂ) / (Real.cosh (Real.pi*t):ℂ)) * Kuz.transform false f t) :=
  Lemma13.continuous P.τ P.U P.X P.Y (fun t j => P.J.X t j 1) (fun t j => P.J.Y t j n)
    (fun t => ((Real.sqrt n:ℂ) / (Real.cosh (Real.pi*t):ℂ)) * Kuz.transform false f t) P.line

theorem aligned (P : Lists q n) (f : ℝ → ℂ) :
    Formula P f ↔ Printed.Equation P.C P.H P.J true false 1 n f := by
  simp only [Formula,match_row,match_wave,match_block,Printed.Equation,Kuz.signed,
    Bool.false_eq_true,ite_false,ite_true,Nat.cast_one,one_mul,mul_assoc]

def Law : Prop :=
  ∀ (q : ℕ) [NeZero q] (n : ℕ), 0 < n → ∀ f, FoldPairs.test f →
    ∃ P : Lists q n, Formula P f

theorem printed (p : Law) : Lemma18.Available := by
  intro q _ n hn f hf
  obtain ⟨P,he⟩ := p q n hn f hf
  exact ⟨P.C,P.H,P.J,P.hol,(aligned P f).mp he⟩
#print axioms match_row
#print axioms match_block
#print axioms match_wave
#print axioms aligned
#print axioms printed
end PositiveR37
end R37
end GoldbachBelowTwo.Hydra051.Independent
