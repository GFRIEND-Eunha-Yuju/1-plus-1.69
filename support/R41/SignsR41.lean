import PublishedR41
import PublishedR40
import PublishedR39
import PublishedR38
import PublishedR37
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
namespace R41
open R40
open R39
open R38
open R37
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
namespace SignsR41
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x
variable {q : ℕ} [NeZero q] {A : Frame q true} {J : Incident q}
open R23.Columns23 R23.Parse23 R21.Cell24
open R33.FixedR33
variable {X Y : ℍ → ℂ} {F H : ℝ → ℂ}
set_option maxHeartbeats 500000

open R25.SpectrumR25 R25.BisectR25 R38.WavesR38
variable {o : Bool} {S T : Set ℝ}

open R17.Printed
/-- One pair of signed coefficient columns. The choices are local to the test. -/
structure Pair (q : ℕ) [NeZero q] (w b : Bool) (h n : ℕ) where
  C : Spatial.CuspBasis q
  J : Incident q
  I : Type
  σ : I ≃ ℕ
  u : I → ℂ
  x : I → ℂ
  y : I → ℂ
  t : I → ℂ
  coeff : ∀ i, ‖u i‖ = 1 ∧ x i = u i * Fiber.rho C 1 (σ i) h ∧
    y i = u i * Fiber.rho C (TwoCusps.chart q w) (σ i) (Kuz.signed b n)
  ev : ∀ i, 1/4 + t i ^ 2 = (C.ev (σ i) : ℂ)
  re : ∀ i, 0 ≤ (t i).re
  im : ∀ i, (t i).im ≤ 0
  L : Type
  fin : Fintype L
  τ : L ≃ J.ι
  U : ℝ → L → ℂ
  X : ℝ → L → ℂ
  Y : ℝ → L → ℂ
  line : ∀ j, ∀ᵐ t : ℝ, ‖U t j‖ = 1 ∧ X t j = U t j * J.X t (τ j) h ∧
    Y t j = U t j * (if w then J.Y else J.X) t (τ j) (Kuz.signed b n)

/-- Used only in the positive-sign formula. -/
structure Blocks (q : ℕ) [NeZero q] (w : Bool) (h n : ℕ) where
  H : HolData
  hol : B2.AreaHol q H
  B : ℕ → Type
  fb : ∀ k, Fintype (B k)
  ρ : ∀ k, B k ≃ Fin (H.dim k)
  a : ∀ k, B k → ℂ
  b : ∀ k, B k → ℂ
  v : ∀ k, B k → ℂ
  weight : ∀ k i, ‖v k i‖ = 1 ∧
    a k i = v k i * psiQ k (H.form k (ρ k i)) 1 h ∧
    b k i = v k i * psiQ k (H.form k (ρ k i)) (TwoCusps.chart q w) n

attribute [local instance] Pair.fin Blocks.fb
variable {w b : Bool} {h n : ℕ}

def discrete (P : Pair q w b h n) (f : ℝ → ℂ) : ℂ :=
  ∑' i, conj (P.x i) * P.y i * (((Real.sqrt ((h:ℝ)*n):ℂ) /
    Complex.cosh (Real.pi * P.t i)) * Kuz.transform b f (P.t i))
def waves (P : Pair q w b h n) (f : ℝ → ℂ) : ℂ :=
  ∑ j, (1/(4*Real.pi):ℂ) * ∫ t : ℝ, conj (P.X t j) * P.Y t j *
    (((Real.sqrt ((h:ℝ)*n):ℂ) / (Real.cosh (Real.pi*t):ℂ)) * Kuz.transform b f t)
def block (B : Blocks q w h n) (f : ℝ → ℂ) (k : ℕ) : ℂ :=
  ∑ j, B7.term151 k h n f (B.a k j) (B.b k j)

def Positive (P : Pair q w false h n) (B : Blocks q w h n) (f : ℝ → ℂ) : Prop :=
  kloostermanSide q 1 (TwoCusps.chart q w) h n f =
    discrete P f + waves P f + ∑' l : ℕ, block B f (2*l+2)
def Negative (P : Pair q w true h n) (f : ℝ → ℂ) : Prop :=
  kloostermanSide q 1 (TwoCusps.chart q w) h (-(n:ℤ)) f =
    discrete P f + waves P f

theorem disc (P : Pair q w b h n) (f : ℝ → ℂ) :
    discrete P f = Printed.row P.C w b h n f := by
  simpa only [discrete,Printed.row,mul_assoc] using
    R37.Lemma14.discrete_spec P.σ P.u P.x P.y
      (fun i => Fiber.rho P.C 1 i h)
      (fun i => Fiber.rho P.C (TwoCusps.chart q w) i (Kuz.signed b n)) P.t P.C.ev
      (fun t => ((Real.sqrt ((h:ℝ)*n):ℂ) / Complex.cosh (Real.pi*t)) * Kuz.transform b f t)
      P.coeff P.ev P.re P.im

theorem holomorphic (B : Blocks q w h n) (f : ℝ → ℂ) (k : ℕ) :
    block B f k = N20.weightTerm q B.H w false h n f k :=
  R37.Lemma15.block k h n f (B.ρ k) (B.v k) (B.a k) (B.b k)
    (fun j => psiQ k (B.H.form k j) 1 h)
    (fun j => psiQ k (B.H.form k j) (TwoCusps.chart q w) n) (B.weight k)

theorem cont (P : Pair q w b h n) (f : ℝ → ℂ) :
    waves P f = ∑ j, (1/(4*Real.pi):ℂ) * ∫ t : ℝ, conj (P.J.X t j h) *
      (if w then P.J.Y else P.J.X) t j (Kuz.signed b n) *
      (((Real.sqrt ((h:ℝ)*n):ℂ) / (Real.cosh (Real.pi*t):ℂ)) * Kuz.transform b f t) :=
  R37.Lemma13.continuous P.τ P.U P.X P.Y (fun t j => P.J.X t j h)
    (fun t j => (if w then P.J.Y else P.J.X) t j (Kuz.signed b n))
    (fun t => ((Real.sqrt ((h:ℝ)*n):ℂ) / (Real.cosh (Real.pi*t):ℂ)) * Kuz.transform b f t) P.line

theorem plus (P : Pair q w false h n) (B : Blocks q w h n) (f : ℝ → ℂ) :
    Positive P B f ↔ Printed.Equation P.C B.H P.J w false h n f := by
  simp only [Positive,disc,cont,holomorphic,Printed.Equation,Kuz.signed,
    Bool.false_eq_true,ite_false,mul_assoc]

theorem minus (P : Pair q w true h n) (H' : HolData) (f : ℝ → ℂ) :
    Negative P f ↔ Printed.Equation P.C H' P.J w true h n f := by
  simp only [Negative,disc,cont,Printed.Equation,Kuz.signed,ite_true,mul_assoc,
    N20.weightTerm,tsum_zero,add_zero]

#print axioms disc
#print axioms holomorphic
#print axioms cont
#print axioms plus
#print axioms minus

end SignsR41
end R41
end GoldbachBelowTwo.Hydra051.Independent
