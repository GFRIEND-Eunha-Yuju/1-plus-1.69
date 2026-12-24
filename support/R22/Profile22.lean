import Atom22
import T13
import T14
import Unfold17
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
namespace R22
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
namespace Profile22
open Atom22 R17.Orbital
def line (n : ℕ) (c : ℝ) := 4 * Real.pi * Real.sqrt (n:ℝ) / c
def low (n : ℕ) (c s w : ℝ) :=
  Jacobian19.lower (line n c / Real.sqrt (1+s^2)) w
def kernel (n : ℕ) (F H : ℝ → ℂ) (c s w : ℝ) :=
  F (low n c s w) * H w * Heights19.phase (low n c s w) w s / (Real.sqrt (1+s^2) : ℂ)
def profile (n : ℕ) (F H : ℝ → ℂ) (y c t : ℝ) :=
  (c:ℂ)⁻¹ * kernel n F H c (t/y) (2*Real.pi*n*y)

theorem identity {n : ℕ} (hn : 0 < n) (F H : ℝ → ℂ) (M : SL2R)
    (hc : 0 < ent M 1 0) {y : ℝ} (hy : 0 < y) (x : ℝ) :
    atom n F H M (Strip22.point x y) =
      wave 1 (Kuz.signed true n) (profile n F H y) M x *
        eAdd (-(Kuz.signed true n : ℝ)*x) := by
  let z := Strip22.point x y
  let c := ent M 1 0
  let D := ent M 1 1 / c
  let A := ent M 0 0 / c
  let s := (x+D)/y
  let Y := (M • z).im
  have hx : z.re = x := (Atom22.coords hy x).1
  have hY : z.im = y := (Atom22.coords hy x).2
  obtain ⟨hh,hr⟩ := Piece13.action M z s hc.ne' (by rw [hx,hY])
  rw [hY] at hh
  have he : 2 * Real.pi * Y = low n c s (2*Real.pi*n*y) :=
    Piece14.height_lower hc hy hn hh
  have hs : Real.sqrt Y * Real.sqrt y = 1 / (c*Real.sqrt (1+s^2)) := Piece14.sqrt_weight hc hy hh
  have ph := Piece14.phase_split (s := s) (X := x) hy n A D Y rfl
  have hph : eAdd A * eAdd ((-(n:ℝ)) * (x+D)) * eAdd ((n:ℝ) * x) =
      eAdd (A - (n:ℝ)*D) := by
    unfold eAdd
    rw [← Complex.exp_add,← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [atom_eq]
  change Atom22.prod n F H M z =
    eAdd (((1:ℤ):ℝ)*A) * eAdd ((Kuz.signed true n : ℝ)*(x+D)) *
      profile n F H y c (x+D) * eAdd (-(Kuz.signed true n : ℝ)*x)
  unfold Atom22.prod
  rw [hx,hY,hr]
  simp only [Kuz.signed,↓reduceIte,Int.cast_one,one_mul,Int.cast_neg,Int.cast_natCast,neg_neg]
  change (↑(Real.sqrt Y * Real.sqrt y) : ℂ) * (F (2*Real.pi*Y) * H (2*Real.pi*n*y)) *
    (eAdd (A-s*Y) * eAdd ((n:ℝ)*x)) =
      eAdd A * eAdd ((-(n:ℝ))*(x+D)) * profile n F H y c (x+D) * eAdd ((n:ℝ)*x)
  rw [ph,hs,he,← hph,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_mul]
  unfold profile kernel
  dsimp only [s]
  ring
#print axioms identity
end Profile22
end R22
end GoldbachBelowTwo.Hydra051.Independent
