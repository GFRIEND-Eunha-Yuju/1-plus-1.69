import AnglePlus24
import V07
import V08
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
namespace R24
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
namespace Phase24
open AnglePlus24 R17.Orbital
variable {q n : ℕ} [NeZero q] {g : ℝ → ℂ}
theorem scalar (c b L R K P V : ℂ) (hb : b ≠ 0)
    (h : P * V = L * R) :
    (1 / (c * b)) * (K * b * P) * V = L * (c⁻¹ * K) * R := by
  rw [mul_assoc (1 / (c * b)),mul_assoc (K * b),h,one_div,mul_inv]
  calc
    _ = b⁻¹ * b * (L * (c⁻¹ * K) * R) := by ring
    _ = _ := by rw [inv_mul_cancel₀ hb,one_mul]

set_option maxHeartbeats 165000 in
theorem identity (hn : 0 < n) (hg : FoldPairs.test g) (M : SL2R)
    (hc : 0 < ent M 1 0) {y : ℝ} (hy : 0 < y) (x : ℝ) :
    AnglePlus24.atom n g M (Strip22.point x y) =
      wave 1 (Kuz.signed false n) (AnglePlus24.profile n g y) M x *
        eAdd (-(Kuz.signed false n : ℝ)*x) := by
  let z := Strip22.point x y
  let c := ent M 1 0
  let D := ent M 1 1 / c
  let A := ent M 0 0 / c
  let s := (x+D)/y
  let Y := (M • z).im
  let w := 2*Real.pi*n*y
  have hx : z.re = x := (Atom22.coords hy x).1
  have hY : z.im = y := (Atom22.coords hy x).2
  obtain ⟨hh,hr⟩ := Piece13.action M z s hc.ne' (by rw [hx,hY])
  rw [hY] at hh
  have he : 2 * Real.pi * Y = Profile22.low n c s w :=
    Piece14.height_lower hc hy hn hh
  have hs : Real.sqrt Y * Real.sqrt y = 1 / (c*Real.sqrt (1+s^2)) := Piece14.sqrt_weight hc hy hh
  have ph := Unit07.phase_split (s := s) (X := x) hy n A D Y rfl
  have rot : AnglePlus24.rot M z = R27.cayley s := by
    rw [AnglePlus24.rot,Unit12.rot M z hc.ne',hx,hY]
  have hw : 0 < w := by unfold w; positivity
  have hp := Unit08.packet (Vertical22.line_pos hn hc) hw s g
  change Positive20.packetSeed g (Profile22.low n c s w) w s =
    AnglePlus24.kernel g (Profile22.line n c) s w * (Real.sqrt (1+s^2):ℂ) *
      Complex.exp ((((Profile22.low n c s w+w)*s:ℝ):ℂ)*Complex.I) at hp
  rw [← he] at hp
  change AnglePlus24.atom n g M z =
    eAdd (((1:ℤ):ℝ)*A) * eAdd ((Kuz.signed false n : ℝ)*(x+D)) *
      AnglePlus24.profile n g y c (x+D) * eAdd (-(Kuz.signed false n : ℝ)*x)
  unfold AnglePlus24.atom
  rw [hx,hY,hr,rot,AnglePlus24.angular,(Positive20.expansion hg _ _ _).tsum_eq]
  change (↑(Real.sqrt Y * Real.sqrt y) : ℂ) * Positive20.packetSeed g (2*Real.pi*Y) w s * (eAdd (A-s*Y) * eAdd (-(n:ℝ)*x)) = _
  rw [hp]
  simp only [Kuz.signed,Bool.false_eq_true,↓reduceIte,Int.cast_one,one_mul,Int.cast_natCast]
  rw [hs,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_mul]
  have d : (Real.sqrt (1+s^2):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  exact scalar (c:ℂ) _ (eAdd A * eAdd ((n:ℝ)*(x+D))) (eAdd (-(n:ℝ)*x))
    (AnglePlus24.kernel g (Profile22.line n c) s w) _ _ d ph
#print axioms identity
end Phase24
end R24
end GoldbachBelowTwo.Hydra051.Independent
