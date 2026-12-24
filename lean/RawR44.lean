import SpaceR44
import CommonR43
import Operator10
import SelectedR42
import PhaseR42
import PairedR41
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
namespace R44
open R43
open R42
open R41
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
namespace RawR44
open R33.FixedR33 R42.DuoR42 R42.QuadR42 R28.Lemma42 R28.Lemma44
open R10.Resolution
open scoped InnerProductSpace
variable {q : ℕ} [NeZero q] {h n : ℕ} {f : ℝ → ℂ} {w b : Bool}
set_option maxHeartbeats 680000

open SpaceR44
abbrev Atlas := ∀ q : ℕ, [NeZero q] → SpaceR44.Family q

def Count (A : Atlas) := ∀ (q : ℕ) [NeZero q], SpaceR44.Weyl (A q)
def Gap (A : Atlas) := ∀ (q : ℕ) [NeZero q], SpaceR44.Kim (A q)

def rho (F : SpaceR44.Family q) (i : F.ι) (w b : Bool) (n : ℕ) : ℂ :=
  ModesR42.coeff (F.form i) (TwoCusps.chart q w) (spec (F.lam i)) b n

def disc (F : SpaceR44.Family q) (w b : Bool) (h n : ℕ) (f : ℝ → ℂ) :=
  ∑' i : F.ι, conj (rho F i false false h) * rho F i w b n *
    ((Real.sqrt ((h:ℝ)*n) : ℂ) / Complex.cosh (Real.pi * spec (F.lam i))) *
      Kuz.transform b f (spec (F.lam i))

def phi (j : IndexB q) (t : ℝ) (w b : Bool) (n : ℕ) :=
  ModesR42.coeff (fun z => Regular60.E j z (spectral t)) (TwoCusps.chart q w) t b n

def waves (q : ℕ) [NeZero q] (w b : Bool) (h n : ℕ) (f : ℝ → ℂ) :=
  ∑ j : IndexB q, (1/(4*Real.pi):ℂ) * ∫ t:ℝ, conj (phi j t false false h) * phi j t w b n *
    ((Real.sqrt ((h:ℝ)*n) : ℂ) / (Real.cosh (Real.pi*t) : ℂ)) * Kuz.transform b f t

def regular (q : ℕ) [NeZero q] (w b : Bool) (h n : ℕ) (f : ℝ → ℂ) :=
  if b then 0 else ∑' j : ℕ, let k := 2*j+2; ∑ i : Fin ((FixedR33.hol q).dim k), ((k-1).factorial : ℂ) *
      conj (HoloR42.psi q false (FixedR33.hol q) k i h) *
      HoloR42.psi q w (FixedR33.hol q) k i n * (Real.sqrt ((h:ℝ)*n) : ℂ) * holo f k

def geo (q : ℕ) (w b : Bool) (h n : ℕ) (f : ℝ → ℂ) : ℂ :=
  if w then ∑' c : ℕ, if 0 < c ∧ Nat.Coprime c q then
    kloosterman h (Kuz.signed b n * (invMod q c : ℤ)) c / ((c * Real.sqrt q : ℝ) : ℂ) *
      f (4 * Real.pi * Real.sqrt ((h : ℝ)*n) / (c * Real.sqrt q)) else 0
  else ∑' c : ℕ, if 0 < c ∧ q ∣ c then
    kloosterman h (Kuz.signed b n) c / (c:ℂ) * f (4 * Real.pi * Real.sqrt ((h:ℝ)*n) / (c:ℝ)) else 0

def Kuznetsov (A : Atlas) (w : Bool) : Prop :=
  ∀ (q : ℕ) [NeZero q] (b : Bool) (h n : ℕ), 0 < h → 0 < n → ∀ f, FoldPairs.test f →
    geo q w b h n f = disc (A q) w b h n f + waves q w b h n f + regular q w b h n f

theorem blocks (q : ℕ) [NeZero q] (w b : Bool) (h n : ℕ) (f : ℝ → ℂ) :
    (∑' j:ℕ, FormR42.block q (FixedR33.hol q) w b h n f (2*j+2)) =
      regular q w b h n f := by
  cases b
  · rfl
  · simp [regular,FormR42.block]

#print axioms blocks
end RawR44
end R44
end GoldbachBelowTwo.Hydra051.Independent
