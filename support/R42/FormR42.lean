import SpaceR42
import HoloR42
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
namespace R42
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
namespace FormR42
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x
variable {q : ℕ} [NeZero q] {A : Frame q true} {J : Incident q}
open R23.Columns23 R23.Parse23 R21.Cell24
open R33.FixedR33
variable {X Y : ℍ → ℂ} {F H : ℝ → ℂ}
set_option maxHeartbeats 500000

open R25.SpectrumR25 R25.BisectR25 R38.WavesR38
variable {o : Bool} {S T : Set ℝ}

open GermR42 SpaceR42 R17.Printed
variable {w b : Bool} {h n : ℕ}

def disc (C : Spatial.CuspBasis q) (w b : Bool) (h n : ℕ) (f : ℝ → ℂ) :=
  ∑' i : ℕ, conj (ModesR42.coeff (C.form i) 1 (spec (C.ev i)) false h) *
    ModesR42.coeff (C.form i) (TwoCusps.chart q w) (spec (C.ev i)) b n *
    ((Real.sqrt ((h:ℝ)*n) : ℂ) / Complex.cosh (Real.pi * spec (C.ev i))) *
      Kuz.transform b f (spec (C.ev i))

theorem disc_eq (C : Spatial.CuspBasis q) (w b : Bool) (hh : 0 < h) (hn : 0 < n) (f : ℝ → ℂ) :
    disc C w b h n f = R17.Printed.row C w b h n f := by
  apply tsum_congr
  intro i
  have he := ModesR42.disc C i false false hh
  change ModesR42.coeff (C.form i) 1 _ false h = Fiber.rho C 1 i h at he
  rw [he,ModesR42.disc C i w b hn]

def waves (D : SeriesData q) (w b : Bool) (h n : ℕ) (f : ℝ → ℂ) :=
  ∑ j : D.ι, (1/(4*Real.pi):ℂ) * ∫ t : ℝ,
    conj (line D t j false false h) * line D t j w b n *
      ((Real.sqrt ((h:ℝ)*n) : ℂ) / (Real.cosh (Real.pi*t) : ℂ)) * Kuz.transform b f t

theorem waves_eq (D : SeriesData q) (w b : Bool) (hh : 0 < h) (hn : 0 < n) (f : ℝ → ℂ) :
    waves D w b h n f =
      ∑ j : (incident q).ι, (1/(4*Real.pi):ℂ) * ∫ t : ℝ,
        conj ((incident q).X t j (h:ℤ)) *
          (if w then (incident q).Y else (incident q).X) t j (Kuz.signed b n) *
          ((Real.sqrt ((h:ℝ)*n) : ℂ) / (Real.cosh (Real.pi*t) : ℂ)) * Kuz.transform b f t := by
  obtain ⟨e,he⟩ := spatial D
  refine Fintype.sum_equiv e _ _ ?_
  intro j
  apply congrArg (fun z : ℂ => (1/(4*Real.pi):ℂ) * z)
  apply integral_congr_ae
  filter_upwards [he] with t ht
  rw [(ht j).2.2 false false h hh,(ht j).2.2 w b n hn]
  rfl

def block (q : ℕ) [NeZero q] (H : HolData) (w b : Bool) (h n : ℕ) (f : ℝ → ℂ) (k : ℕ) : ℂ :=
  if b then 0 else ∑ i : Fin (H.dim k),
    B7.term151 k h n f (HoloR42.psi q false H k i h) (HoloR42.psi q w H k i n)

theorem block_eq {H : HolData} (a : B2.AreaHol q H) (w b : Bool) (hh : 0 < h)
    (hn : 0 < n) (f : ℝ → ℂ) (j : ℕ) :
    block q H w b h n f (2*j+2) = R17.N20.weightTerm q H w b h n f (2*j+2) := by
  have e : Even (2*j+2) := ⟨j+1, by omega⟩
  have ge : 2 ≤ 2*j+2 := by omega
  simp only [block,R17.N20.weightTerm,HoloR42.psi_eq false e ge a _ hh,HoloR42.psi_eq w e ge a _ hn]
  rfl

def rhs (C : Spatial.CuspBasis q) (D : SeriesData q) (H : HolData)
    (w b : Bool) (h n : ℕ) (f : ℝ → ℂ) :=
  disc C w b h n f + waves D w b h n f + ∑' j : ℕ, block q H w b h n f (2*j+2)

theorem identify (C : Spatial.CuspBasis q) (D : SeriesData q) {H : HolData}
    (a : B2.AreaHol q H) (w b : Bool) (hh : 0 < h) (hn : 0 < n) (f : ℝ → ℂ) :
    (kloostermanSide q 1 (TwoCusps.chart q w) h (Kuz.signed b n) f = rhs C D H w b h n f) ↔
      Equation C H (incident q) w b h n f := by
  unfold rhs Equation
  rw [disc_eq C w b hh hn,waves_eq D w b hh hn]
  simp_rw [block_eq a w b hh hn f]

#print axioms disc_eq
#print axioms waves_eq
#print axioms block_eq
#print axioms identify
end FormR42
end R42
end GoldbachBelowTwo.Hydra051.Independent
