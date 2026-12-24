import FormR42
import Z42U16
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
namespace GateR42
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x
variable {q : ℕ} [NeZero q] {A : Frame q true} {J : Incident q}
open R23.Columns23 R23.Parse23 R21.Cell24
open R33.FixedR33
variable {X Y : ℍ → ℂ} {F H : ℝ → ℂ}
set_option maxHeartbeats 500000

open R25.SpectrumR25 R25.BisectR25 R38.WavesR38
variable {o : Bool} {S T : Set ℝ}

open GermR42 FormR42 R17.Printed
variable {w b : Bool} {h n : ℕ}

/-- An approximation on arbitrarily large cutoffs. The witnesses are fixed
before ε varies. No assertion about any Fourier coefficient is an input. -/
def At (q : ℕ) [NeZero q] (w b : Bool) (h n : ℕ) (f : ℝ → ℂ) : Prop :=
  ∃ (C : Spatial.CuspBasis q) (D : SeriesData q) (H : HolData), B2.AreaHol q H ∧
    ∀ ε : ℝ, 0 < ε → ∃ᶠ N in atTop,
      dist (geom q w b h n f N) (rhs C D H w b h n f) < ε

theorem recover (hh : 0 < h) (hn : 0 < n) (hf : FoldPairs.test F) (z : ℂ) :
    (∀ ε : ℝ, 0 < ε → ∃ᶠ N in atTop, dist (geom q w b h n F N) z < ε) ↔
      kloostermanSide q 1 (TwoCusps.chart q w) h (Kuz.signed b n) F = z := by
  have he : ∀ᶠ N in atTop, geom q w b h n F N =
      kloostermanSide q 1 (TwoCusps.chart q w) h (Kuz.signed b n) F :=
    Lemma16.cut_eventually_eq q w b hh hn F hf
  constructor
  · intro hp
    by_contra hx
    obtain ⟨N,hu,hv⟩ := ((hp _ (dist_pos.mpr hx)).and_eventually he).exists
    rw [hv] at hu
    exact lt_irrefl _ hu
  · intro hx ε hε
    exact (he.mono fun N hN => by rw [hN,hx,dist_self]; exact hε).frequently

theorem row (hh : 0 < h) (hn : 0 < n) (hf : FoldPairs.test F) (p : At q w b h n F) :
    R17.Printed.InstanceAt q w b h n F := by
  obtain ⟨C,D,H,a,z⟩ := p
  exact ⟨C,H,incident q,a,(identify C D a w b hh hn F).mp ((recover hh hn hf _).mp z)⟩

def fixed (q : ℕ) [NeZero q] : SeriesData q :=
  let J := incident q
  ⟨J.ι,J.fin,J.σ,J.hs,J.hc,J.hi,J.E,J.cont⟩

theorem fixed_iff (hh : 0 < h) (hn : 0 < n) (hf : FoldPairs.test F) :
    At q w b h n F ↔
    ∃ (C : Spatial.CuspBasis q) (H : HolData), B2.AreaHol q H ∧
      R17.Printed.Equation C H (incident q) w b h n F := by
  constructor
  · rintro ⟨C,D,H,a,z⟩
    exact ⟨C,H,a,(identify C D a w b hh hn F).mp ((recover hh hn hf _).mp z)⟩
  · rintro ⟨C,H,a,x⟩
    exact ⟨C,fixed q,H,a,(recover hh hn hf _).mpr ((identify C (fixed q) a w b hh hn F).mpr x)⟩

def AtFricke : Prop :=
  ∀ (q : ℕ) [NeZero q] (b : Bool) (n : ℕ), 0 < n → ∀ f, FoldPairs.test f → At q true b 1 n f

def AtInfinity : Prop :=
  ∀ (q : ℕ) [NeZero q], 1 < q → ∀ (b : Bool) (h n : ℕ), 0 < h → 0 < n →
    Rows14.supported q h → ∀ f, FoldPairs.test f → At q false b h n f

theorem mixed (p : AtFricke) : R17.Printed.Mixed :=
  fun q _ b n hn _ f hf _ _ => row one_pos hn hf (p q b n hn f hf)

theorem same (w : AtInfinity) : R17.Printed.Same :=
  fun q _ hq b h n hh hn hs _ f hf _ _ => row hh hn hf (w q hq b h n hh hn hs f hf)

theorem trace (p : AtFricke) (s : Mixed18.SieveInfty) : Concrete23 :=
  ((Anchor.iff_trace (Journals.sieve_iff.mp (Mixed18.sieve s))).mp (mixed p)).2

#print axioms row
#print axioms fixed_iff
#print axioms mixed
#print axioms same
#print axioms trace
end GateR42
end R42
end GoldbachBelowTwo.Hydra051.Independent
