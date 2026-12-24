import TraceR44
import SieveR44
import PointR44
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
namespace PapersR44
open R33.FixedR33 R42.DuoR42 R42.QuadR42 R28.Lemma42 R28.Lemma44
open R10.Resolution
open scoped InnerProductSpace
variable {q : ℕ} [NeZero q] {h n : ℕ} {f : ℝ → ℂ} {w b : Bool}
set_option maxHeartbeats 680000

open R18.Exchange
def resolution (A : RawR44.Atlas) : Prop :=
  ∀ (q : ℕ) [NeZero q], ∃ a c : ℝ, 0 < a ∧ 0 < c ∧
    Tendsto (fun x : ℝ => (Nat.card {i : (A q).ι // a * (A q).lam i ≤ x} : ℝ) / x)
      atTop (𝓝 c)

/-- T. 2.3, for the two singular cusps in use; a choice of holomorphic basis
    is made within the theorem, independently of the other references. -/
def Trace (w : Bool) : Prop := ∃ (A : RawR44.Atlas) (U : R18.Exchange.Forms), resolution A ∧
  ∀ (q : ℕ) [NeZero q] (b : Bool) (h n : ℕ), 0 < h → 0 < n → ∀ f, FoldPairs.test f →
    RawR44.geo q w b h n f = RawR44.disc (A q) w b h n f + RawR44.waves q w b h n f +
      ∑' j : ℕ, FormR42.block q (U.H q) w b h n f (2*j+2)

def holomorphic (U : R18.Exchange.Forms) : MomentDI := fun q _ K N a =>
  ∑ k ∈ (Finset.Icc 2 ⌊K⌋₊).filter Even,
    ((k-1).factorial : ℝ) / (4*Real.pi)^(k-1) *
      ∑ j : Fin ((U.H q).dim k), ‖∑ n ∈ dyadic N, a n *
        (((n:ℝ)^(-(((k:ℝ)-1)/2)) : ℝ) : ℂ) *
        PowerSeries.coeff n (UpperHalfPlane.qExpansion 1 ((U.H q).form k j))‖^2

def LargeH : Prop := ∃ U : R18.Exchange.Forms, SieveR44.Large (holomorphic U)
def LargeM : Prop := ∃ A : RawR44.Atlas, resolution A ∧ SieveR44.Large (SieveR44.maass A)
def PointM : Prop := ∃ A : RawR44.Atlas, resolution A ∧ PointR44.L27 (PointR44.maa A)
def PointH : Prop := ∃ U : R18.Exchange.Forms,
  PointR44.L27 (fun q _ T n => R18.Exchange.topa (U.H q) T n)
def Mean : Prop := ∃ (A : RawR44.Atlas) (U : R18.Exchange.Forms), resolution A ∧
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ (q : ℕ) [NeZero q] (T : ℝ), 1 ≤ T → ∀ n : ℕ, 1 ≤ n →
      R18.Exchange.bhm (U.H q) ⌊T⌋₊ n ≤ C * ((q : ℝ) * T * n)^ε * T^2 ∧
      PointR44.maa A q T n ≤ C * ((q : ℝ) * T * n)^ε * T^2 * (n:ℝ)^(2*(7/64) : ℝ)

def Gap : Prop :=
  ∀ (q : ℕ) [NeZero q] (lam : ℝ) (u : ℍ → ℂ),
    IsMaassCuspForm q (spec lam) u → u ≠ 0 → |(spec lam).im| ≤ 7/64

theorem nonzero (F : SpaceR44.Family q) (i : F.ι) : F.form i ≠ 0 := by
  intro z
  have h := (SpaceR44.orth F).ne_zero i
  apply h
  change (F.mem i).toLp (F.form i) = 0
  apply Lp.ext
  filter_upwards [(F.mem i).coeFn_toLp, Lp.coeFn_zero ℂ 2 (areaAt q)] with x hx hz
  rw [hx,z,hz]

theorem bound (k : Gap) (A : RawR44.Atlas) : RawR44.Gap A :=
  fun q _ i => k q _ _ ((A q).eigen i) (nonzero (A q) i)

theorem integral (D : Original.Bases) (U : R18.Exchange.Forms) :
    holomorphic U = DuoR42.holSum D := by
  funext q inst K N a
  rw [Lemma08.holSum_eq D (U.H q) (U.area q)]
  apply Finset.sum_congr rfl
  intro j hj
  obtain ⟨ij,ev⟩ := Finset.mem_filter.mp hj
  have lo := (Finset.mem_Icc.mp ij).1
  simp only [HoloR42.identity ev lo (U.area q)]

#print axioms nonzero
#print axioms bound
#print axioms integral
end PapersR44
end R44
end GoldbachBelowTwo.Hydra051.Independent
