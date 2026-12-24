import OrderedR44
import Z44U08
import Z44U16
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
namespace SieveR44
open R33.FixedR33 R42.DuoR42 R42.QuadR42 R28.Lemma42 R28.Lemma44
open R10.Resolution
open scoped InnerProductSpace
variable {q : ℕ} [NeZero q] {h n : ℕ} {f : ℝ → ℂ} {w b : Bool}
set_option maxHeartbeats 680000

open RawR44 OrderedR44
variable (A : RawR44.Atlas) (W : RawR44.Count A) (k : RawR44.Gap A)

def holomorphic : MomentDI := fun q _ K N a =>
  ∑ k ∈ (Finset.Icc 2 ⌊K⌋₊).filter Even,
    ((k-1).factorial : ℝ) / (4*Real.pi)^(k-1) *
      ∑ j : Fin ((FixedR33.hol q).dim k),
        ‖∑ n ∈ dyadic N, a n * (((n:ℝ)^(-(((k:ℝ)-1)/2)) : ℝ) : ℂ) *
          HoloR42.raw q false (FixedR33.hol q) k j n‖^2

def maass (A : RawR44.Atlas) : MomentDI := fun q _ K N a =>
  ∑' i : (A q).ι, if ‖spec ((A q).lam i)‖ ≤ K then
    ‖∑ n ∈ dyadic N, a n *
      (RawR44.rho (A q) i false false n * (2 * (Real.sqrt (n:ℝ) : ℂ)))‖^2 /
      (Complex.cosh (Real.pi * spec ((A q).lam i))).re else 0

/-- Pascadi, Lemma 3.9, at infinity. Closed right endpoint, both parameters at least one half. -/
def Large (F : MomentDI) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ (q : ℕ) [NeZero q],
    ∀ K : ℝ, 1/2 ≤ K → ∀ N : ℝ, 1/2 ≤ N → ∀ a : ℕ → ℂ,
      (∀ n, a n ≠ 0 → N < (n:ℝ) ∧ (n:ℝ) ≤ 2*N) →
      F q K N a ≤ C * ((K^2 + N^(1+ε)/(q:ℝ)) * ∑ n ∈ dyadic N, ‖a n‖^2)

theorem hol_eq (D : Original.Bases) : DuoR42.holSum D = holomorphic := by
  funext q inst K N a
  exact Lemma08.holSum_eq D (FixedR33.hol q) (area q) K N a

theorem maa_eq : DuoR42.maaSum (OrderedR44.bases A W k) = maass A := by
  funext q inst K N a
  exact OrderedR44.finite_window A W k q K (fun i =>
    ‖∑ n ∈ dyadic N, a n *
      (RawR44.rho (A q) i false false n * (2 * (Real.sqrt (n:ℝ) : ℂ)))‖^2 /
      (Complex.cosh (Real.pi * spec ((A q).lam i))).re)

theorem move {F G : MomentDI} (loc : ∀ (q : ℕ) [NeZero q] (K N : ℝ) (a b : ℕ → ℂ),
    (∀ n ∈ dyadic N, a n = b n) → F q K N a = F q K N b)
    (e : F = G) (s : Large G) : EstimateDI F := by
  apply (Lemma16.estimate_fin F loc).mpr
  intro ε he
  obtain ⟨C,v⟩ := s ε he
  refine ⟨C,?_⟩
  intro q i K hk N hn a ha
  rw [e]
  exact v q K (by linarith) N hn a ha

theorem first (s : Large holomorphic) : EstimateDI (DuoR42.holSum (OrderedR44.bases A W k)) :=
  move (Lemma16.holSum_loc _) (hol_eq _) s

theorem second (s : Large (maass A)) : EstimateDI (DuoR42.maaSum (OrderedR44.bases A W k)) :=
  move (Lemma16.maaSum_loc _) (maa_eq A W k) s

#print axioms hol_eq
#print axioms maa_eq
#print axioms move
#print axioms first
#print axioms second
end SieveR44
end R44
end GoldbachBelowTwo.Hydra051.Independent
