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
namespace R39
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
namespace Lemma15
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x

/-- Eventual constancy of the pairing passes to the strong limit in its conjugated slot. -/
theorem eventual_pair {q : ℕ} [NeZero q] (Y : ℕ → ℍ → ℂ) (x : Lp ℂ 2 (areaAt q))
    (h : LimitR38.Converges q Y x) (F : ℍ → ℂ) (hf : MemLp F 2 (areaAt q)) (c : ℂ)
    (hc : ∀ᶠ n in atTop, (∫ z, F z * conj (Y n z) ∂areaAt q) = c) :
    (∫ z, F z * conj (x z) ∂areaAt q) = c := by
  obtain ⟨hy, ht⟩ := h
  have flipPair (G : ℍ → ℂ) :
      (∫ z, G z * conj (F z) ∂areaAt q) = conj (∫ z, F z * conj (G z) ∂areaAt q) := by
    rw [← integral_conj]
    simp only [map_mul, starRingEnd_self_apply, mul_comm]
  apply (starRingEnd ℂ).injective
  rw [← flipPair ⇑x]
  refine tendsto_nhds_unique (R38.Lemma12.paired Y hy x ht F hf)
    ((tendsto_const_nhds (x := conj c)).congr' ?_)
  filter_upwards [hc] with n hn
  exact ((flipPair (Y n)).trans (congrArg (starRingEnd ℂ) hn)).symm

/-- Equal pairings with the limit and the target annihilate their residual. -/
theorem resid {q : ℕ} [NeZero q] (F X : ℍ → ℂ)
    (hf : MemLp F 2 (areaAt q)) (hx : MemLp X 2 (areaAt q)) (x : Lp ℂ 2 (areaAt q))
    (heq : (∫ z, F z * conj (x z) ∂areaAt q) = ∫ z, F z * conj (X z) ∂areaAt q) :
    (∫ z, F z * conj (X z - x z) ∂areaAt q) = 0 := by
  simp only [map_sub, mul_sub]
  rw [integral_sub (f := fun z ↦ F z * conj (X z)) (g := fun z ↦ F z * conj (x z))
    (hf.integrable_mul hx.star) (hf.integrable_mul (Lp.memLp x).star), heq, sub_self]

#print axioms eventual_pair
#print axioms resid

end Lemma15
end R39
end GoldbachBelowTwo.Hydra051.Independent
