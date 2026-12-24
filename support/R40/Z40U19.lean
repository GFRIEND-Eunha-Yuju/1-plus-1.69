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
namespace R40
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
namespace Lemma19
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x

theorem zero_of_dense {q : ℕ} [NeZero q] (G : ℍ → ℂ)
    (hg : MemLp G 2 (areaAt q))
    (hd : ∀ ε : ℝ, 0 < ε → ∃ U : ℍ → ℂ, MemLp U 2 (areaAt q) ∧
      (∫ z, U z * conj (G z) ∂areaAt q) = 0 ∧
      (∫ z, ‖U z - G z‖ ^ 2 ∂areaAt q) < ε) :
    G =ᵐ[areaAt q] 0 := by
  have hnonneg : 0 ≤ (fun z => ‖G z‖ ^ 2) := fun z => sq_nonneg _
  have hzero : (∫ z, ‖G z‖ ^ 2 ∂areaAt q) = 0 := by
    by_contra hne
    have hpos : 0 < ∫ z, ‖G z‖ ^ 2 ∂areaAt q :=
      lt_of_le_of_ne (integral_nonneg hnonneg) (Ne.symm hne)
    obtain ⟨U, hu, hort, hlt⟩ := hd _ hpos
    rw [R25.Lemma01.diff_energy hg hu, hort, Complex.zero_re, mul_zero, sub_zero] at hlt
    have hu0 : 0 ≤ ∫ z, ‖U z‖ ^ 2 ∂areaAt q := integral_nonneg fun z => sq_nonneg _
    exact (not_lt_of_ge (le_add_of_nonneg_left hu0)) hlt
  have hae := (integral_eq_zero_iff_of_nonneg hnonneg hg.norm.integrable_sq).mp hzero
  filter_upwards [hae] with z hz
  simpa only [Pi.zero_apply, sq_eq_zero_iff, norm_eq_zero] using hz

#print axioms zero_of_dense

theorem zero_of_smooth {q : ℕ} [NeZero q] (G : ℍ → ℂ)
    (hg : MemLp G 2 (areaAt q))
    (hd : ∀ ε : ℝ, 0 < ε → ∃ U : ℍ → ℂ, CuspR25.Smooth q U ∧
      (∫ z, ‖U z - G z‖ ^ 2 ∂areaAt q) < ε)
    (ho : ∀ U : ℍ → ℂ, CuspR25.Smooth q U →
      (∫ z, U z * conj (G z) ∂areaAt q) = 0) :
    G =ᵐ[areaAt q] 0 := by
  apply zero_of_dense G hg
  intro ε hε
  obtain ⟨U, hu, hlt⟩ := hd ε hε
  exact ⟨U, hu.mem, ho U hu, hlt⟩

#print axioms zero_of_smooth

end Lemma19
end R40
end GoldbachBelowTwo.Hydra051.Independent
