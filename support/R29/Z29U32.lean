import SeparationR29
import Z29U24
import Z29U22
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
namespace R29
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
namespace Lemma32

/-- The increasing height truncations exhaust the fundamental domain for every positive scale. -/
theorem tile_limit (d : ℕ) (hd : 0 < d) {H : ℍ → ℂ} (h : IntegrableOn H ModularGroup.fd) :
    Tendsto (fun N : ℕ ↦ ∫ w in {w : ℍ | w ∈ ModularGroup.fd ∧
      w.im ≤ (d : ℝ) * Real.exp (EdgeR27.level N)}, H w)
      atTop (𝓝 (∫ w in ModularGroup.fd, H w)) := by
  let cutoff (N : ℕ) := (d : ℝ) * Real.exp (EdgeR27.level N)
  let s (N : ℕ) := ModularGroup.truncatedFundamentalDomain (cutoff N)
  have hd' : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  have hlevel : Tendsto EdgeR27.level atTop atTop := by
    unfold EdgeR27.level
    exact tendsto_natCast_atTop_atTop.const_mul_atTop (mul_pos (by norm_num) Real.pi_pos)
  have htop : Tendsto cutoff atTop atTop :=
    (Real.tendsto_exp_atTop.comp hlevel).const_mul_atTop hd'
  have hmono : Monotone cutoff := by
    intro i j hij
    apply mul_le_mul_of_nonneg_left _ hd'.le
    apply Real.exp_le_exp.mpr
    unfold EdgeR27.level
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hij) (by positivity)
  have hs : ∀ N, MeasurableSet (s N) := fun N ↦
    (ModularGroup.isCompact_truncatedFundamentalDomain (cutoff N)).measurableSet
  have hm : Monotone s := by
    intro i j hij w hw
    exact ⟨hw.1, hw.2.trans (hmono hij)⟩
  have hu : (⋃ N, s N) = ModularGroup.fd := by
    refine Set.Subset.antisymm (iUnion_subset fun _ _ hw ↦ hw.1) ?_
    intro w hw
    obtain ⟨N, hN⟩ := (htop.eventually (eventually_ge_atTop w.im)).exists
    exact mem_iUnion.mpr ⟨N, hw, hN⟩
  have hi : IntegrableOn H (⋃ N, s N) := by rwa [hu]
  have ht := tendsto_setIntegral_of_monotone hs hm hi
  rw [hu] at ht
  exact ht

#print axioms tile_limit

end Lemma32
end R29
end GoldbachBelowTwo.Hydra051.Independent
