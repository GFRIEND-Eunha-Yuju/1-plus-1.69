import FloorR29
import Z29U23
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
namespace Lemma49

/-- The integer translation by `m` is represented by the modular generator raised to `m`. -/
theorem translate (m : ℤ) :
    ∃ t : SL(2, ℤ), ent (R22.Cast22.liftZ t) 1 0 = 0 ∧
      R13.J01.dil (R22.Cast22.liftZ t) = 1 ∧ R13.J01.shift (R22.Cast22.liftZ t) = m := by
  refine ⟨ModularGroup.T ^ m, ?_⟩
  simp only [R13.J01.dil, R13.J01.shift, R22.Cast22.entry, ModularGroup.coe_T_zpow]
  simp

private theorem factor_iff {n : ℕ} (hn : 0 < n) {m j : ℤ} {k : Fin n} :
    (m : ℝ) / (n : ℝ) = (k.val : ℝ) / n + j ↔ m = (k.val : ℤ) + (n : ℤ) * j := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  rw [div_eq_iff hn', add_mul, div_mul_cancel₀ _ hn', mul_comm (j : ℝ)]
  constructor <;> intro h <;> exact_mod_cast h

/-- Split a rational translation into its representative in `[0, 1)` and an integer. -/
theorem factor {n : ℕ} (hn : 0 < n) (m : ℤ) :
    ∃ k : Fin n, ∃ j : ℤ, (m : ℝ) / (n : ℝ) = (k.val : ℝ) / n + j := by
  have hpos : 0 < (n : ℤ) := by exact_mod_cast hn
  have hlo := Int.emod_nonneg m hpos.ne'
  have hhi := Int.emod_lt_of_pos m hpos
  refine ⟨⟨(m % (n : ℤ)).toNat, by omega⟩, m / (n : ℤ), (factor_iff hn).mpr ?_⟩
  simpa only [Int.toNat_of_nonneg hlo] using (Int.emod_add_mul_ediv m (n : ℤ)).symm

/-- Two such decompositions of the same translation have the same residue index. -/
theorem factor_unique {n : ℕ} (hn : 0 < n) {m : ℤ} {k k' : Fin n} {j j' : ℤ}
    (h : (m : ℝ) / (n : ℝ) = (k.val : ℝ) / n + j)
    (h' : (m : ℝ) / (n : ℝ) = (k'.val : ℝ) / n + j') : k = k' := by
  have residue (a : Fin n) (b : ℤ) (e : m = (a.val : ℤ) + (n : ℤ) * b) :
      m % (n : ℤ) = (a.val : ℤ) := by
    rw [e, Int.add_mul_emod_self_left]
    exact Int.emod_eq_of_lt (by positivity) (by exact_mod_cast a.isLt)
  have eq := (residue k j ((factor_iff hn).mp h)).symm.trans
    (residue k' j' ((factor_iff hn).mp h'))
  apply Fin.ext
  exact_mod_cast eq

/-- The representative index exists uniquely, allowing the integer shift to vary. -/
theorem factor_existsUnique {n : ℕ} (hn : 0 < n) (m : ℤ) :
    ∃! k : Fin n, ∃ j : ℤ, (m : ℝ) / (n : ℝ) = (k.val : ℝ) / n + j := by
  obtain ⟨k, j, h⟩ := factor hn m
  refine ⟨k, ⟨j, h⟩, ?_⟩
  rintro k' ⟨j', h'⟩
  exact factor_unique hn h' h

#print axioms translate
#print axioms factor
#print axioms factor_unique
#print axioms factor_existsUnique

end Lemma49
end R29
end GoldbachBelowTwo.Hydra051.Independent
