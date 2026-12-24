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
namespace R28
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
namespace Lemma24

open Paper39 WitnessMove P39

/-- BHM (2.15), p.706, at the principal character. Both rows on a single
level family, a single positive constant, and the same real cutoff. -/
def Shared215 (D : Original.Bases) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ (q : ℕ) [NeZero q] (T : ℝ), 1 ≤ T → ∀ m : ℕ, 1 ≤ m →
      let A := D.atQ q
      Exchange.bhm A.H ⌊T⌋₊ m ≤ C * ((q : ℝ) * T * m) ^ ε * T ^ 2 ∧
      (∑ i ∈ mc17 (A.S.base A.H).discrete T, (m : ℝ) * ‖A.S.F.rhoW i 1 m‖ ^ 2 /
        (Complex.cosh (Real.pi * A.S.t i)).re) ≤
        C * ((q : ℝ) * T * m) ^ ε * T ^ 2 * (m : ℝ) ^ (2 * (7/64) : ℝ)

/-- The integer-weight bound extends to a real window without dyadic loss.
Only the larger constant needs a sign condition. -/
theorem real_cutoff {H : HolData} {q m : ℕ} {ε B C T : ℝ}
    (hε : 0 < ε) (hC : 0 ≤ C) (hBC : B ≤ C) (hT : 1 ≤ T)
    (hb : ∀ N : ℕ, 2 ≤ N →
      Exchange.bhm H N m ≤ B * ((q : ℝ) * N * m) ^ ε * (N : ℝ) ^ 2) :
    Exchange.bhm H ⌊T⌋₊ m ≤ C * ((q : ℝ) * T * m) ^ ε * T ^ 2 := by
  by_cases h : 2 ≤ ⌊T⌋₊
  · have hle := Nat.floor_le (show 0 ≤ T by linarith)
    have hp : ((q : ℝ) * ⌊T⌋₊ * m) ^ ε ≤ ((q : ℝ) * T * m) ^ ε :=
      Real.rpow_le_rpow (by positivity)
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle
          (Nat.cast_nonneg q)) (Nat.cast_nonneg m)) hε.le
    exact (hb _ h).trans (mul_le_mul (mul_le_mul hBC hp (by positivity) hC)
      (pow_le_pow_left₀ (Nat.cast_nonneg _) hle 2) (sq_nonneg _) (by positivity))
  · have he : Finset.Icc 2 ⌊T⌋₊ = ∅ :=
      Finset.eq_empty_of_forall_notMem fun _ hi =>
        h ((Finset.mem_Icc.mp hi).1.trans (Finset.mem_Icc.mp hi).2)
    rw [Exchange.bhm, he, Finset.filter_empty, Finset.sum_empty]
    positivity

/-- No basis existence or spectral estimate is postulated by the bridge. -/
theorem shared_iff (D : Original.Bases) :
    Shared215 D ↔ G15.BHM215 D ∧ Exchange.Upper (Exchange.canonical D) := by
  constructor
  · intro h
    constructor
    · apply G15.bhm215_of_maass D
      intro ε hε
      obtain ⟨C, _, b⟩ := h ε hε
      exact ⟨C, fun q _ T hT m hm => (b q T hT m hm).2⟩
    · intro ε hε
      obtain ⟨C, _, b⟩ := h ε hε
      refine ⟨C, ?_⟩
      intro q _ N hN m hm
      have hn : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
      have a := (b q N hn m hm).1
      rw [Nat.floor_natCast] at a
      exact a
  · rintro ⟨u, v⟩ ε hε
    obtain ⟨M, a⟩ := G15.maass_of_bhm215 D u ε hε
    obtain ⟨B, b⟩ := v ε hε
    let C := max 1 (max M B)
    have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hmC : M ≤ C := (le_max_left M B).trans (le_max_right _ _)
    have hbC : B ≤ C := (le_max_right M B).trans (le_max_right _ _)
    refine ⟨C, hC, ?_⟩
    intro q _ T hT m hm
    constructor
    · exact real_cutoff hε hC.le hbC hT (fun N hN => b q N hN m hm)
    · exact (a q T hT m hm).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hmC
          (by positivity)) (sq_nonneg T)) (by positivity))

/-- Exactly the two R18 inputs, including the existential witness. -/
theorem exchange_iff :
    (∃ D : Original.Bases, Shared215 D) ↔ Exchange.maa ∧ Exchange.holomorphic := by
  constructor
  · rintro ⟨D, h⟩
    obtain ⟨a, b⟩ := (shared_iff D).mp h
    exact ⟨⟨D, a⟩, Exchange.canonical D, b⟩
  · rintro ⟨⟨D, a⟩, b⟩
    exact ⟨D, (shared_iff D).mpr ⟨a, Exchange.back D (Exchange.hol_on b D)⟩⟩

#print axioms real_cutoff
#print axioms shared_iff
#print axioms exchange_iff

end Lemma24
end R28
end GoldbachBelowTwo.Hydra051.Independent
