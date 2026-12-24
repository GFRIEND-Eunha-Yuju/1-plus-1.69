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
namespace R19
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

namespace Q18

/-- Twice the exceptional parameter in Pascadi (2026), §3.3, on one basis family.
The constant eigenfunction is absent. No spectral root is part of this input. -/
def Exceptional (D : Original.Bases) : Prop :=
  ∀ (q : ℕ) [NeZero q] (i : ℕ), 0 < (D q).ev i → (D q).ev i < 1 / 4 →
    2 * Real.sqrt (1 / 4 - (D q).ev i) ≤ (7 : ℝ) / 32

/-- The upper endpoint is nonexceptional, including equality. -/
theorem row_iff {a : ℝ} (ha : 0 < a) :
    (0 < a → a < 1 / 4 → 2 * Real.sqrt (1 / 4 - a) ≤ 7 / 32) ↔
      (975 : ℝ) / 4096 ≤ a := by
  constructor
  · intro h
    rcases lt_or_ge a (1 / 4) with lt | ge
    · apply (B6.ks_sqrt_iff a).mp
      linarith only [h ha lt]
    · linarith only [ge]
  · intro h _ _
    linarith only [(B6.ks_sqrt_iff a).mpr h]

theorem iff_rows (D : Original.Bases) : Exceptional D ↔ Original.Gap D :=
  ⟨fun h q _ i => (row_iff ((D q).positive i)).mp (h q i),
   fun h q _ i => (row_iff ((D q).positive i)).mpr (h q i)⟩

/-- Completeness removes the choice of basis, including repeated eigenvalues. -/
theorem iff_eigenvalues (D : Original.Bases) : Exceptional D ↔ Papers.eigenvalues :=
  (iff_rows D).trans ((G20.gap_iff_abs_im D).trans (M17.ks D))

theorem gap {D : Original.Bases} (k : Exceptional D) : Journals.Gap :=
  (Journals.gap_iff (Original.bases_iff.mp ⟨D⟩)).mpr ((iff_eigenvalues D).mp k)

/-- Reconstruct the old witness using the canonical row on the very same D. -/
theorem toBound {D : Original.Bases} (k : Exceptional D) : Mixed18.Bound := by
  have rows := (G20.gap_iff_abs_im D).mp ((iff_rows D).mp k)
  exact ⟨D, fun q _ i => ⟨_, G20.row_eig D q i, rows q i⟩⟩

/-- The old existential witness need not be on D. -/
theorem ofBound (D : Original.Bases) (k : Mixed18.Bound) : Exceptional D :=
  (iff_eigenvalues D).mpr
    ((Journals.gap_iff (Original.bases_iff.mp ⟨D⟩)).mp (Mixed18.gap k))

theorem iff_bound (D : Original.Bases) : Exceptional D ↔ Mixed18.Bound :=
  ⟨toBound, ofBound D⟩

theorem exists_iff_bound : (∃ D : Original.Bases, Exceptional D) ↔ Mixed18.Bound := by
  constructor
  · rintro ⟨D, k⟩
    exact toBound k
  · rintro ⟨D, p⟩
    exact ⟨D, ofBound D ⟨D, p⟩⟩

/-- P26 p. 15 after (3.17). Lean row 0 is the first positive cusp eigenvalue.
Index n enumerates levels q = n+1, so level zero never enters the supremum. -/
def theta (D : Original.Bases) (q : ℕ) [NeZero q] : ℝ :=
  Real.sqrt (max 0 (1 / 4 - (D q).ev 0))

def thetaMax (D : Original.Bases) : ℝ :=
  sSup (Set.range fun n : ℕ => theta D (n + 1))

theorem theta_le_iff (D : Original.Bases) (q : ℕ) [NeZero q] :
    theta D q ≤ 7 / 64 ↔ (975 : ℝ) / 4096 ≤ (D q).ev 0 := by
  rw [theta, Real.sqrt_le_iff, max_le_iff]
  constructor
  · intro h
    linarith only [h.2.2]
  · intro h
    exact ⟨by norm_num, by norm_num, by linarith only [h]⟩

/-- Boundedness follows from positivity alone, independently of Kim–Sarnak. -/
theorem le_thetaMax (D : Original.Bases) (q : ℕ) [NeZero q] :
    theta D q ≤ thetaMax D := by
  apply le_csSup
  · refine ⟨(1 : ℝ) / 2, ?_⟩
    rintro _ ⟨n, rfl⟩
    change theta D (n + 1) ≤ (1 : ℝ) / 2
    rw [theta, Real.sqrt_le_iff, max_le_iff]
    exact ⟨by norm_num, by norm_num, by linarith only [(D (n + 1)).positive 0]⟩
  · cases q with
    | zero => exact (NeZero.ne 0 rfl).elim
    | succ n => exact ⟨n, rfl⟩

/-- Pascadi, Theorem 3.3 states the right side with 7/64, before doubling. -/
theorem iff_p26 (D : Original.Bases) : Exceptional D ↔ thetaMax D ≤ 7 / 64 := by
  rw [iff_rows]
  constructor
  · intro k
    apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨n, rfl⟩
    exact (theta_le_iff D (n + 1)).mpr (k (n + 1) 0)
  · intro k q _ i
    have first := (theta_le_iff D q).mp ((le_thetaMax D q).trans k)
    exact first.trans ((D q).sorted (Nat.zero_le i))

theorem iff_published (D : Original.Bases) :
    Papers.original ↔ Mixed18.SieveInfty ∧
      (ClassicalTrace.AtChart true ∧ ClassicalTrace.AtChart false) ∧
      Exchange.point ∧ Exchange.maa ∧ Exchange.holomorphic ∧ Exceptional D := by
  rw [Mixed18.iff_published, iff_bound D]

/-- Feed the exceptional-only condition directly to the mixed23_b170 route. -/
theorem target (D : Original.Bases)
    (s : Mixed18.SieveInfty) (v : ClassicalTrace.AtChart true)
    (r : Exchange.point) (m : Exchange.maa) (h : Exchange.holomorphic)
    (g : R7.GRH) (k : Exceptional D) :
    ∃ T : ℕ, ∀ N : ℕ, Even N → T ≤ N → LiLiu b170 N :=
  Journals.target (Mixed18.sieve s) v (Exchange.point_on r) (Exchange.maa_on m)
    (Exchange.hol_on h) g (gap k)

theorem target_p26 (D : Original.Bases)
    (s : Mixed18.SieveInfty) (v : ClassicalTrace.AtChart true)
    (r : Exchange.point) (m : Exchange.maa) (h : Exchange.holomorphic)
    (g : R7.GRH) (k : thetaMax D ≤ 7 / 64) :
    ∃ T : ℕ, ∀ N : ℕ, Even N → T ≤ N → LiLiu b170 N :=
  target D s v r m h g ((iff_p26 D).mpr k)

#print axioms Exceptional
#print axioms row_iff
#print axioms iff_rows
#print axioms iff_eigenvalues
#print axioms gap
#print axioms toBound
#print axioms ofBound
#print axioms iff_bound
#print axioms exists_iff_bound
#print axioms theta
#print axioms thetaMax
#print axioms theta_le_iff
#print axioms le_thetaMax
#print axioms iff_p26
#print axioms iff_published
#print axioms target
#print axioms target_p26

end Q18
end R19
end GoldbachBelowTwo.Hydra051.Independent
