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
namespace R43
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
namespace Lemma14
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x

/-- Both terms of the reduced bracket are bounded by the same weighted main term. -/
theorem bhm_low {q n : ℕ} [NeZero q] {T ε : ℝ} (hn : 1 ≤ n) (hT : 1 ≤ T)
    (hε : 0 < ε) (z : ℝ) (hz : 1 ≤ z)
    (h : Real.sqrt (q.gcd n) * Real.sqrt n ≤ q * T^2 * z) :
    R28.Lemma44.reduced q n T ε ≤ 2 * (((q : ℝ) * T * n)^ε * T^2 * z) := by
  have hq : 1 ≤ (q : ℝ) := by exact_mod_cast (NeZero.pos q : 1 ≤ q)
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hp : 1 ≤ ((q : ℝ) * T * n)^ε :=
    Real.one_le_rpow
      (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hq hT) hn') hε.le
  have hp0 := zero_le_one.trans hp
  have hd : Real.sqrt (q.gcd n) * (Real.sqrt n / q) ≤ T^2 * z := by
    rw [← mul_div_assoc, div_le_iff₀ (zero_lt_one.trans_le hq), mul_comm (T^2 * z),
      ← mul_assoc]
    exact h
  rw [R28.Lemma44.reduced, mul_right_comm (q : ℝ) (n : ℝ) T, two_mul]
  apply add_le_add
  · exact (le_mul_of_one_le_left (sq_nonneg T) hp).trans
      (le_mul_of_one_le_right (mul_nonneg hp0 (sq_nonneg T)) hz)
  · simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hd hp0

/-- Squaring the size condition costs at most one factor of the level from the gcd. -/
theorem bhm_size {q n : ℕ} [NeZero q] {T z : ℝ} (hz : 0 ≤ z)
    (h : (n : ℝ) ≤ q * T^4 * z^2) :
    Real.sqrt (q.gcd n) * Real.sqrt n ≤ q * T^2 * z := by
  have hg : (q.gcd n : ℝ) ≤ q := by
    exact_mod_cast Nat.le_of_dvd (NeZero.pos q) (Nat.gcd_dvd_left q n)
  rw [← Real.sqrt_mul (Nat.cast_nonneg (q.gcd n))]
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  calc
    (q.gcd n : ℝ) * n ≤ (q : ℝ) * (q * T^4 * z^2) :=
      mul_le_mul hg h (Nat.cast_nonneg n) (Nat.cast_nonneg q)
    _ = ((q : ℝ) * T^2 * z)^2 := by ring

theorem bhm_size_one {q n : ℕ} [NeZero q] {T : ℝ} (h : (n : ℝ) ≤ q * T^4) :
    Real.sqrt (q.gcd n) * Real.sqrt n ≤ q * T^2 * (1 : ℝ) :=
  bhm_size zero_le_one (by simpa only [one_pow, mul_one] using h)

/-- The square of the weight absorbs the remaining exponent 7/16. -/
theorem bhm_size_weight {q n : ℕ} [NeZero q] {T : ℝ} (hn : 1 ≤ n)
    (h : (n : ℝ)^(9 / 16 : ℝ) ≤ q * T^4) :
    Real.sqrt (q.gcd n) * Real.sqrt n ≤ q * T^2 * (n : ℝ)^(2 * (7 / 64) : ℝ) := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n from hn)
  apply bhm_size (Real.rpow_nonneg hn'.le _)
  calc
    (n : ℝ) = (n : ℝ)^(9 / 16 : ℝ) * ((n : ℝ)^(2 * (7 / 64) : ℝ))^2 := by
      rw [sq, ← Real.rpow_add hn', ← Real.rpow_add hn']
      norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_right h (sq_nonneg _)

theorem bhm_size_weight_of_low {q n : ℕ} [NeZero q] {T : ℝ} (hn : 1 ≤ n)
    (h : (n : ℝ) ≤ q * T^4) :
    Real.sqrt (q.gcd n) * Real.sqrt n ≤ q * T^2 * (n : ℝ)^(2 * (7 / 64) : ℝ) :=
  bhm_size_weight hn ((Real.rpow_le_self_of_one_le (by exact_mod_cast hn) (by norm_num)).trans h)

theorem bhm_low_one {q n : ℕ} [NeZero q] {T ε : ℝ} (hn : 1 ≤ n) (hT : 1 ≤ T)
    (hε : 0 < ε) (h : (n : ℝ) ≤ q * T^4) :
    R28.Lemma44.reduced q n T ε ≤ 2 * (((q : ℝ) * T * n)^ε * T^2) := by
  simpa only [mul_one] using bhm_low hn hT hε 1 le_rfl (bhm_size_one h)

theorem bhm_low_weight {q n : ℕ} [NeZero q] {T ε : ℝ} (hn : 1 ≤ n) (hT : 1 ≤ T)
    (hε : 0 < ε) (h : (n : ℝ)^(9 / 16 : ℝ) ≤ q * T^4) :
    R28.Lemma44.reduced q n T ε ≤
      2 * (((q : ℝ) * T * n)^ε * T^2 * (n : ℝ)^(2 * (7 / 64) : ℝ)) :=
  bhm_low hn hT hε _ (Real.one_le_rpow (by exact_mod_cast hn) (by norm_num))
    (bhm_size_weight hn h)

#print axioms bhm_low
#print axioms bhm_size
#print axioms bhm_size_one
#print axioms bhm_size_weight
#print axioms bhm_size_weight_of_low
#print axioms bhm_low_one
#print axioms bhm_low_weight

end Lemma14
end R43
end GoldbachBelowTwo.Hydra051.Independent
