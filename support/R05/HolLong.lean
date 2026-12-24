import HolShort
import B5Tail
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

variable {q : ℕ} [NeZero q]


namespace HolShort
open B5

/-- Only request the (2.15) estimate at dyadic heights beyond both the
single-coordinate large sieve and fixed-frequency ranges. -/
def Long215 (s : P39.Selected39) : Prop :=
  ∀ d : ℝ, 0 < d → ∃ C : ℝ, ∀ q : ℕ, ∀ hq : 0 < q, ∀ n : ℕ,
    let T : ℕ := 2^(n+1)
    ∀ m : ℕ, 2*q*T^2 < m → (q*T^2)^2 < (q.gcd m)*m →
      qMoment (basis s q hq) T m ≤ C * (m:ℝ)^d * (T:ℝ)^2

theorem reduce (s : P39.Selected39) (r : Transfer38.Printed27) (e : Long215 s) :
    B5.Tail215 s := by
  intro d hd
  obtain ⟨A,hA,ha⟩ := qmoment_fixed s r (d/2) (by positivity)
  obtain ⟨B,hb⟩ := e d hd
  refine ⟨max (2*A) B,?_⟩
  intro q hq n T m hm
  have ht : 1 ≤ T := Nat.succ_le_of_lt (by unfold T;positivity)
  have hqt : q*T ≤ m := by
    refine le_trans ?_ hm.le
    change q*T ≤ 2*q*T^2
    have hT : T ≤ T^2 := by rw [sq]; exact Nat.le_mul_of_pos_left _ ht
    exact Nat.mul_le_mul (by omega) hT
  have hp : 0 < m := (Nat.mul_pos hq ht).trans_le hqt
  rcases le_or_gt (q.gcd m * m) ((q*T^2)^2) with h|h
  · refine (ha q hq T ht m hp).trans ?_
    have v := pay hq ht hp hqt h hd
    refine (mul_le_mul_of_nonneg_left v hA).trans ?_
    rw [show A * (2 * (m:ℝ)^d * (T:ℝ)^2) = 2*A * (m:ℝ)^d * (T:ℝ)^2 by ring]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) (by positivity)
  · exact (hb q hq n m hm h).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) (by positivity))

theorem upper (s : P39.Selected39) (r : Transfer38.Printed27) (e : Long215 s) : Upper215 :=
  B5.upper_of_tail s (reduce s r e)

theorem iff_upper (s : P39.Selected39) (r : Transfer38.Printed27) :
    Long215 s ↔ Upper215 := by
  refine ⟨upper s r,?_⟩
  intro p d hd
  obtain ⟨C,z⟩ := (B5.tail_iff s).mpr p d hd
  exact ⟨C,fun q hq n m h _ => z q hq n m h⟩

#print axioms upper
#print axioms iff_upper
end HolShort
end GoldbachBelowTwo.Hydra051.Independent
