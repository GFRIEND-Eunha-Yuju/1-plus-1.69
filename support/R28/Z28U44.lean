import SeriesR28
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
namespace Lemma44
open SeriesR28 EKLimit

open Paper39 WitnessMove P39

/-- The bracket on p. 153, Lemma 2.7, before choosing the cusp and character. -/
def bracket (q n w q₀ : ℕ) (T ε : ℝ) : ℝ :=
  T^2 + ((q : ℝ) * n * T)^ε * Real.sqrt ((q.gcd n : ℝ) * q₀) *
    (w.gcd (q / w) : ℝ) * (Real.sqrt n / q)

/-- Trivial character and a coprime cusp denominator. The frequency gcd stays. -/
def reduced (q n : ℕ) (T ε : ℝ) : ℝ :=
  T^2 + ((q : ℝ) * n * T)^ε * Real.sqrt (q.gcd n) * (Real.sqrt n / q)

theorem bracket_coprime (q n w : ℕ) (T ε : ℝ) (hw : Nat.Coprime w (q / w)) :
    bracket q n w 1 T ε = reduced q n T ε := by
  simp only [bracket, reduced, hw.gcd_eq_one, Nat.cast_one, mul_one]

theorem cusp_gcd (q : ℕ) [NeZero q] : q.gcd (q / q) = 1 := by
  rw [Nat.div_self (NeZero.pos q), Nat.gcd_one_right]

/-- At infinity use the representative 1/q. This is exactly the bracket of Exchange.Third. -/
theorem rhs_infinity (q : ℕ) [NeZero q] (n : ℕ) (T ε : ℝ) :
    T^2 + ((q : ℝ) * n * T)^ε * Real.sqrt ((q.gcd n : ℝ) * 1) *
      (q.gcd (q / q) : ℝ) * (Real.sqrt n / q) = reduced q n T ε := by
  simpa only [bracket, Nat.cast_one] using bracket_coprime q n q T ε (cusp_gcd q)

/-- Positive frequency, weight zero, including the entire closed exceptional window. -/
def FirstInfinity (D : Original.Bases) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, 0 < M ∧
    ∀ (q : ℕ) [NeZero q] (T : ℝ), 1 ≤ T → ∀ n : ℕ, 1 ≤ n →
      (∑ j ∈ mc17 ((D.atQ q).S.base (D.atQ q).H).discrete T,
        (n : ℝ) * ‖(D.atQ q).S.F.rhoW j 1 n‖^2 /
          (Complex.cosh (Real.pi * (D.atQ q).S.t j)).re) ≤ M * reduced q n T ε

/-- The independent holomorphic family keeps the p. 150 normalization. -/
def ThirdInfinity (A : R18.Exchange.Forms) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ H : ℝ, 0 < H ∧
    ∀ (q : ℕ) [NeZero q] (T : ℝ), 1 ≤ T → ∀ n : ℕ, 1 ≤ n →
      R18.Exchange.topa (A.H q) T n ≤ H * reduced q n T ε

theorem first_iff (D : Original.Bases) : G14.First D ↔ FirstInfinity D := by
  constructor
  · intro h ε hε
    obtain ⟨M, hM, b⟩ := h ε hε
    refine ⟨M, hM, ?_⟩
    intro q _ T hT n hn
    have h' := b q T hT n hn
    dsimp only at h'
    rw [G14.first_sum D q T n hT hn, rhs_infinity] at h'
    exact h'
  · intro h ε hε
    obtain ⟨M, hM, b⟩ := h ε hε
    refine ⟨M, hM, ?_⟩
    intro q _ T hT n hn
    dsimp only
    rw [G14.first_sum D q T n hT hn, rhs_infinity]
    exact b q T hT n hn

theorem third_iff (A : R18.Exchange.Forms) :
    R18.Exchange.Third A ↔ ThirdInfinity A := by
  simp only [R18.Exchange.Third, ThirdInfinity, rhs_infinity]

/-- The two analytic inputs remain separate. Neither estimate is proved by cusp arithmetic. -/
theorem point_iff_infinity :
    R18.Exchange.point ↔
      (∃ D : Original.Bases, FirstInfinity D) ∧ (∃ A : R18.Exchange.Forms, ThirdInfinity A) := by
  exact and_congr (exists_congr first_iff) (exists_congr third_iff)

theorem point_of_infinity {D : Original.Bases} {A : R18.Exchange.Forms}
    (hm : FirstInfinity D) (hh : ThirdInfinity A) : R18.Exchange.point :=
  point_iff_infinity.mpr ⟨⟨D, hm⟩, ⟨A, hh⟩⟩

#print axioms bracket_coprime
#print axioms cusp_gcd
#print axioms rhs_infinity
#print axioms first_iff
#print axioms third_iff
#print axioms point_iff_infinity
#print axioms point_of_infinity

end Lemma44
end R28
end GoldbachBelowTwo.Hydra051.Independent
