import L13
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
namespace R15
open R14
open R13
open R12
open R9 R10 R11
open R7 R7.Published
open R6 R6.Sources R6.Page Article4 Article5 FullTest

namespace Ranges
open GoldbachBelowTwo.External.Zhu.A10.CuspPair
open GoldbachBelowTwo.Spectral.R1
open Reverse64.Phase
open WitnessMove Paper39 P39
variable {q n N : ℕ} [NeZero q] {ε : ℝ}

def M (D : Original.Bases) (q : ℕ) [NeZero q] (N n : ℕ) : ℝ :=
  ∑ i ∈ mc17 ((D.atQ q).S.base (D.atQ q).H).discrete N, (n:ℝ) *
    ‖(D.atQ q).S.F.rhoW i 1 n‖^2 / (Complex.cosh (Real.pi * (D.atQ q).S.t i)).re

def H (D : Original.Bases) (q : ℕ) [NeZero q] (N n : ℕ) : ℝ :=
  ∑ i ∈ hc17 (table (D.atQ q).S.F (D.atQ q).H) N, ((i.1.val-1).factorial : ℝ) *
    ‖PowerSeries.coeff n (UpperHalfPlane.qExpansion 1 ((D.atQ q).H.form i.1.val i.2)) /
      holoScale i.1.val n‖^2 * n

def T (q N n : ℕ) (ε : ℝ) := B3.majorant q n N ε
def BM (q N n : ℕ) (ε : ℝ) := ((q:ℝ)*N*n)^ε * (N:ℝ)^2 * (n:ℝ)^(2*(7/64):ℝ)
def BH (q N n : ℕ) (ε : ℝ) := ((q:ℝ)*N*n)^ε * (N:ℝ)^2
def p (q N : ℕ) : ℝ := (N:ℝ)^2*q
def m (q n : ℕ) : ℝ := Real.sqrt (q.gcd n) * (n:ℝ)^(9/32:ℝ)
def h (q n : ℕ) : ℝ := Real.sqrt (q.gcd n) * Real.sqrt n
def high (q N n : ℕ) (ε : ℝ) : Prop := (n:ℝ)^(1+ε) ≤ p q N

theorem base_nonneg (q N n : ℕ) (ε : ℝ) :
    0 ≤ T q N n ε ∧ 0 ≤ BM q N n ε ∧ 0 ≤ BH q N n ε := by
  unfold T B3.majorant BM BH
  exact ⟨by positivity,by positivity,by positivity⟩

theorem tower (q N n : ℕ) (ε : ℝ) :
    (N:ℝ)^2 ≤ T q N n ε := le_add_of_nonneg_right (by positivity)

theorem hol_zero (D : Original.Bases) (q : ℕ) [NeZero q] (n : ℕ) :
    H D q 1 n = 0 := by
  simpa only [H,Nat.cast_one] using L13.hc17_sum_one (D.atQ q).H (D.atQ q).S.F n

theorem hol_scale (D : Original.Bases) (hn : 0 < n) :
    B5.qMoment (D.atQ q).H N n = 4*Real.pi * H D q N n :=
  L13.qMoment_eq_four_pi_mul_hc17 (D.atQ q).H (D.atQ q).S.F N n hn

def Midpoint (D : Original.Bases) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧
    ∀ (q : ℕ) [NeZero q] (N : ℕ), 1 ≤ N → ∀ n : ℕ, 0 < n → ¬ high q N n ε →
      (m q n ≤ p q N → M D q N n ≤ A * T q N n ε) ∧
      (2 ≤ N → h q n ≤ p q N → H D q N n ≤ B * T q N n ε)

def SmallM (D : Original.Bases) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ A : ℝ, 0 ≤ A ∧ ∀ (q : ℕ) [NeZero q] (N : ℕ), 1 ≤ N →
    ∀ n : ℕ, 0 < n → p q N < m q n → M D q N n ≤ A * BM q N n ε

def SmallH (D : Original.Bases) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ A : ℝ, 0 ≤ A ∧ ∀ (q : ℕ) [NeZero q] (N : ℕ), 2 ≤ N →
    ∀ n : ℕ, 0 < n → p q N < h q n → H D q N n ≤ A * BH q N n ε

theorem cut_mid (D : Original.Bases) (r : G14.First D ∧ G14.Third D) : Midpoint D := by
  intro ε he
  obtain ⟨A,B,e⟩ := (G14.point_iff D).mp r ε he
  refine ⟨|A|,|B|,abs_nonneg _,abs_nonneg _,?_⟩
  intro q _ N hN n hn _
  have a := (base_nonneg q N n ε).1
  obtain ⟨x,y⟩ := e q N hN n hn
  exact ⟨fun _ => x.trans (mul_le_mul_of_nonneg_right (le_abs_self A) a),
    fun _ _ => y.trans (mul_le_mul_of_nonneg_right (le_abs_self B) a)⟩

theorem cut_m (D : Original.Bases) (r : G15.BHM215 D) : SmallM D := by
  intro ε he
  obtain ⟨A,e⟩ := (G15.bhm215_iff D).mp r ε he
  refine ⟨|A|,abs_nonneg _,?_⟩
  intro q _ N hN n hn _
  have x := e q N (by exact_mod_cast hN) n hn
  simp only [mul_assoc] at x
  exact x.trans (by simpa only [BM,mul_assoc] using
    mul_le_mul_of_nonneg_right (le_abs_self A) (base_nonneg q N n ε).2.1)

theorem cut_h (D : Original.Bases) (r : G16.Hol D) : SmallH D := by
  intro ε he
  obtain ⟨A,e⟩ := (G16.hol_iff D).mp r ε he
  refine ⟨|A| / (4*Real.pi),by positivity,?_⟩
  intro q _ N hN n hn _
  have x := e q (NeZero.pos q) N hN n hn
  change B5.qMoment (D.atQ q).H N n ≤ _ at x
  rw [hol_scale D hn,mul_assoc A] at x
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : 0 < 4*Real.pi),mul_comm]
  exact x.trans (mul_le_mul_of_nonneg_right (le_abs_self A) (base_nonneg q N n ε).2.2)

#print axioms cut_mid
#print axioms cut_m
#print axioms cut_h
end Ranges
end R15
end GoldbachBelowTwo.Hydra051.Independent
