import One6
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
namespace R7
open R6 R6.Sources R6.Page Article4 Article5 FullTest

open GoldbachBelowTwo

theorem d14_grh_iff : Audit217.StandardGRH ↔
    ∀ (n : ℕ) [NeZero n] (χ : DirichletCharacter ℂ n) (z : ℂ),
      0 < z.re → z.re < 1 → DirichletCharacter.LFunction χ z = 0 → z.re = 1 / 2 :=
  Audit217.standard_iff_critical.trans Audit217.exact_strip

theorem d14_literal (N : ℕ) : LiLiu b170 N ↔
    ∃ p : ℕ, p.Prime ∧ p < N ∧ ((N - p).Prime ∨
      ∃ r q : ℕ, r.Prime ∧ q.Prime ∧ r ≤ q ∧ N - p = r*q ∧
        (r : ℝ) ≤ (q : ℝ)^((349999 : ℝ)/500000)) := Iff.rfl

theorem d14_even (T M : ℕ) : ∃ N : ℕ, Even N ∧ T ≤ N ∧ M < N :=
  ⟨(T+M+1)+(T+M+1), ⟨T+M+1,rfl⟩, by omega, by omega⟩

-- Generalize the power conversion from ExactRead051.lean:18–29 to both ratios.
theorem d14_power (r q a d : ℕ) (hd : 0 < d) :
    (r : ℝ) < (q : ℝ)^((a : ℝ)/(d : ℝ)) ↔ r^d < q^a := by
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have hq := Nat.cast_nonneg (α := ℝ) q
  rw [← Real.rpow_lt_rpow_iff (Nat.cast_nonneg r) (Real.rpow_nonneg hq _) hd',
      ← Real.rpow_mul hq, div_mul_cancel₀ _ hd'.ne', Real.rpow_natCast, Real.rpow_natCast,
      ← Nat.cast_pow, ← Nat.cast_pow, Nat.cast_lt]

theorem one_strict_real_d14 (u : Topa24) (v : R6.Page.One) (s : R6.Sources.DI)
    (pt : R6.Sources.Point) (m : R6.Sources.Maass) (h : R6.Sources.Hol)
    (g : Audit217.StandardGRH) (k : R6.Sources.Gap) :
    ∃ T : ℕ, ∀ N : ℕ, Even N → T ≤ N →
      ∃ p : ℕ, p.Prime ∧ p < N ∧ ((∃ q : ℕ, q.Prime ∧ N = p + q) ∨
        ∃ r q : ℕ, r.Prime ∧ q.Prime ∧ r < q ∧ N = p + r*q ∧
          (r : ℝ) < (q : ℝ)^((69719243072854 : ℝ)/100000000000000) ∧
          (r : ℝ) < (q : ℝ)^((349999 : ℝ)/500000)) := by
  obtain ⟨T, ok⟩ := R6.Page.one_strict u v s pt m h g k
  refine ⟨T, ?_⟩
  intro N he hN
  obtain ⟨p,hp,lt,w⟩ := ok N he hN
  refine ⟨p,hp,lt,?_⟩
  rcases w with sum | ⟨r,q,hr,hq,ord,eq,h₁,h₂⟩
  · exact Or.inl sum
  · refine Or.inr ⟨r,q,hr,hq,ord,eq,?_,?_⟩
    · simpa only [Nat.cast_ofNat] using
        (d14_power r q 69719243072854 100000000000000 (by decide)).mpr h₁
    · simpa only [Nat.cast_ofNat] using
        (d14_power r q 349999 500000 (by decide)).mpr h₂

example : (1.69719243072854 : ℝ) - 1 = 69719243072854/100000000000000 ∧
    (69719243072854 : ℝ)/100000000000000 < b170 ∧ b170 = 0.699998 ∧ b170 < 7/10 := by
  norm_num [b170]

#print LiLiu
#print FactorOK
#print b170
#print StrictPair.pairs
#print Audit217.StandardGRH
#print RiemannHypothesis
#print DirichletCharacter.gammaFactor
#print DirichletCharacter.IsPrimitive
#print DirichletCharacter.LFunction
#check @one_strict_real_d14
#print axioms R6.Page.one_b170
#print axioms R6.Page.one_strict
#print axioms d14_grh_iff
#print axioms d14_literal
#print axioms d14_even
#print axioms d14_power
#print axioms one_strict_real_d14
end R7
end GoldbachBelowTwo.Hydra051.Independent
