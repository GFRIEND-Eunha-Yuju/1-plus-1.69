import HydraJournalRoot051
import Convert217
/-! Exact endpoint for the hybrid argument. No decimal is rounded, and the
    Dirichlet GRH premise is written out. All eight analytic premises of the
    checked parent are retained. The strict version is NOT a smaller exponent. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 150000
namespace GoldbachBelowTwo.Hydra051
open DirichletCharacter Audit217 BesselPort214.Ord.T17Paper
open GoldbachBelowTwo.Audit209.Budget (HeightDiagonals)

theorem exact_decimal051 : (1.69719243072854 : ℝ) =
    1 + ((69719243072854 : ℕ) : ℝ) / ((100000000000000 : ℕ) : ℝ) := by norm_num

/-- A single threshold, in the original LiLiu definition and a strictly
    ordered prime-factor statement. The real exponents are exact rationals. -/
theorem exact_journal051
    (grh : ∀ (n : ℕ) [NeZero n] (χ : DirichletCharacter ℂ n) (z : ℂ),
      0 < z.re → z.re < 1 → LFunction χ z = 0 → z.re = 1 / 2)
    (hp : Page152)
    (bm : ∀ e : ℝ, 0 < e → ∃ C : ℝ, ∀ z : ℕ, 0 < z → HeightDiagonals C e z)
    (ma : MaassExist) (ho : HoloExist) (tr : Kuznetsov151)
    (ks : tr.Rows150) (he : tr.One12) (s : tr.One153) :
    ∃ T : ℕ, ∀ N : ℕ, Even N → T ≤ N →
      LiLiu ((1.69719243072854 : ℝ) - 1) N ∧
      (∃ p : ℕ, Nat.Prime p ∧ p < N ∧ ((∃ q : ℕ, Nat.Prime q ∧ N = p + q) ∨
        ∃ r q : ℕ, Nat.Prime r ∧ Nat.Prime q ∧ r < q ∧ N = p + r*q ∧
          r^100000000000000 < q^69719243072854)) := by
  obtain ⟨T,hT⟩ := integer_journal051 (standard_iff_critical.mpr (exact_strip.mpr grh))
    hp bm ma ho tr ks he s
  refine ⟨T,fun N hN h => ?_⟩
  have hi : IntegerLiLiu 69719243072854 100000000000000 N := hT N hN h
  constructor
  · rw [exact_decimal051, add_sub_cancel_left]
    exact (integer_endpoint_rat 69719243072854 100000000000000 (by decide) N).mpr hi
  · exact (sharp_integer_iff 69719243072854 100000000000000 (by decide) N).mp hi

#check @exact_journal051
#print axioms exact_decimal051
#print axioms exact_journal051
end GoldbachBelowTwo.Hydra051
