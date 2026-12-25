import WitnessMove051

/-! Pascadi, Thm. 1.2, (1.4)–(1.5), at the right cusp. The numerical inequality is
an explicit input. The only other data needed are one complete basis and its exceptional
DI expansions per positive level. Neither a trace identity nor a second chart is needed. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

open GoldbachBelowTwo.V7Port.Spectral (sigmaCusp)
open Review207.Budget.Fold.Journal (Book Family PeterssonONB)
open Review207.Scalar216 (endpoint)
open Geo208.BookSieve.Grid212 (P26Theorem12 SeriesDI cusp_one series_of_right)

namespace GoldbachBelowTwo.Hydra051.WitnessMove

/-- The strict window tests every level: use ε = 7/16, N = 1/2 and the zero vector. -/
theorem exists_di_of_local12 (p : Local12) (q : ℕ) (hq : 1 ≤ q) :
    ∃ (D : Family) (r : ℕ → ℤ → ℂ), PeterssonONB q D ∧ SeriesDI q D r := by
  obtain ⟨_, _, _, _, H⟩ := p (7/16) (by norm_num)
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hbase : (q : ℝ) * (1/2) < endpoint q (1/2) := by
    unfold endpoint
    refine lt_of_lt_of_le ?_ ((le_max_left _ _).trans (le_max_right _ _))
    rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 1/2)]
    linarith
  have hs : ((q : ℝ) * (1/2)) ^ ((7/16 : ℝ)/2) < endpoint q (1/2) ^ (7/32 : ℝ) := by
    rw [show (7/16 : ℝ)/2 = 7/32 by norm_num]
    exact Real.rpow_lt_rpow (by positivity) hbase (by norm_num)
  obtain ⟨D, r, ho, hr, _⟩ := H q hq (1/2) le_rfl hs 0
  exact ⟨D, r, ho, hr⟩

/-- Given the printed inequality, existence alone is necessary and sufficient.
The witnesses can be chosen before the width and vector, without changing J or c. -/
theorem local12_iff_exists_di_of_p (h : P26Theorem12) :
    Local12 ↔ ∀ q : ℕ, 1 ≤ q → ∃ (D : Family) (r : ℕ → ℤ → ℂ),
      PeterssonONB q D ∧ SeriesDI q D r := by
  refine ⟨exists_di_of_local12, ?_⟩
  intro rows ε he
  obtain ⟨J, c, hJ, hc, H⟩ := h ε he
  refine ⟨J, c, hJ, hc, ?_⟩
  intro q hq
  obtain ⟨D, r, ho, hr⟩ := rows q hq
  intro N hN _ a
  have hE : 0 < endpoint q N := one_pos.trans_le (le_max_left _ _)
  exact ⟨D, r, ho, hr, H _ (mul_pos hc hE) N hN a q hq (cusp_one hq) D ho r hr le_rfl⟩

private theorem exists_di_of_right {q : ℕ} {B : Book} (G : Audit236.AtM B q (sigmaCusp q 1)) :
    ∃ (D : Family) (r : ℕ → ℤ → ℂ), PeterssonONB q D ∧ SeriesDI q D r :=
  ⟨_, _, G.basis.canonical.full_onb G.basis.full,
    series_of_right G.basis (fun i _ ↦ (G.read i).faithful)⟩

/-- Mill24 call site: use only the right frame from the zero trace test. -/
theorem local12_of_p_mill24 (t : Paired151) (h : P26Theorem12) : Local12 :=
  (local12_iff_exists_di_of_p h).mpr fun _ hq ↦ exists_di_of_right (t.both hq).right

/-- Alternative for the same root: the zero test in Local39 already supplies a right frame.
No trace input, holomorphic term, or numerical bound from Local39 is used. -/
theorem local12_of_p_local39 (p39 : Local39) (h : P26Theorem12) : Local12 := by
  apply (local12_iff_exists_di_of_p h).mpr
  obtain ⟨_, H⟩ := p39 1 one_pos
  intro q hq
  obtain ⟨_, G, _⟩ := (H q hq (sigmaCusp q 1) (Or.inr rfl) 1 le_rfl (1/2) le_rfl 0).1
  exact exists_di_of_right G

end GoldbachBelowTwo.Hydra051.WitnessMove
