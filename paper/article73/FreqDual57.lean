import JournalBookMeasure207
import DualBand57

/-! R57 §3. Transpose the finite right-chart frequency estimate, keeping the
common real factor inside each row. No sign or nonemptiness assumption on
`dyadic N` or the exceptional set is needed. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

open Finset GoldbachBelowTwo.V7Port.Spectral
open Review207.Budget.Fold.Journal (Book)
open Review207.Scalar216 (theta)
namespace GoldbachBelowTwo.Hydra051.FreqDual57

/-- Frequency Cauchy for the bilinear pairing in `Book.signedLine`. -/
theorem freq_cauchy (N : ℝ) (a v : ℕ → ℂ) :
    ‖∑ n ∈ dyadic N, a n * v n‖ ^ 2 ≤ l2sq N a * ∑ n ∈ dyadic N, ‖v n‖ ^ 2 := by
  have ht := norm_sum_le (dyadic N) (fun n ↦ a n * v n)
  simp only [norm_mul] at ht
  exact (pow_le_pow_left₀ (norm_nonneg _) ht 2).trans
    (sum_mul_sq_le_sq_mul_sq (dyadic N) (fun n ↦ ‖a n‖) (fun n ↦ ‖v n‖))

/-- A contraction from the exceptional rows to the positive frequencies yields
`Book.mass` on the same book, chart, and band, with cost exactly `1 / c^2`. -/
theorem mass_le {B : Book} {q : ℕ} {N X c : ℝ} {H : ℕ → ℝ}
    (hb : B.BasisAt q) (hc : 0 < c) (hX : 1 ≤ X)
    (hH : ∀ i ∈ (B.fullList hb.discrete).E, c * X ^ (theta (B.ev i)) ≤ H i)
    (h : ∀ b : ℕ → ℂ,
      ∑ n ∈ dyadic N, ‖∑ i ∈ (B.fullList hb.discrete).E,
        b i * (H i : ℂ) * B.rho i (sigmaCusp q 1) (n : ℤ)‖ ^ 2 ≤
          ∑ i ∈ (B.fullList hb.discrete).E, ‖b i‖ ^ 2) :
    ∀ a : ℕ → ℂ, B.mass hb.discrete q false X N a ≤ (1 / c ^ 2) * l2sq N a := by
  intro a
  let E := (B.fullList hb.discrete).E
  let R := B.signedLine q false N a
  let L := fun i ↦ (H i : ℂ) * R i
  have ha : 0 ≤ l2sq N a := sum_nonneg fun _ _ ↦ sq_nonneg _
  have hCS : ∀ b : ℕ → ℂ, ‖∑ i ∈ E, b i * L i‖ ^ 2 ≤ l2sq N a * (∑ i ∈ E, ‖b i‖ ^ 2) := by
    intro b
    let v := fun n : ℕ ↦ ∑ i ∈ E, b i * (H i : ℂ) * B.rho i (sigmaCusp q 1) (n : ℤ)
    have hpair : ∑ i ∈ E, b i * L i = ∑ n ∈ dyadic N, a n * v n := by
      change (∑ i ∈ E, b i * ((H i : ℂ) *
        ∑ n ∈ dyadic N, a n * B.rho i (sigmaCusp q 1) (n : ℤ))) = _
      simp only [v, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun n _ ↦ sum_congr rfl fun i _ ↦ ?_
      ac_rfl
    rw [hpair]
    exact (freq_cauchy N a v).trans (mul_le_mul_of_nonneg_left (h b) ha)
  have hL : ∀ i ∈ E, L i = (H i : ℂ) * R i := fun _ _ ↦ rfl
  rw [one_div, inv_mul_eq_div]
  exact (DualBand57.weighted_iff (θ := fun i ↦ theta (B.ev i)) hL hH hc hX hCS).mpr ha

#print axioms freq_cauchy
#print axioms mass_le
end GoldbachBelowTwo.Hydra051.FreqDual57
