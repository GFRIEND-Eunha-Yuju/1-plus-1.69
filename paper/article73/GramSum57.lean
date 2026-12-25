import JournalOrigin207
import JournalProjection207

/-! Finite Petersson energy on the very representatives supplied by `BasisAt.gram`. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
noncomputable section
open scoped UpperHalfPlane MatrixGroups ComplexConjugate
open Review207.Budget.Fold.Journal
namespace GoldbachBelowTwo.Hydra051.GramSum57

/-- The indices may lie in different eigenspaces, and the sum may be empty. -/
theorem gram_sum {q : ℕ} (B : Book) (hb : B.BasisAt q) (s : Finset ℕ) (b : ℕ → ℂ) :
    let u : ℍ → ℂ := fun w => ∑ i ∈ s, b i * B.form i w
    Nice u ∧ (∀ g ∈ CongruenceSubgroup.Gamma0 q, ∀ w : ℍ, u (g • w) = u w) ∧
      ∃ R, Reps q R ∧ (pairing R u u).re = ∑ i ∈ s, ‖b i‖ ^ 2 := by
  intro u
  have hf : ∀ i, Nice (B.form i) := fun i => nice (hb.cusp i)
  have hu : Nice u := Nice.combination hf b s
  have he : ∀ w : ℍ, u w = ∑ i ∈ s, b i * B.form i w := fun _ => rfl
  obtain ⟨R, hR, hgram⟩ := hb.gram
  refine ⟨hu, ?_, R, hR, ?_⟩
  · intro g hg w
    rw [he (g • w), he w]
    exact Finset.sum_congr rfl fun i _ => by rw [(hb.cusp i).invariant g hg w]
  · change ∀ i j, pairing R (B.form i) (B.form j) = if i = j then 1 else 0 at hgram
    have coeff (j : ℕ) (hj : j ∈ s) : pairing R u (B.form j) = b j := by
      rw [pairing_sum R hf (hf j) he]
      simp only [hgram, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', ite_eq_left hj]
    rw [pairing_sum R hf hu he, Complex.re_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [← pairing_conj R u (B.form i), coeff i hi, Complex.mul_conj,
      Complex.ofReal_re, Complex.normSq_eq_norm_sq]

#print axioms gram_sum
end GoldbachBelowTwo.Hydra051.GramSum57
