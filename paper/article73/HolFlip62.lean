import EndForum41
import CoverS200

/-! Transport of the actual Petersson frames by independent row signs. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
noncomputable section
open scoped UpperHalfPlane MatrixGroups ComplexConjugate Classical
open MeasureTheory GoldbachBelowTwo.V7Port.Spectral
open Review207.Budget.Fold.Journal Review207.Budget.Fold.Journal.Book
open Z216.Fold.Print.T17 Review200.PrintedRaw Geo208.BookSieve Audit236
open UpperHalfPlane (petersson)
namespace GoldbachBelowTwo.Hydra051.HolFlip62

/-- Row signs preserve the actual cusp space, its span and the Petersson Gram matrix. -/
theorem frame_sign {μ : Measure ℍ} {q k d : ℕ} {f g : Fin d → ℍ → ℂ}
    (h : Audit236.Frame μ q k f)
    (hs : ∀ i, ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧ g i = ε • f i) :
    Audit236.Frame μ q k g := by
  choose a ha he using hs
  have sign (i) : g i = f i ∨ g i = -f i := by
    rcases ha i with e | e <;> simp [he i, e]
  refine ⟨?_, ?_, ?_⟩
  · intro i
    rcases sign i with e | e
    · rw [e]; exact h.cusp i
    · obtain ⟨F, hF⟩ := h.cusp i
      rw [e, ← hF]
      exact ⟨-F, rfl⟩
  · intro u hu
    have inc : Submodule.span ℂ (Set.range f) ≤ Submodule.span ℂ (Set.range g) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      have hi : g i ∈ Submodule.span ℂ (Set.range g) := Submodule.subset_span ⟨i, rfl⟩
      rcases sign i with e | e <;> rw [e] at hi
      · exact hi
      · have hn := (Submodule.span ℂ (Set.range g)).neg_mem hi
        rw [neg_neg] at hn
        exact hn
    exact inc (h.span u hu)
  · intro i j
    have hh (w : ℍ) : petersson k (g i) (g j) w =
        (conj (a i) * a j) * petersson k (f i) (f j) w := by
      simp only [he, petersson, Pi.smul_apply, smul_eq_mul, map_mul]
      ring
    simp_rw [hh]
    rw [integral_const_mul, h.gram]
    by_cases hij : i = j
    · subst j
      rcases ha i with e | e <;> simp [e]
    · simp [hij]

/-- The inverse-Fricke slash on every row, with definitionally unchanged dimensions. -/
def flip {q : ℕ} (hq : 0 < q) (K : HolData) : HolData where
  dim := K.dim
  form k i := slashH ((fricke q hq)⁻¹) k (K.form k i)

/-- Only the weights used by `Petersson` need a sign. -/
theorem petersson_flip {q : ℕ} {K : HolData} (hq : 0 < q)
    (pe : Petersson (areaAt q) q K)
    (hs : ∀ (k : Weights false) (i : Fin (K.dim k.val)), ∃ ε : ℂ,
      (ε = 1 ∨ ε = -1) ∧
      slashH ((fricke q hq)⁻¹) k.val (K.form k.val i) = ε • K.form k.val i) :
    Petersson (areaAt q) q (flip hq K) := by
  intro k
  exact frame_sign (pe k) (hs k)

end GoldbachBelowTwo.Hydra051.HolFlip62
