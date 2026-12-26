import Route57.Anchor57

/-! Discrepancy of the ordered pairs anchored at label zero. -/
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace Article169.BM08
open Finset Sift Anchor57
variable {N i : ℕ}

/-- The only possible representatives are the two orientations of the same pair. -/
theorem fiber_card {t : Finset ℕ} (ht : t ∈ bag N i) :
    ((pairs N i).filter fun x => ({x.1,x.2} : Finset ℕ) = t).card ≤ 2 := by
  obtain ⟨⟨a,b⟩, _, rfl⟩ := mem_image.mp ht
  refine le_trans (card_le_card (t := {(a,b),(b,a)}) ?_) ((card_insert_le _ _).trans ?_)
  · rintro ⟨p,q⟩ h
    obtain ⟨hm, he⟩ := mem_filter.mp h
    have hn : p ≠ q := (mem_filter.mp hm).2
    change ({p,q} : Finset ℕ) = {a,b} at he
    have hp : p ∈ ({a,b} : Finset ℕ) := by rw [← he]; simp
    have hq : q ∈ ({a,b} : Finset ℕ) := by rw [← he]; simp
    simp only [mem_insert, mem_singleton, Prod.mk.injEq] at hp hq ⊢
    grind
  · simp

private theorem weighted (N i : ℕ) (w : Finset ℕ → ℝ) (hw : ∀ t, 0 ≤ w t) :
    (∑ x ∈ pairs N i, w {x.1,x.2}) ≤ 2 * ∑ t ∈ bag N i, w t := by
  let g (x : ℕ × ℕ) : Finset ℕ := {x.1,x.2}
  have hm : ∀ x ∈ pairs N i, g x ∈ bag N i := fun _ hx => mem_image_of_mem _ hx
  rw [← sum_fiberwise_of_maps_to hm, mul_sum]
  refine sum_le_sum fun t ht => ?_
  have hcard : (((pairs N i).filter (fun x => g x = t)).card : ℝ) ≤ 2 := by
    exact_mod_cast fiber_card ht
  calc
    _ = ∑ _x ∈ (pairs N i).filter (fun x => g x = t), w t :=
      sum_congr rfl fun x hx => congrArg w (mem_filter.mp hx).2
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hcard (hw t)

/-- Summing over ordered pairs charges each absolute error at most twice. -/
theorem fibers (N i : ℕ) :
    Anchor57.loss N i ≤ 2 * ∑ t ∈ Anchor57.bag N i, Anchor57.err N i t :=
  weighted N i (Anchor57.err N i) (fun _ => abs_nonneg _)

/-- A single eligible key costs at most six times the progression error. -/
theorem error (hn : threshold ≤ N) (he : Even N) {i : ℕ} (hi : i < 16)
    (hs : Anchor57.bag N i ⊆ Scheme53.eligible N [0,i])
    (hu : ∀ t ∈ Anchor57.bag N i, (Sift.modulus t : ℝ) *
      Kernel53.level N Sift.ordinary (Anchor57.levelD N i) ≤ (N : ℝ)^(0.499899 : ℝ)) :
    Anchor57.loss N i ≤ 6 * Charge55.totalErr N := by
  let j : Fin 16 := ⟨i, hi⟩
  have h : (∑ t ∈ bag N i, err N i t) ≤ (1 + 2) * Charge55.totalErr N :=
    BL17.marks_abs_sum (D := fun _ => levelD N j) hn hs hu true (by norm_num)
      (fun _ _ => BL04.beta hn he _)
  exact (fibers N i).trans ((mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 2)).trans_eq
    (by ring))

end Article169.BM08
