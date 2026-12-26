import Route56.Graded56

/-! The graded tariff is independent of the order of the two marks. -/
set_option autoImplicit false

namespace Article169.BF04
open Finset Graded56

private theorem swap (a b : ℕ) : tariff [a,b] = tariff [b,a] := by
  rcases a with _ | (_ | (_ | a)) <;> rcases b with _ | (_ | (_ | b)) <;> rfl

private theorem off_pair {s : List ℕ} (h : s.length ≠ 2) : tariff s = 0 := by
  unfold tariff
  split <;> simp_all

/-- Permuting the labels preserves the graded tariff, including ties. -/
theorem tariff_perm {s t : List ℕ} (h : s.Perm t) :
    Graded56.tariff s = Graded56.tariff t := by
  suffices ∀ l : List ℕ, tariff (l ++ s) = tariff (l ++ t) from this []
  induction h with
  | nil => exact fun _ => rfl
  | cons a _ ih =>
    intro l
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using ih (l ++ [a])
  | swap a b r =>
    intro l
    by_cases hl : l = [] ∧ r = []
    · obtain ⟨rfl,rfl⟩ := hl
      exact swap _ _
    · have hn : l.length ≠ 0 ∨ r.length ≠ 0 := by
        simpa only [ne_eq, List.length_eq_zero_iff, not_and_or] using hl
      rw [off_pair (by simp only [List.length_append, List.length_cons]; omega),
        off_pair (by simp only [List.length_append, List.length_cons]; omega)]
  | trans _ _ ih ik => exact fun l => (ih l).trans (ik l)

/-- The unordered pair of distinct primes has the tariff of either ordering. -/
theorem pair {N p q : ℕ} (h : p ≠ q) :
    Graded56.rate N {p,q} = (Graded56.tariff [Tables.level N p,Tables.level N q] : ℝ) / 10^7 := by
  have hp : ({p,q} : Finset ℕ).toList.Perm [p,q] := by
    refine (List.perm_ext_iff_of_nodup (nodup_toList _) (by simp [h])).mpr ?_
    intro x
    simp
  have hl : (Core53.labels (Tables.level N) {p,q}).Perm [Tables.level N p, Tables.level N q] :=
    (List.perm_insertionSort (· ≤ ·) _).trans (hp.map (Tables.level N))
  rw [Graded56.rate, tariff_perm hl]

end Article169.BF04
