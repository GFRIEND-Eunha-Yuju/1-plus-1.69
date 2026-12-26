import Route58.Base58

/-! Uniform bounds and symmetry for the revised pair tariff. -/
set_option autoImplicit false

namespace Article169.BN04
open Finset Base58

theorem bounds (x : List ℕ) : 0 ≤ tariff x ∧ tariff x ≤ 110000000 := by
  unfold tariff
  split <;> norm_num

theorem rate_bounds (N : ℕ) (t : Finset ℕ) : 0 ≤ rate N t ∧ rate N t ≤ 11 := by
  have h := bounds (Core53.labels (Tables.level N) t)
  have h0 : (0:ℝ) ≤ tariff (Core53.labels (Tables.level N) t) := by exact_mod_cast h.1
  have h1 : (tariff (Core53.labels (Tables.level N) t) : ℝ) ≤ 110000000 := by exact_mod_cast h.2
  unfold rate
  constructor <;> linarith only [h0,h1]

private theorem swap (a b : ℕ) : tariff [a,b] = tariff [b,a] := by
  rcases a with _ | (_ | (_ | a)) <;> rcases b with _ | (_ | (_ | b)) <;> rfl

private theorem off_pair {s : List ℕ} (h : s.length ≠ 2) : tariff s = 0 := by
  unfold tariff
  split <;> simp_all

/-- Permuting the labels preserves the graded tariff, including ties. -/
private theorem tariff_perm {s t : List ℕ} (h : s.Perm t) :
    tariff s = tariff t := by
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
    rate N {p,q} = (tariff [Tables.level N p,Tables.level N q] : ℝ) / 10^7 := by
  have hp : ({p,q} : Finset ℕ).toList.Perm [p,q] := by
    refine (List.perm_ext_iff_of_nodup (nodup_toList _) (by simp [h])).mpr ?_
    intro x
    simp
  have hl : (Core53.labels (Tables.level N) {p,q}).Perm [Tables.level N p, Tables.level N q] :=
    (List.perm_insertionSort (· ≤ ·) _).trans (hp.map (Tables.level N))
  rw [rate, tariff_perm hl]

end Article169.BN04
