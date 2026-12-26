import Route58.Base58
import Route52.J02a

/-! The reduction on zero pairs and its exact third-order correction. -/
set_option autoImplicit false
namespace Article169.BN02

private theorem same_tariff {x : List ℕ} (hx : x ≠ [0, 0]) :
    BE10.debitPair true x = Base58.tariff x := by
  unfold Base58.tariff
  split <;> first | contradiction | rfl | (unfold BE10.debitPair; split <;> grind)

/-- The two tables differ by one switching fee per occurrence of the zero pair. -/
theorem pair_sum (l : List (List ℕ)) :
    (l.map (BE10.debitPair true)).sum =
      (l.map Base58.tariff).sum + 53207547 * (l.count [0, 0] : ℤ) := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, ih]
    by_cases hx : x = [0, 0]
    · subst x
      rw [List.count_cons_self, show BE10.debitPair true [0, 0] = 106415096 by rfl,
        show Base58.tariff [0, 0] = 53207549 by rfl]
      omega
    · rw [same_tariff hx, List.count_cons]
      simp [hx, add_assoc]

/-- The excess third-order debit counts triples avoiding the first zero. -/
theorem point_eq (s : List ℕ) :
    180000000 - (s.map Duo55.fee).sum - ((s.sublistsLen 2).map Base58.tariff).sum -
      53207547 * ((s.count 0).choose 3 : ℤ) +
      53207547 * ((s.count 0 - 1).choose 3 : ℤ) =
        BE10.graded true s + BE10.extra s := by
  have hp : (s.sublistsLen 2).count [0, 0] = (s.count 0).choose 2 :=
    (Pattern.freq_eq s [0, 0]).symm.trans (J02a.freq_replicate s 0 2)
  rw [BE10.graded, BE10.extra, pair_sum, hp]
  by_cases h : 0 ∈ s
  · rw [ite_eq_left h]
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (List.count_pos_iff.mpr h).ne'
    rw [hn, Nat.succ_sub_one, Nat.choose_succ_succ n 2, Nat.choose_succ_succ n 1,
      Nat.choose_one_right]
    simp only [show Nat.succ 1 = 2 by rfl, show Nat.succ 2 = 3 by rfl]
    omega
  · rw [ite_eq_right h, List.count_eq_zero.mpr h]
    simp

/-- The corrected tariff is a pointwise lower bound for every label list. -/
theorem point (s : List ℕ) :
    180000000 - (s.map Duo55.fee).sum - ((s.sublistsLen 2).map Base58.tariff).sum -
      53207547 * (((s.count 0).choose 3 : ℕ) : ℤ) ≤ BE10.graded true s + BE10.extra s := by
  rw [← point_eq s]
  exact le_add_of_nonneg_right (by positivity)

end Article169.BN02
