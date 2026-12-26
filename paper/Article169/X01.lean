import Article169.Weight

/-! Enumeration of nondecreasing mark lists under a strict cost bound. -/

namespace Article169.X01

/-- Recurse on length with a variable budget and lower endpoint.
Test the cheapest possible completion before evaluating the tail. -/
def enum (pr : ℕ → ℕ) (n limit lo : ℕ) : List (List ℕ) :=
  Nat.rec (motive := fun _ => ℕ → ℕ → List (List ℕ))
    (fun _ _ => [[]])
    (fun k next budget first =>
      (List.range' first (25 - first)).flatMap fun i =>
        let c := pr i
        if (k + 1) * c < budget then
          (next (budget - c) i).map (List.cons i)
        else [])
    n limit lo

theorem enum_zero (pr : ℕ → ℕ) (limit lo : ℕ) :
    enum pr 0 limit lo = [[]] := rfl

theorem enum_succ (pr : ℕ → ℕ) (n limit lo : ℕ) :
    enum pr (n + 1) limit lo =
      (List.range' lo (25 - lo)).flatMap fun i =>
        if (n + 1) * pr i < limit then
          (enum pr n (limit - pr i) i).map (List.cons i)
        else [] := rfl

/-- Monotone costs make the pruning test necessary for every admissible list. -/
theorem mem_enum {pr : ℕ → ℕ} {n limit lo : ℕ} {xs : List ℕ}
    (hs : xs.Pairwise (· ≤ ·)) (hlen : xs.length = n)
    (hb : ∀ i ∈ xs, lo ≤ i ∧ i < 25) (hcost : (xs.map pr).sum < limit)
    (hmono : ∀ i j : ℕ, i ≤ j → j < 25 → pr i ≤ pr j) :
    xs ∈ enum pr n limit lo := by
  subst n
  induction xs generalizing limit lo with
  | nil => exact List.mem_cons_self
  | cons i xs ih =>
    obtain ⟨hle, hsorted⟩ := List.pairwise_cons.mp hs
    have hi := hb i List.mem_cons_self
    have hmin : ∀ c ∈ (i :: xs).map pr, pr i ≤ c := by
      intro c hc
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hc
      apply hmono i j _ (hb j hj).2
      rcases List.mem_cons.mp hj with rfl | hj
      · exact le_rfl
      · exact hle j hj
    have hcut := (List.length_nsmul_le_sum _ _ hmin).trans_lt hcost
    rw [smul_eq_mul, List.length_map, List.length_cons] at hcut
    rw [List.length_cons, enum_succ]
    refine List.mem_flatMap.mpr ⟨i, ?_, ?_⟩
    · rw [List.mem_range'_1]
      omega
    · rw [ite_eq_left hcut]
      refine List.mem_map.mpr ⟨xs, ih hsorted ?_ ?_, rfl⟩
      · exact fun j hj => ⟨hle j hj, (hb j (List.mem_cons_of_mem _ hj)).2⟩
      · rw [List.map_cons, List.sum_cons] at hcost
        omega

end Article169.X01
