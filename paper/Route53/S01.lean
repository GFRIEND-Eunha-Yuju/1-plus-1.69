import Route53.Core53

/-! Subsequence multiplicities count subsets of the original labelled elements. -/

set_option autoImplicit false
open scoped Classical
namespace Article169.S01
open Core53 Finset

/-- A fresh element of minimum label may be placed first, even in a tie. -/
private theorem labels_insert (f : ℕ → ℕ) {x : ℕ} {s : Finset ℕ} (hx : x ∉ s)
    (hmin : ∀ y ∈ s, f x ≤ f y) :
    labels f (insert x s) = f x :: labels f s := by
  have hp : (insert x s).toList.Perm (x :: s.toList) := by
    refine (List.perm_ext_iff_of_nodup (nodup_toList _)
      (List.nodup_cons.mpr ⟨by simpa using hx, nodup_toList _⟩)).mpr ?_
    intro y
    simp
  have he : (labels f (insert x s)).Perm (f x :: labels f s) :=
    (List.perm_insertionSort (· ≤ ·) _).trans ((hp.map f).trans
      (List.Perm.cons _ (List.perm_insertionSort (· ≤ ·) _).symm))
  apply he.eq_of_pairwise' (List.pairwise_insertionSort (· ≤ ·) _)
  refine List.pairwise_cons.mpr ⟨?_, List.pairwise_insertionSort (· ≤ ·) _⟩
  intro y hy
  rw [labels, List.mem_insertionSort] at hy
  obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
  exact hmin z (mem_toList.mp hz)

private theorem matchCount_sum (f : ℕ → ℕ) (s : Finset ℕ) (k : List ℕ) :
    matchCount f s k = ∑ t ∈ s.powerset, if labels f t = k then 1 else 0 := by
  rw [← sum_filter]
  simp [matchCount]

/-- Split according to whether the chosen subset contains the minimum. -/
private theorem matchCount_insert (f : ℕ → ℕ) {x : ℕ} {s : Finset ℕ} (hx : x ∉ s)
    (hmin : ∀ y ∈ s, f x ≤ f y) (k : List ℕ) :
    matchCount f (insert x s) k = matchCount f s k +
      ∑ t ∈ s.powerset, if f x :: labels f t = k then 1 else 0 := by
  rw [matchCount_sum, sum_powerset_insert hx, matchCount_sum]
  refine congrArg (_ + ·) (sum_congr rfl fun t ht => ?_)
  have hsub := mem_powerset.mp ht
  rw [labels_insert f (notMem_mono hsub hx) (fun y h => hmin y (hsub h))]

/-- Every matching subsequence selects one subset of elements. Equal labels
retain their multiplicity because the subsets distinguish the elements. -/
theorem freq_match (f : ℕ → ℕ) (s : Finset ℕ) (k : List ℕ) :
    Pattern.freq (labels f s) k = matchCount f s k := by
  induction s using Finset.strongInductionOn generalizing k with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · rw [matchCount_sum, powerset_empty, sum_singleton]
      cases k <;> simp [labels, Pattern.freq]
    obtain ⟨x, hx, hmin⟩ := s.exists_min_image f hs
    have hm : ∀ y ∈ s.erase x, f x ≤ f y := fun y h => hmin y (mem_of_mem_erase h)
    have ht := ih (s.erase x) (erase_ssubset hx)
    rw [← insert_erase hx, labels_insert f (notMem_erase _ _) hm,
      matchCount_insert f (notMem_erase _ _) hm]
    cases k with
    | nil => simp [← ht, Pattern.freq]
    | cons y ys =>
      rw [Pattern.freq, ht, ht]
      by_cases h : f x = y
      · simp [h, matchCount_sum]
      · simp [h]

end Article169.S01
