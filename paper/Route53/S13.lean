import Route53.Core53

/-! Count matching sublists before identifying equal labels. -/

noncomputable section
set_option autoImplicit false
open scoped Classical
namespace Article169.S13
open Core53

private theorem freq_sublists (l k : List ℕ) :
    Pattern.freq l k = l.sublists.count k := by
  rw [(List.sublists_perm_sublists' l).count_eq]
  induction l generalizing k with
  | nil => cases k <;> simp [Pattern.freq]
  | cons x xs ih =>
    rw [List.sublists'_cons, List.count_append]
    cases k with
    | nil =>
      have h : [] ∉ xs.sublists'.map (List.cons x) := by simp
      rw [List.count_eq_zero_of_not_mem h, Nat.add_zero, ← ih]
      simp [Pattern.freq]
    | cons y ys =>
      rw [Pattern.freq, ih, ih]
      by_cases h : x = y
      · subst y
        rw [List.count_map_of_injective _ (List.cons x) (fun _ _ h => (List.cons.inj h).2)]
        simp
      · have hnot : y::ys ∉ xs.sublists'.map (List.cons x) := by simp [h]
        rw [List.count_eq_zero_of_not_mem hnot]
        simp [h]

private theorem labels_sublist (f : ℕ → ℕ) {l t : List ℕ} (hn : l.Nodup)
    (hs : (l.map f).Pairwise (· ≤ ·)) (ht : t.Sublist l) :
    t.map f = labels f t.toFinset := by
  have hp := (List.toFinset_toList (hn.sublist ht)).map f
  exact List.Perm.eq_of_pairwise (fun _ _ _ _ => le_antisymm)
    (hs.sublist (ht.map f)) (List.pairwise_insertionSort _ _)
    ((List.perm_insertionSort (· ≤ ·) _).trans hp).symm

/-- Every subset is obtained by filtering the original permutation. Equal
lengths then force the sublists to enumerate the powerset without repetition. -/
private theorem powerset_perm {l : List ℕ} {s : Finset ℕ} (hp : l.Perm s.toList) :
    s.powerset.toList.Perm (l.sublists.map List.toFinset) := by
  refine List.Subperm.perm_of_length_le (s.powerset.nodup_toList.subperm ?_) ?_
  · intro t ht
    have hts := Finset.mem_powerset.mp (Finset.mem_toList.mp ht)
    refine List.mem_map.mpr ⟨l.filter (fun a => decide (a ∈ t)),
      List.mem_sublists.mpr List.filter_sublist, ?_⟩
    ext a
    simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq, hp.mem_iff,
      Finset.mem_toList]
    exact ⟨And.right, fun h => ⟨hts h, h⟩⟩
  · simp only [List.length_map, List.length_sublists, hp.length_eq,
      Finset.length_toList, Finset.card_powerset, le_refl]

/-- The subsequence frequency counts subsets of the original elements,
including separate choices of elements carrying the same label. -/
theorem freq_match (f : ℕ → ℕ) (s : Finset ℕ) (k : List ℕ) :
    Pattern.freq (labels f s) k = matchCount f s k := by
  let l := s.toList.insertionSort (fun a b => f a ≤ f b)
  have hp : l.Perm s.toList := List.perm_insertionSort _ _
  have hn := hp.symm.nodup s.nodup_toList
  have hl : l.map f = labels f s :=
    List.map_insertionSort (fun a b => f a ≤ f b) (· ≤ ·) f s.toList (by intros; rfl)
  have hs : (l.map f).Pairwise (· ≤ ·) := by
    rw [hl]
    exact List.pairwise_insertionSort _ _
  have hc := s.powerset.nodup_toList.card_eq_countP (P := fun t => labels f t = k)
  rw [Finset.toList_toFinset] at hc
  rw [← hl, freq_sublists, List.sublists_map, List.count_eq_countP, List.countP_map,
    matchCount, hc, (powerset_perm hp).countP_eq, List.countP_map]
  refine List.countP_congr fun t ht => ?_
  simp only [Function.comp_apply, beq_iff_eq, decide_eq_true_eq,
    labels_sublist f hn hs (List.mem_sublists.mp ht)]

end Article169.S13
