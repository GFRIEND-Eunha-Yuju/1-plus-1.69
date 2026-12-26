import Route56.Graded56

/-! Weighted pairs of distinct prime divisors, counted before equal labels are identified. -/
set_option autoImplicit false
open scoped Classical
namespace Article169.BF19
open Finset Sift Tables Thin Duo55 Graded56

variable {N p : ℕ}

private theorem map_subwords (l : List ℕ) (f : ℕ → ℕ) (k : ℕ) :
    (l.map f).sublistsLen k = (l.sublistsLen k).map (List.map f) := by
  induction l generalizing k with
  | nil => cases k <;> simp
  | cons a l ih =>
    cases k with
    | zero => simp
    | succ k =>
      simp only [List.map_cons, List.sublistsLen_succ_cons, ih, List.map_append,
        List.map_map, Function.comp_def]

/-- Sorting the distinct elements by label first gives the same list of
labelled choices, up to permutation, as sorting each subset separately. -/
theorem labels_sublistsLen (f : ℕ → ℕ) (s : Finset ℕ) (k : ℕ) :
    ((s.powersetCard k).toList.map (Core53.labels f)).Perm
      ((Core53.labels f s).sublistsLen k) := by
  let l := s.toList.insertionSort (fun a b => f a ≤ f b)
  have hp : l.Perm s.toList := List.perm_insertionSort _ _
  have hn := hp.symm.nodup s.nodup_toList
  have hl : l.map f = Core53.labels f s :=
    List.map_insertionSort (fun a b => f a ≤ f b) (· ≤ ·) f s.toList (by intros; rfl)
  have hs : (l.map f).Pairwise (· ≤ ·) := by
    rw [hl]
    exact List.pairwise_insertionSort _ _
  have he : (s.powersetCard k).toList.Perm ((l.sublistsLen k).map List.toFinset) := by
    refine List.Subperm.perm_of_length_le ((s.powersetCard k).nodup_toList.subperm ?_) ?_
    · intro t ht
      obtain ⟨hts,htk⟩ := mem_powersetCard.mp (mem_toList.mp ht)
      let u := l.filter fun a => decide (a ∈ t)
      have hu : u.Sublist l := List.filter_sublist
      have ht' : u.toFinset = t := by
        ext a
        simp only [u, List.mem_toFinset, List.mem_filter, decide_eq_true_eq, hp.mem_iff,
          mem_toList]
        exact ⟨And.right, fun h => ⟨hts h, h⟩⟩
      refine List.mem_map.mpr ⟨u,List.mem_sublistsLen.mpr ⟨hu,?_⟩,ht'⟩
      rw [← List.toFinset_card_of_nodup (hn.sublist hu), ht', htk]
    · simp only [List.length_map, List.length_sublistsLen, hp.length_eq, length_toList,
        card_powersetCard, le_refl]
  rw [← hl, map_subwords]
  refine (he.map (Core53.labels f)).trans ?_
  rw [List.map_map]
  apply List.Perm.of_eq
  apply List.map_congr_left
  intro t ht
  have hu := (List.mem_sublistsLen.mp ht).1
  exact List.Perm.eq_of_pairwise (fun _ _ _ _ => le_antisymm)
    (List.pairwise_insertionSort _ _) (hs.sublist (hu.map f))
    ((List.perm_insertionSort (· ≤ ·) _).trans ((List.toFinset_toList (hn.sublist hu)).map f))

/-- The early marks of a survivor come from its distinct early prime divisors. -/
theorem marks_eq (hn : threshold ≤ N) (hp : p ∈ V20.survivors N) :
    (V20.low N (N-p)).filter (· < 3) =
      Core53.labels (level N) ((early N).filter fun q => q ∣ N-p) := by
  obtain ⟨hpool,hr⟩ := mem_filter.mp hp
  have hs : (V20.low N (N-p)).Pairwise (· ≤ ·) :=
    (List.pairwise_insertionSort (· ≤ ·) _).sublist List.filter_sublist
  have h := (F09.low_perm hn hr).filter (· < 3)
  rw [List.filter_map] at h
  refine List.Perm.eq_of_pairwise' (hs.sublist List.filter_sublist)
    (List.pairwise_insertionSort _ _) ?_
  refine (h.trans (List.Perm.map _ ?_)).trans (List.perm_insertionSort (· ≤ ·) _).symm
  apply (List.perm_ext_iff_of_nodup ((nodup_toList _).filter _) (nodup_toList _)).mpr
  intro q
  simp only [List.mem_filter, mem_toList, early, G19.late, F11.eligible, mem_filter,
    Function.comp_apply, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨hf,hl⟩,hi⟩
    obtain ⟨hq,hd,_⟩ := Nat.mem_primeFactors.mp hf
    exact ⟨⟨⟨hl,F11.not_dvd_of_hit hpool hq hd⟩,hi⟩,hd⟩
  · rintro ⟨⟨⟨hl,_⟩,hi⟩,hd⟩
    exact ⟨⟨Nat.mem_primeFactors.mpr ⟨(F18.mem_late.mp hl).1,hd,
      (zero_lt_one.trans hr.1).ne'⟩,hl⟩,hi⟩

/-- Any price supported on the first three labels can be summed on actual
dividing pairs, with multiplicities retained for repeated labels. -/
theorem mark_sum (hn : threshold ≤ N) (hp : p ∈ V20.survivors N)
    (w : List ℕ → ℤ) (hw : ∀ x, (if x.all (· < 3) then w x else 0) = w x) :
    (∑ t ∈ (duo N).filter (fun t => modulus t ∣ N-p), w (Core53.labels (level N) t)) =
      (((V20.low N (N-p)).sublistsLen 2).map w).sum := by
  have hf := BD02.sum_all_sublistsLen (V20.low N (N-p)) (· < 3) 2 w
  simp only [hw] at hf
  rw [BD03.duo_divisors, hf, marks_eq hn hp]
  have h := ((labels_sublistsLen (level N) ((early N).filter fun q => q ∣ N-p) 2).map w).sum_eq
  simpa only [List.map_map, Function.comp_def, sum_map_toList] using h

/-- Transpose the weighted progression counts exactly in integer tariff units. -/
theorem trans (hn : threshold ≤ N) :
    Graded56.weighted N = ∑ p ∈ V20.survivors N,
      (((((V20.low N (N-p)).sublistsLen 2).map Graded56.tariff).sum : ℤ) : ℝ) / 10^7 := by
  unfold Graded56.weighted
  simp only [← Prime55.count_eq, S14.count, ← sum_boole, mul_sum, mul_ite, mul_one, mul_zero]
  rw [sum_comm]
  refine sum_congr rfl fun p hp => ?_
  rw [← sum_filter]
  unfold Graded56.rate
  rw [← sum_div, ← Int.cast_sum, mark_sum hn hp tariff]
  intro x
  by_cases h : x.all (· < 3) = true
  · exact ite_eq_left h
  rw [ite_eq_right h]
  unfold tariff
  split <;> simp_all

end Article169.BF19
