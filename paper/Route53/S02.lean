import Route53.Core53
import Route52.J19a

/-! Sorted labels of the distinct prime factors below level sixteen. -/
namespace Article169.S02
open Core53 Tables

private theorem labels_eq {s : Finset ℕ} {f : ℕ → ℕ} {t : List ℕ}
    (h : t.Perm (s.toList.map f)) (hs : t.Pairwise (· ≤ ·)) :
    labels f s = t := by
  have hp := List.perm_insertionSort (· ≤ ·) (s.toList.map f)
  exact (hp.trans h.symm).eq_of_pairwise' (List.pairwise_insertionSort _ _) hs

/-- Filtering distinct primes before sorting preserves every occurrence of a low mark. -/
theorem labels_low (N m : ℕ) :
    labels (level N) (low N m.primeFactors) = (marks N m).filter (· < 16) := by
  have hs : (marks N m).Pairwise (· ≤ ·) := List.pairwise_insertionSort _ _
  refine labels_eq ?_ (hs.sublist List.filter_sublist)
  have h := (List.perm_insertionSort (· ≤ ·)
    (m.primeFactorsList.dedup.map (level N))).filter (· < 16)
  rw [List.filter_map] at h
  refine h.trans (List.Perm.map _ ?_)
  apply (List.perm_ext_iff_of_nodup ((List.nodup_dedup _).filter _) (Finset.nodup_toList _)).mpr
  intro p
  simp only [List.mem_filter, List.mem_dedup, Function.comp_apply, decide_eq_true_eq,
    ← Nat.mem_primeFactors_iff_mem_primeFactorsList, Finset.mem_toList, low, Finset.mem_filter]

/-- Coarsening the low marks preserves their order, including ties. -/
theorem labels_coarse (N m : ℕ) :
    labels (fun p => coarse (level N p)) (low N m.primeFactors) =
      ((marks N m).filter (· < 16)).map coarse := by
  have hs : (marks N m).Pairwise (· ≤ ·) := List.pairwise_insertionSort _ _
  refine labels_eq ?_ (J19a.labels_sorted hs)
  rw [← labels_low N m]
  have h := List.perm_insertionSort (· ≤ ·) ((low N m.primeFactors).toList.map (level N))
  simpa only [labels, List.map_map, Function.comp_def] using h.map coarse

end Article169.S02
