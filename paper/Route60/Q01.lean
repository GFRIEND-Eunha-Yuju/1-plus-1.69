import Route60.Base60

/-! Distinct prime divisors in bands one and two and their unordered pairs. -/
set_option autoImplicit false
namespace Article169.BQ01
open Finset Sift Base60
variable {N p : ℕ}

private theorem hit_counts (s : List ℕ) :
    Duo55.hits s = s.count 0 + (s.count 1 + s.count 2) := by
  unfold Duo55.hits
  induction s with
  | nil => rfl
  | cons i s ih =>
    simp only [List.filter_cons, List.count_cons, beq_iff_eq, decide_eq_true_eq]
    split_ifs <;> simp_all only [List.length_cons] <;> omega

private theorem other_eq (N : ℕ) : other N = J12a.band N 1 ∪ J12a.band N 2 := by
  ext q
  simp only [other, Duo55.early, J12a.band, mem_sdiff, mem_union, mem_filter]
  by_cases hq : q ∈ G19.late N
  · simp only [hq, true_and]
    omega
  · simp [hq]

/-- Removing the first band leaves one hit per distinct divisor in the next two bands. -/
theorem card (hp : p ∈ V20.survivors N) : Base60.b N p = (off N p).card := by
  have hd : Disjoint (J12a.band N 1) (J12a.band N 2) := by
    refine disjoint_left.mpr fun q h₁ h₂ ↦ ?_
    exact (by decide : (1 : ℕ) ≠ 2) ((mem_filter.mp h₁).2.symm.trans (mem_filter.mp h₂).2)
  rw [b, h, hit_counts, a, Anchor57.start, off, other_eq, filter_union,
    card_union_of_disjoint (disjoint_filter_filter hd),
    BN01.band_card hp (by decide : 0 < 16), BN01.band_card hp (by decide : 1 < 16),
    BN01.band_card hp (by decide : 2 < 16), Nat.add_sub_cancel_left]

private theorem dividing_pairs (N p : ℕ) :
    ((other N).powersetCard 2).filter (fun t ↦ modulus t ∣ N - p) =
      (off N p).powersetCard 2 := by
  have prime (q : ℕ) (hq : q ∈ other N) : q.Prime :=
    BD05.early_prime N q (mem_sdiff.mp hq).1
  ext t
  rw [mem_filter, mem_powersetCard, mem_powersetCard]
  constructor
  · rintro ⟨⟨hs, hc⟩, hd⟩
    have h := (Q10.forall_dvd_iff_prod_dvd t (N - p) (fun q hq ↦ prime q (hs hq))).mpr hd
    exact ⟨fun q hq ↦ mem_filter.mpr ⟨hs hq, h q hq⟩, hc⟩
  · rintro ⟨hs, hc⟩
    have ht : t ⊆ other N := hs.trans (filter_subset _ _)
    refine ⟨⟨ht, hc⟩, (Q10.forall_dvd_iff_prod_dvd t (N - p) (fun q hq ↦ prime q (ht hq))).mp ?_⟩
    exact fun _ hq ↦ (mem_filter.mp (hs hq)).2

/-- Count the same incidences first by surviving prime and then by unordered pair. -/
theorem pairs (N : ℕ) : Base60.sidePairs N = Base60.pairSum N := by
  unfold sidePairs pairSum
  simp only [← Prime55.count_eq, S14.count, ← sum_boole]
  rw [sum_comm (s := (other N).powersetCard 2)]
  refine sum_congr rfl fun p hp ↦ ?_
  rw [sum_boole, dividing_pairs, card_powersetCard, card hp]

end Article169.BQ01
