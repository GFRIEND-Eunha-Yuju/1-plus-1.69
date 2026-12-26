import Route56.Graded56

/-! Transpose graded pair costs while retaining the multiplicity of equal labels. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2500000
open scoped Classical

namespace Article169.BF09
open Finset Tables Sift V20 Duo55 Graded56
open Core53 (labels)

variable {N p : ℕ}

/-- Fixed-size subsets are enumerated once by the corresponding sublists
of any ordering of their ambient set. -/
private theorem subsets_perm {l : List ℕ} {s : Finset ℕ} (hp : l.Perm s.toList) (k : ℕ) :
    (s.powersetCard k).toList.Perm ((l.sublistsLen k).map List.toFinset) := by
  refine List.Subperm.perm_of_length_le ((s.powersetCard k).nodup_toList.subperm ?_) ?_
  · intro t ht
    obtain ⟨hs, hc⟩ := mem_powersetCard.mp (mem_toList.mp ht)
    have he : (l.filter (fun a => decide (a ∈ t))).toFinset = t := by
      ext a
      simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq, hp.mem_iff,
        mem_toList]
      exact ⟨And.right, fun h => ⟨hs h, h⟩⟩
    refine List.mem_map.mpr ⟨_, List.mem_sublistsLen.mpr ⟨List.filter_sublist, ?_⟩, he⟩
    rw [← List.toFinset_card_of_nodup ((hp.symm.nodup s.nodup_toList).filter _), he, hc]
  · simp only [List.length_map, List.length_sublistsLen, hp.length_eq,
      length_toList, card_powersetCard, le_refl]

private theorem sublists_map (l : List ℕ) (f : ℕ → ℕ) (k : ℕ) :
    (l.map f).sublistsLen k = (l.sublistsLen k).map (List.map f) := by
  induction l generalizing k with
  | nil => cases k <;> simp
  | cons a l ih =>
    cases k with
    | zero => simp
    | succ k =>
      simp only [List.map_cons, List.sublistsLen_succ_cons, ih, List.map_append,
        List.map_map, Function.comp_def]

/-- Sorting by label before choosing positions gives the same weighted sum
as sorting each chosen subset. Equal labels still come from distinct positions. -/
theorem sum_labels (s : Finset ℕ) (f : ℕ → ℕ) (k : ℕ) (w : List ℕ → ℤ) :
    (∑ t ∈ s.powersetCard k, w (labels f t)) =
      (((labels f s).sublistsLen k).map w).sum := by
  let l := s.toList.insertionSort (fun a b => f a ≤ f b)
  have hp : l.Perm s.toList := List.perm_insertionSort _ _
  have hn := hp.symm.nodup s.nodup_toList
  have hl : l.map f = labels f s :=
    List.map_insertionSort (fun a b => f a ≤ f b) (· ≤ ·) f s.toList (by intros; rfl)
  have hs : (l.map f).Pairwise (· ≤ ·) := by
    rw [hl]
    exact List.pairwise_insertionSort _ _
  have he := ((subsets_perm hp k).map (fun t => w (labels f t))).sum_eq
  rw [sum_map_toList] at he
  rw [he, ← hl, sublists_map, List.map_map, List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro t ht
  have hsub := (List.mem_sublistsLen.mp ht).1
  have hperm := (List.toFinset_toList (hn.sublist hsub)).map f
  apply congrArg w
  exact ((List.perm_insertionSort (· ≤ ·) _).trans hperm).eq_of_pairwise'
    (List.pairwise_insertionSort _ _) (hs.sublist (hsub.map f))

/-- The early labels of a survivor are exactly those of its distinct
early prime divisors, in nondecreasing order. -/
theorem early_labels (hn : threshold ≤ N) (hp : p ∈ survivors N) :
    labels (level N) ((early N).filter fun q => q ∣ N-p) =
      (low N (N-p)).filter (· < 3) := by
  obtain ⟨hpool,hr⟩ := mem_filter.mp hp
  have he := (F09.low_perm hn hr).filter (· < 3)
  rw [List.filter_map] at he
  have hs : (low N (N-p)).Pairwise (· ≤ ·) :=
    (List.pairwise_insertionSort (· ≤ ·) _).sublist List.filter_sublist
  symm
  refine List.Perm.eq_of_pairwise' (hs.sublist List.filter_sublist)
    (List.pairwise_insertionSort _ _) ?_
  refine he.trans (List.Perm.trans (List.Perm.map _ ?_) (List.perm_insertionSort _ _).symm)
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

/-- A pair involving any label outside the first three has zero tariff. -/
theorem tariff_filter (s : List ℕ) :
    (((s.filter (· < 3)).sublistsLen 2).map tariff).sum =
      ((s.sublistsLen 2).map tariff).sum := by
  rw [← BD02.sum_all_sublistsLen s (· < 3) 2 tariff]
  apply congrArg List.sum
  apply List.map_congr_left
  intro x _
  split
  · rfl
  · unfold tariff
    split <;> simp_all

/-- For one survivor, the sum over dividing pair moduli is the list cost. -/
theorem point (hn : threshold ≤ N) (hp : p ∈ survivors N) :
    (∑ t ∈ (duo N).filter (fun t => modulus t ∣ N-p), rate N t) =
      ((((low N (N-p)).sublistsLen 2).map tariff).sum : ℤ) / (10^7 : ℝ) := by
  rw [BD03.duo_divisors]
  unfold rate
  rw [← sum_div, ← Int.cast_sum, sum_labels, early_labels hn hp, tariff_filter]

/-- Transpose the restricted progression counts into the pointwise graded cost. -/
theorem trans (hn : threshold ≤ N) :
    Graded56.weighted N = ∑ p ∈ V20.survivors N,
      ((((V20.low N (N-p)).sublistsLen 2).map Graded56.tariff).sum : ℤ) / (10^7 : ℝ) := by
  simp only [weighted, ← Prime55.count_eq, S14.count, ← sum_boole, mul_sum,
    mul_ite, mul_one, mul_zero]
  rw [sum_comm (s := duo N)]
  refine sum_congr rfl fun p hp => ?_
  rw [← sum_filter]
  exact point hn hp

end Article169.BF09
