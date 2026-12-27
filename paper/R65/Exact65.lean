import Credit65

/-! Exact reconstruction of the merged rows. The sortedness of actual marks
supplies the converse to the R64A15 sublist injection. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 20000000
open scoped Classical
namespace Article169.Exact65
open Tables Sift Book52 R64A15
open private Article169.R64A15.hit Article169.R64A15.submap Article169.R64A15.fine_mem
  Article169.R64A15.pos_term Article169.R64A15.transpose from R64A15
variable {r : Row}

theorem complete : ∀ r ∈ marked, merged r = true →
    ∀ i j : Fin 16, i.val ≤ j.val → [i.val,j.val].map coarse = r.key →
      [i.val,j.val] ∈ (fine r).map Row.key := by
  decide +kernel

private theorem count_ge (k : List ℕ) (ys xs : List (List ℕ)) (hd : ys.Nodup)
    (hm : ∀ x ∈ xs, x.map coarse = k → x ∈ ys) :
    (xs.map (List.map coarse)).count k ≤ (ys.map fun y ↦ xs.count y).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.count_cons,List.sum_map_add,Article169.R64A15.hit x ys hd]
    refine Nat.add_le_add (ih (fun y hy ↦ hm y (List.mem_cons_of_mem _ hy))) ?_
    by_cases h : x.map coarse = k
    · simp [h,hm x List.mem_cons_self h]
    · simp [h]

theorem exact_queries (hr : r ∈ marked) (hm : merged r = true) {s : List ℕ}
    (hs : s.Pairwise (· ≤ ·)) :
    ((fine r).map fun t ↦ (queries s).count t.key).sum = (queries s).count r.key := by
  refine le_antisymm (query_cover hr hm s) ?_
  obtain ⟨_,hl,_,hd,_,hf⟩ := (shape_cert r hr).2 hm
  have hk := (of_decide_eq_true (List.mem_filter.mp hr).2).2.1
  rw [S04.coarse_key r (List.mem_filter.mp hr).1 hk (of_decide_eq_true hm),
    Pattern.freq_eq, hl, Article169.R64A15.submap]
  let xs := (s.filter (· < 16)).sublistsLen 2
  refine le_trans (count_ge r.key ((fine r).map Row.key) xs hd ?_) (le_of_eq ?_)
  · intro y hy h
    obtain ⟨hsub,hsize⟩ := List.mem_sublistsLen.mp hy
    obtain ⟨i,j,rfl⟩ := List.length_eq_two.mp hsize
    have hi : i < 16 := of_decide_eq_true (List.mem_filter.mp (hsub.subset (by simp))).2
    have hj : j < 16 := of_decide_eq_true (List.mem_filter.mp (hsub.subset (by simp))).2
    have hij := (List.pairwise_cons.mp ((hs.sublist List.filter_sublist).sublist hsub)).1 j
      List.mem_cons_self
    exact complete r hr hm ⟨i,hi⟩ ⟨j,hj⟩ hij h
  · symm
    rw [List.map_map]
    refine congrArg List.sum (List.map_congr_left fun t ht ↦ ?_)
    obtain ⟨htl,_,htk⟩ := hf t ht
    have ht0 : t.key.headD 0 < 100 := by
      by_contra! h
      have e : merged t = true := decide_eq_true h
      simp [keep,e] at htk
    obtain ⟨ha,hb⟩ := List.mem_filter.mp (Article169.R64A15.fine_mem ht)
    rw [S03.plain t ha (by omega) (of_decide_eq_true hb).2.1 ht0,
      Pattern.freq_eq,htl]
    rfl

theorem exact_term (hr : r ∈ marked) (hm : merged r = true) (N m : ℕ) :
    ((fine r).map (term N m)).sum = term N m r := by
  obtain ⟨hs,_,_,_,_,hf⟩ := (shape_cert r hr).2 hm
  rw [Article169.R64A15.pos_term hr hs, List.map_congr_left (l := fine r) (f := term N m)
    (g := fun t ↦ if rough N m then ((queries (marks N m)).count t.key : ℝ) else 0)
    (fun t ht ↦ Article169.R64A15.pos_term (Article169.R64A15.fine_mem ht) (hf t ht).2.1 N m)]
  by_cases h : rough N m
  · have he := congrArg Nat.cast (α := ℕ) (β := ℝ)
      (exact_queries hr hm (s := marks N m) (List.pairwise_insertionSort (· ≤ ·) _))
    simpa only [h,ite_true,Nat.cast_list_sum,List.map_map,Function.comp_def] using he
  · simp [h]

theorem exact_obs (hr : r ∈ marked) (hm : merged r = true) (N : ℕ) :
    ((fine r).map (obs N)).sum = obs N r := by
  rw [Article169.R64A15.transpose,obs,row_pool]
  exact Finset.sum_congr rfl fun p _ ↦ exact_term hr hm N (N-p)

theorem exact_paid (hr : r ∈ marked) (hm : merged r = true) (N : ℕ) :
    ((fine r).map (marginAt N)).sum + (gain r : ℝ) * (H N / Budget.den) =
      marginAt N r := by
  have hb := ((shape_cert r hr).2 hm).2.2.2.2.1
  have he : ((fine r).map fun t ↦ (basic t : ℝ)).sum = (bid r : ℝ) := by
    rw [← hb,Int.cast_list_sum,List.map_map]
    rfl
  have heq : ((fine r).map (marginAt N)).sum +
      ((fine r).map fun t ↦ (basic t : ℝ) * (H N / Budget.den)).sum =
        ((fine r).map (obs N)).sum := by
    rw [← List.sum_map_add]
    simp [marginAt]
  rw [List.sum_map_mul_right,he] at heq
  rw [← gain_cert r hr hm,Int.cast_sub,marginAt]
  linarith only [exact_obs hr hm N,heq]
#print axioms complete
#print axioms exact_queries
#print axioms exact_obs
#print axioms exact_paid
end Article169.Exact65
