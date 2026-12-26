import Route57.Anchor57
import Article169.F04
import Article169.V18

/-! The positive anchor charge on the original live set. The multiplicity
of label zero is kept throughout the comparison. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 16384
open scoped Classical
namespace Article169.BM16
open Finset Real Tables Base57 Anchor57
variable {N p r : ℕ}

theorem live_clean (hp : p ∈ Angle.live N) : p ∈ Base57.clean N := by
  obtain ⟨hc,hr,_⟩ := mem_filter.mp hp
  exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr
    ⟨(mem_sdiff.mp hc).1,hr.1,(Exceptions.conditions hc hr).2.2.1⟩,hr⟩,hc⟩

theorem start_eq (hp : p ∈ Angle.live N) :
    start N p = (N-p).primeFactors.filter fun q => level N q = 0 := by
  obtain ⟨hu,hr⟩ := mem_filter.mp (mem_inter.mp (live_clean hp)).1
  exact (J12a.band_hits (i:=0) (by decide) hu hr).symm

theorem start_card (hp : p ∈ Angle.live N) :
    (start N p).card = (V20.low N (N-p)).count 0 := by
  rw [start_eq hp,← Q04.count_marks]
  simp [V20.low,List.count_filter]

private theorem pay_bounds (hp : p ∈ Angle.live N) (hr : r ∈ start N p) :
    0.1895 ≤ pay N r ∧ pay N r ≤ y - Sift.ordinary := by
  obtain ⟨hf,hl⟩ := mem_filter.mp ((start_eq hp) ▸ hr :
    r ∈ (N-p).primeFactors.filter fun q => level N q = 0)
  have hu : ¬ 1 ≤ level N r := by omega
  rw [V18.le_level_iff (by decide) (by decide)] at hu
  change ¬ (((21 / 200 : ℚ) : ℝ) ≤ V04.size N r) at hu
  push_cast at hu
  have hh : Sift.ordinary ≤ V04.size N r := (mem_filter.mp hp).2.1.2 r hf
  unfold pay y Sift.ordinary
  unfold Sift.ordinary at hh
  exact ⟨le_max_of_le_right (by linarith only [hu]),
    max_le (by norm_num) (by linarith only [hh])⟩

/-- The normalized logarithms of the distinct factors sum to less than one. -/
theorem cost_floor (hp : p ∈ Angle.live N) :
    ((N-p).primeFactorsList.length:ℝ) * y - 1 < Base57.cost N p := by
  obtain ⟨hc,hr,_⟩ := mem_filter.mp hp
  obtain ⟨hpr,hlt,_,_,hs⟩ := Exceptions.conditions hc hr
  have hm := Nat.sub_lt (hpr.pos.trans hlt) hpr.pos
  have hn : 0 < log N := log_pos (by exact_mod_cast hr.1.trans hm)
  have hne : ∀ q ∈ (N-p).primeFactors, (q:ℝ) ≠ 0 := fun q hq => by
    exact_mod_cast (Nat.prime_of_mem_primeFactors hq).ne_zero
  have hcard : (N-p).primeFactors.card = (N-p).primeFactorsList.length :=
    List.toFinset_card_of_nodup hs.nodup_primeFactorsList
  have ht : (∑ q ∈ (N-p).primeFactors, V04.size N q) < 1 := by
    unfold V04.size
    rw [← sum_div,← log_prod hne,← Nat.cast_prod,Nat.prod_primeFactors_of_squarefree hs,
      div_lt_one hn]
    exact log_lt_log (by exact_mod_cast Nat.zero_lt_one.trans hr.1) (by exact_mod_cast hm)
  have hb : (∑ q ∈ (N-p).primeFactors, (y - V04.size N q)) ≤ Base57.cost N p :=
    sum_le_sum fun _ _ => le_max_right _ _
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,hcard] at hb
  linarith only [hb,ht]

/-- At rank five or above each choice of anchor has negative net weight. -/
theorem nonpos (hp : p ∈ Angle.live N) (hk : 5 ≤ (N-p).primeFactorsList.length) :
    weight N p ≤ 0 := by
  have h5 : (5:ℝ) ≤ (N-p).primeFactorsList.length := by exact_mod_cast hk
  have hb := cost_floor hp
  unfold y at hb
  refine sum_nonpos fun r hr => ?_
  have hf := (mem_filter.mp ((start_eq hp) ▸ hr :
    r ∈ (N-p).primeFactors.filter fun q => level N q = 0)).1
  have he : pay N r + side N p r = Base57.cost N p :=
    add_sum_erase _ (pay N) hf
  have hu := (pay_bounds hp hr).2
  unfold y Sift.ordinary at hu
  linarith only [he,hu,hb,h5]

private theorem bad_live {j : ℕ} (hp : p ∈ bad N j) (hj : 3 ≤ j) :
    p ∈ Angle.live N := by
  obtain ⟨ha,hb⟩ := mem_filter.mp hp
  obtain ⟨hu,hc⟩ := mem_inter.mp (mem_filter.mp ha).1
  refine mem_filter.mpr ⟨hc,(mem_filter.mp hu).2,?_⟩
  rintro (hm | ⟨r,q,hr,hq,_,he⟩)
  · rw [Nat.primeFactorsList_prime hm] at hb
    simp at hb
    omega
  · rw [he,(Nat.perm_primeFactorsList_mul hr.ne_zero hq.ne_zero).length_eq,
      Nat.primeFactorsList_prime hr,Nat.primeFactorsList_prime hq] at hb
    simp at hb
    omega

theorem bad_union (hn : threshold ≤ N) :
    bad N 3 ∪ bad N 4 = (Angle.live N).filter fun p => 0 < weight N p := by
  ext p
  constructor
  · intro hp
    rcases mem_union.mp hp with h|h <;>
      exact mem_filter.mpr ⟨bad_live h (by decide),(mem_filter.mp (mem_filter.mp h).1).2⟩
  · intro hp
    obtain ⟨hl,hw⟩ := mem_filter.mp hp
    have hs : p ∈ Anchor57.survivors N := mem_filter.mpr ⟨live_clean hl,hw⟩
    have h₁ := (Pricing.live_rank hn hl).1
    have h₂ : ¬ 5 ≤ (N-p).primeFactorsList.length := fun h => hw.not_ge (nonpos hl h)
    simp only [bad,mem_union,mem_filter,hs,true_and]
    omega

/-- The positive part is taken after summing all anchors of a complement. -/
theorem charge_eq (hn : threshold ≤ N) :
    charge N 3 + charge N 4 = ∑ p ∈ Angle.live N, max (weight N p) 0 := by
  have hd : Disjoint (bad N 3) (bad N 4) := by
    refine disjoint_left.mpr fun p hp hq => ?_
    have := (mem_filter.mp hp).2
    have := (mem_filter.mp hq).2
    omega
  rw [charge,charge,← sum_union hd,bad_union hn,sum_filter]
  refine sum_congr rfl fun p _ => ?_
  split
  · rename_i h
    exact (max_eq_left h.le).symm
  · rename_i h
    exact (max_eq_right (le_of_not_gt h)).symm

/-- An upper estimate can sieve each marked live row separately. -/
theorem live_rows (hn : threshold ≤ N) :
    charge N 3 + charge N 4 ≤
      ∑ r ∈ J12a.band N 0, ∑ p ∈ Angle.live N with r ∣ N-p, max (0.265 - side N p r) 0 := by
  simp only [charge_eq hn,sum_filter]
  rw [sum_comm]
  refine sum_le_sum fun p _ => ?_
  rw [← sum_filter]
  exact max_le (sum_le_sum fun _ _ => le_max_left _ _)
    (sum_nonneg fun _ _ => le_max_right _ _)

private theorem side_floor (hp : p ∈ Angle.live N) (hr : r ∈ start N p) :
    (((start N p).card : ℝ) - 1) * 0.1895 ≤ side N p r := by
  have hsub : (start N p).erase r ⊆ (N-p).primeFactors.erase r := by
    rw [start_eq hp]
    exact erase_subset_erase _ (filter_subset _ _)
  have h : (∑ _q ∈ (start N p).erase r, (0.1895:ℝ)) ≤ side N p r := by
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (f := pay N) hsub
      (fun _ _ _ => le_max_left _ _))
    exact sum_le_sum fun _ hq => (pay_bounds hp (mem_of_mem_erase hq)).1
  rw [sum_const,nsmul_eq_mul,card_erase_of_mem hr,Nat.cast_sub (card_pos.mpr ⟨_,hr⟩),
    Nat.cast_one] at h
  exact h

/-- Two anchors pay at most 0.151 in total. Three or more contribute nothing. -/
theorem multiplicity (hp : p ∈ Angle.live N) :
    max (weight N p) 0 ≤
      (if (start N p).card = 1 then (0.265:ℝ) else 0) +
      (if (start N p).card = 2 then (0.151:ℝ) else 0) := by
  have h : weight N p ≤ ∑ _r ∈ start N p,
      (0.265 - (((start N p).card:ℝ) - 1) * 0.1895) :=
    sum_le_sum fun _ hr => sub_le_sub_left (side_floor hp hr) _
  rw [sum_const,nsmul_eq_mul] at h
  by_cases h₁ : (start N p).card = 1
  · rw [h₁] at h ⊢
    norm_num at h ⊢
    exact h
  by_cases h₂ : (start N p).card = 2
  · rw [h₂] at h ⊢
    norm_num at h ⊢
    exact h
  rw [ite_eq_right h₁,ite_eq_right h₂,add_zero]
  by_cases h₀ : (start N p).card = 0
  · rw [h₀,Nat.cast_zero,zero_mul] at h
    exact max_le h le_rfl
  have h₃ : (3:ℝ) ≤ (start N p).card := by
    exact_mod_cast (show 3 ≤ (start N p).card by omega)
  exact max_le (h.trans (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _)
    (by linarith only [h₃]))) le_rfl

/-- A bound in terms of just two frequencies on the original live set. -/
theorem charge_le (hn : threshold ≤ N) :
    charge N 3 + charge N 4 ≤
      0.265 * (((Angle.live N).filter fun p => (start N p).card = 1).card:ℝ) +
      0.151 * (((Angle.live N).filter fun p => (start N p).card = 2).card:ℝ) := by
  rw [charge_eq hn]
  refine (sum_le_sum fun _ hp => multiplicity hp).trans_eq ?_
  rw [sum_add_distrib,← sum_filter,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
  ring

/-- A double zero with no other low label incurs a positive charge even
though its original positive part vanishes. -/
theorem double_zero (hp : p ∈ Angle.live N) (hl : V20.low N (N-p) = [0,0]) :
    0.115 < weight N p ∧ V17.positive N (N-p) = 0 := by
  have hc : (start N p).card = 2 := by rw [start_card hp,hl]; rfl
  have hf : (N-p).primeFactors.filter (fun q => level N q < 16) = start N p := by
    symm
    apply eq_of_subset_of_card_le
    · rw [start_eq hp]
      intro q hq
      obtain ⟨hq',he⟩ := mem_filter.mp hq
      exact mem_filter.mpr ⟨hq',by omega⟩
    · rw [← F04.smallCount_eq,Thin.smallCount,hl,hc]
      exact le_rfl
  have hd : ∀ r ∈ start N p, side N p r ≤ y - Sift.ordinary := by
    intro r hr
    have hsub : (start N p).erase r ⊆ (N-p).primeFactors.erase r := by
      rw [start_eq hp]
      exact erase_subset_erase _ (filter_subset _ _)
    have he : side N p r = ∑ q ∈ (start N p).erase r, pay N q := by
      apply (sum_subset hsub ?_).symm
      intro q hq hneg
      have hu : 16 ≤ level N q := by
        by_contra! h
        exact hneg (mem_erase.mpr ⟨(mem_erase.mp hq).1,hf ▸
          mem_filter.mpr ⟨(mem_erase.mp hq).2,h⟩⟩)
      exact max_eq_left (sub_nonpos.mpr (F04.level16_iff.mp hu))
    rw [he]
    refine (sum_le_sum (g := fun _ => y - Sift.ordinary)
      (fun q hq => (pay_bounds hp (mem_of_mem_erase hq)).2)).trans_eq ?_
    rw [sum_const,card_erase_of_mem hr,hc]
    norm_num
  constructor
  · have hw : (∑ _r ∈ start N p, (0.265 - (y - Sift.ordinary))) ≤ weight N p :=
      sum_le_sum fun r hr => sub_le_sub_left (hd r hr) _
    rw [sum_const,hc,nsmul_eq_mul] at hw
    exact lt_of_lt_of_le (by norm_num [y,Sift.ordinary]) hw
  · have hu : units [0,0] = -1 := by decide +kernel
    rw [V17.positive,W,ite_eq_left (mem_filter.mp hp).2.1,V20.units_low,hl,hu]
    norm_num

/-- No multiple of the original positive part can pay for this row. -/
theorem obstruction (hp : p ∈ Angle.live N) (hl : V20.low N (N-p) = [0,0]) (c : ℝ) :
    c * V17.positive N (N-p) < max (weight N p) 0 := by
  obtain ⟨hw,he⟩ := double_zero hp hl
  rw [he,mul_zero]
  exact lt_of_lt_of_le (lt_trans (by norm_num) hw) (le_max_left _ _)

end Article169.BM16
