import Panel74
import R70A13

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 18000000
open scoped Classical
namespace Article169.Side75A18
open Finset Filter Sift Anchor57 Charge55 R70A01 Panel74
open private Article169.BP11.cut_iff from Route59.P11
open private Article169.BM15.discrepancy Article169.BM15.debit
  Article169.BM15.point_upper Article169.BM15.debit_sum from Route57.M15
open private Article169.R70A13.bag_label from R70A13
variable {N i : ℕ} {x : ℕ × ℕ}

def strip (N : ℕ) := (panel N).filter fun x =>
  shifted ≤ V04.size N x.2 ∧ V04.size N x.2 < 0.1345 ∧ 161/750 ≤ level N x

def mass (N : ℕ) := ∑ x ∈ strip N, residue N x * BP03.orderedActual N x

private theorem pair (hn : threshold ≤ N) (hx : x ∈ panel N) (hi : i < 16)
    (hl : Range52.edge i ≤ V04.size N x.2)
    (hu : V04.size N x.2 < Range52.edge (i+1)) : x ∈ pairs N i := by
  obtain ⟨hm,hne⟩ := mem_filter.mp (mem_filter.mp hx).1
  obtain ⟨hr,hs⟩ := mem_product.mp hm
  obtain ⟨hp,hd,_⟩ := V04.mem_band.mp hs
  have ps := (mem_filter.mp hp).2
  refine mem_filter.mpr ⟨mem_product.mpr ⟨hr,?_⟩,hne⟩
  rw [BD11.band_eq hn hi]
  refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_filter.mpr
    ⟨mem_range.mpr ((Article169.BP11.cut_iff hn ps).mpr hu),ps⟩,?_⟩,hd⟩
  intro h
  exact hl.not_gt ((Article169.BP11.cut_iff hn ps).mp (mem_range.mp (mem_filter.mp h).1))

private theorem switch (hx : x ∈ strip N) {c : ℝ} (hc : 0 ≤ c)
    (hb : 0.105 + V04.size N x.2 - 161/750 ≤ c * 0.283 * (0.2945 - V04.size N x.2))
    (hc' : c * (0.2945 - V04.size N x.2) ≤ 1) :
    residue N x ≤ c * Base57.pay N x.2 := by
  obtain ⟨hp,_,hu,_⟩ := mem_filter.mp hx
  obtain ⟨hl,hr⟩ := BM19.band_size (mem_product.mp (mem_filter.mp (mem_filter.mp hp).1).1).1
  unfold ordinary at hl
  have hd : 0 < 0.178 + V04.size N x.1 := by linarith only [hl]
  have h := mul_le_mul_of_nonneg_right hc' (sub_nonneg.mpr hr.le)
  refine max_le (mul_nonneg hc (BG01.pay_nonneg _ _)) ?_
  rw [R70A01.fee, R70A04.price, ← sub_div, div_le_iff₀ hd]
  unfold BN11.price Base57.pay Base57.y R70A04.share R66A12.high
  rw [max_eq_left (by linarith only [hu] : V04.size N x.2 - 0.2945 ≤ 0),
    max_eq_right (by linarith only [hu] : 0 ≤ 0.2945 - V04.size N x.2),
    max_eq_right (by norm_num : (0:ℝ) ≤ 0.2945 / 3 - 0)]
  linarith only [h,hb]

private def errSum (N i : ℕ) := ∑ z ∈ pairs N i, Article169.BM15.discrepancy N {z.1,z.2}

private theorem joint_error (hn : threshold ≤ N) (he : Even N) :
    errSum N 1 + errSum N 2 ≤ 3 * totalErr N := by
  have hd : Disjoint (bag N 1) (bag N 2) := by
    refine disjoint_left.mpr fun t ht hu => ?_
    have a := Article169.R70A13.bag_label hn (by decide : 1 < 16) ht
    have b := Article169.R70A13.bag_label hn (by decide : 2 < 16) hu
    have hh := a.symm.trans b
    simp at hh
  have h : (∑ t ∈ bag N 1 ∪ bag N 2, Article169.BM15.discrepancy N t) ≤
      (1+2) * totalErr N := by
    refine BM17.mixed_abs_sum (D := BE07.radius N) hn ?_ ?_ true (by norm_num)
      (fun _ _ ↦ BL04.beta hn he _)
    · intro t ht
      rcases mem_union.mp ht with ha|ha
      · exact ⟨[0,1],BM06.eligible hn (by decide : 1 < 16) ha⟩
      · exact ⟨[0,2],BM06.eligible hn (by decide : 2 < 16) ha⟩
    · intro t ht
      rcases mem_union.mp ht with ha|ha
      · exact BM15.support hn (by decide : 1 < 16) ha
      · exact BM15.support hn (by decide : 2 < 16) ha
  rw [sum_union hd,bag,bag,sum_image (pair_inj (by decide : 1 ≠ 0)),
    sum_image (pair_inj (by decide : 2 ≠ 0)),show (1:ℝ)+2 = 3 by norm_num] at h
  exact h

private theorem paid (hn : threshold ≤ N) (he : Even N) (hi : i < 16) :
    Anchor57.paid N i ≤ 12.902353 * H N * (BL09.width 0:ℝ) * (BM15.budget i:ℝ) +
        errSum N i := by
  refine le_trans ?_ (add_le_add (Article169.BM15.debit_sum hn hi) (le_refl (errSum N i)))
  rw [errSum,← sum_add_distrib]
  exact sum_le_sum fun _ hz => Article169.BM15.point_upper hn he hi hz

private theorem charge {T : Finset (ℕ × ℕ)} {c : ℝ} (hc : 0 ≤ c)
    (hs : T ⊆ pairs N i) (hw : ∀ x ∈ T, residue N x ≤ c * Base57.pay N x.2) :
    (∑ x ∈ T, residue N x * BP03.orderedActual N x) ≤ c * Anchor57.paid N i := by
  rw [Anchor57.paid,mul_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs ?_)
  · refine sum_le_sum fun x hx => ?_
    rw [← mul_assoc]
    exact mul_le_mul (hw x hx)
      ((BP03.orderedActual_le_primeActual N x).trans (BP03.primeActual_le_actual N x))
      (Nat.cast_nonneg _) (mul_nonneg hc (BG01.pay_nonneg _ _))
  · intro x _ _
    exact mul_nonneg hc (mul_nonneg (BG01.pay_nonneg N x.2)
      ((Nat.cast_nonneg _).trans (BP03.primeActual_le_actual N x)))

theorem fee_switch (hn : threshold ≤ N) :
    mass N ≤ 1180/5943 * Anchor57.paid N 1 + 3725/6792 * Anchor57.paid N 2 := by
  rw [mass, ← sum_filter_add_sum_filter_not (strip N) (fun x => V04.size N x.2 < 0.1195)]
  refine add_le_add (charge (by norm_num) ?_ ?_) (charge (by norm_num) ?_ ?_)
  · intro x hx
    obtain ⟨hm,hu⟩ := mem_filter.mp hx
    obtain ⟨hp,hl,_⟩ := mem_filter.mp hm
    apply pair hn hp (by decide)
    · norm_num [Range52.edge,Tables.edges,List.getD,shifted] at hl ⊢
      exact hl
    · norm_num [Range52.edge,Tables.edges,List.getD] at hu ⊢
      exact hu
  · intro x hx
    obtain ⟨hm,hu⟩ := mem_filter.mp hx
    have hl := (mem_filter.mp hm).2.1
    unfold shifted at hl
    exact switch hm (by norm_num) (by linarith only [hu]) (by linarith only [hl])
  · intro x hx
    obtain ⟨hm,hl⟩ := mem_filter.mp hx
    obtain ⟨hp,_,hu,_⟩ := mem_filter.mp hm
    apply pair hn hp (by decide)
    · norm_num [Range52.edge,Tables.edges,List.getD] at hl ⊢
      exact hl
    · norm_num [Range52.edge,Tables.edges,List.getD] at hu ⊢
      exact hu
  · intro x hx
    obtain ⟨hm,hl⟩ := mem_filter.mp hx
    have hu := (mem_filter.mp hm).2.2.1
    exact switch hm (by norm_num) (by linarith only [hu]) (by linarith only [hl])

theorem analytic (hn : threshold ≤ N) (he : Even N) :
    mass N ≤ 0.043193146310 * H N + 3725/2264 * totalErr N := by
  have h : 12.902353 * BL09.width 0 * (1180/5943 * BM15.budget 1 + 3725/6792 * BM15.budget 2)
      ≤ (0.043193146310:ℚ) := by decide +kernel
  have hr := (Rat.cast_le (K := ℝ)).mpr h
  push_cast at hr
  have h1 := paid hn he (by decide : 1 < 16)
  have h2 := paid hn he (by decide : 2 < 16)
  have e1 : 0 ≤ errSum N 1 := sum_nonneg fun _ _ => abs_nonneg _
  linarith only [fee_switch hn,h1,h2,e1,joint_error hn he,
    mul_le_mul_of_nonneg_right hr (P13.hpos (above hn)).le]

#print axioms analytic

/-- The lower-level cut is redundant by exact vanishing, including equality. -/
theorem erase_cut (N : ℕ) :
    (∑ x ∈ panel N with V04.size N x.2 < 0.1345,
      residue N x * BP03.orderedActual N x) = mass N := by
  symm
  refine sum_subset (fun x hx => ?_) ?_
  · obtain ⟨hp,_,hu,_⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hp,hu⟩
  · intro x hx hout
    obtain ⟨hp,hu⟩ := mem_filter.mp hx
    have hl := (V04.mem_band.mp
      (mem_product.mp (mem_filter.mp (mem_filter.mp hp).1).1).2).2.2.1
    have hw : level N x ≤ 161/750 :=
      le_of_not_ge (fun h => hout (mem_filter.mpr ⟨hp,hl,hu,h⟩))
    rw [Panel74.zero hp hw,zero_mul]

theorem eventual : ∀ᶠ N : ℕ in atTop, Even N →
    (∑ x ∈ panel N with V04.size N x.2 < 0.1345,
      residue N x * BP03.orderedActual N x) < 0.043193146311 * H N := by
  filter_upwards [Ux17.bv_l1,eventually_ge_atTop threshold] with N hb hn he
  change totalErr N ≤ H N / 10^149 at hb
  rw [erase_cut]
  linarith only [analytic hn he,hb,P13.hpos (above hn)]

#print axioms eventual
end Article169.Side75A18
