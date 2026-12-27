import R70A01
import R70A13

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 4200000
open scoped Classical
namespace Article169.R71A01
open Finset Sift Base59 Charge55
open private Article169.BN17.ap_nonneg from Route58.N17

def bandOneSlice (N : ℕ) :=
  (Article169.R70A01.panel N).filter (fun x ↦
    ¬ V04.size N x.2 < 0.1165 ∧
    x.2 ∈ J12a.band N 1 ∧
    modulus {x.1,x.2} ∈ Wider51.slice N)

private theorem actual_nonneg (N : ℕ) (x : ℕ × ℕ) :
    0 ≤ Anchor57.actual N x := by
  unfold Anchor57.actual V04.restricted ap
  refine sum_nonneg fun p hp => ?_
  simp only [indicator]
  split <;> positivity

private theorem panel_band0 {N : ℕ} {x : ℕ × ℕ}
    (hx : x ∈ Article169.R70A01.panel N) : x.1 ∈ J12a.band N 0 := by
  have hr : x ∈ BM11.region N shifted 0.45649 :=
    (mem_filter.mp (show x ∈
      (BM11.region N shifted 0.45649).filter
        (fun y ↦ Article169.R70A01.level N y + V04.size N y.2 < 1) from hx)).1
  exact (mem_product.mp (mem_filter.mp hr).1).1

private theorem bandOne_subset {N : ℕ} :
    bandOneSlice N ⊆ Anchor57.pairs N 1 := by
  intro x hx
  obtain ⟨hp,_,hq,_⟩ := mem_filter.mp hx
  have hr : x.1 ∈ J12a.band N 0 := panel_band0 hp
  have hne : x.1 ≠ x.2 := by
    have hrreg : x ∈ BM11.region N shifted 0.45649 :=
      (mem_filter.mp (show x ∈
        (BM11.region N shifted 0.45649).filter
          (fun y ↦ Article169.R70A01.level N y + V04.size N y.2 < 1) from hp)).1
    exact (mem_filter.mp hrreg).2
  change x ∈ (J12a.band N 0 ×ˢ J12a.band N 1).filter (fun y ↦ y.1 ≠ y.2)
  exact mem_filter.mpr ⟨mem_product.mpr ⟨hr,hq⟩,hne⟩

private theorem fee_switch {N : ℕ} {x : ℕ × ℕ}
    (hx : x ∈ Article169.R70A01.panel N)
    (_ht : ¬ V04.size N x.2 < 0.1165)
    (hq : x.2 ∈ J12a.band N 1) :
    0 ≤ Article169.R70A01.fee N x ∧
      Article169.R70A01.fee N x ≤
        (108/175 : ℝ) * R66A11.fee N 1 x.1 x.2 := by
  have hr : x.1 ∈ J12a.band N 0 := panel_band0 hx
  obtain ⟨hrlo,hrhi⟩ := BM19.band_size hr
  have hd : 0 < 0.178 + V04.size N x.1 := by
    unfold ordinary at hrlo
    linarith
  have hlev : Tables.level N x.2 = 1 := (mem_filter.mp hq).2
  have hnot : ¬ (2:ℕ) ≤ Tables.level N x.2 := by omega
  have hqhi0 : ¬ (Range52.edge 2 : ℝ) ≤ V04.size N x.2 := by
    intro h
    apply hnot
    exact (V18.le_level_iff (N := N) (q := x.2) (j := 2)
      (by decide) (by decide)).mpr h
  have hqhi : V04.size N x.2 < 1195/10000 := by
    have h := lt_of_not_ge hqhi0
    norm_num [Range52.edge,Tables.edges,List.getD] at h ⊢
    exact h
  have hpay : (175/1000 : ℝ) ≤ Base57.pay N x.2 := by
    unfold Base57.pay Base57.y
    rw [max_eq_right]
    · linarith only [hqhi]
    · linarith only [hqhi]
  have hden : 0.178 + V04.size N x.1 ≤ 0.283 := by

    linarith
  have hfee1 : (175/283 : ℝ) ≤ R66A11.fee N 1 x.1 x.2 := by
    unfold R66A11.fee
    simp only [show (1:ℕ) ≠ 0 by decide, ↓reduceIte]
    rw [le_div_iff₀ hd]
    nlinarith only [hpay,hden]
  have hcomp : Article169.R70A01.fee N x + R66A11.fee N 1 x.1 x.2 = 1 := by
    unfold Article169.R70A01.fee BN11.price R66A11.fee
    simp only [show (1:ℕ) ≠ 0 by decide, ↓reduceIte]
    field_simp
    ring
  constructor
  · exact (Article169.R70A01.fee_bounds hx).1
  · linarith only [hfee1,hcomp]

private theorem fee1_nonneg {N : ℕ} {x : ℕ × ℕ}
    (hx : x ∈ Anchor57.pairs N 1) : 0 ≤ R66A11.fee N 1 x.1 x.2 := by
  obtain ⟨hm,_⟩ := mem_filter.mp hx
  obtain ⟨hr,_⟩ := mem_product.mp hm
  obtain ⟨hrlo,_⟩ := BM19.band_size hr
  have hd : 0 < 0.178 + V04.size N x.1 := by
    unfold ordinary at hrlo
    linarith
  unfold R66A11.fee
  simp only [show (1:ℕ) ≠ 0 by decide, ↓reduceIte]
  exact div_nonneg (BG01.pay_nonneg _ _) hd.le

private theorem switched_sum (N : ℕ) (hn : threshold ≤ N) (he : Even N) :
    (∑ x ∈ bandOneSlice N,
      max 0 (Article169.R70A01.fee N x - 0) * Anchor57.actual N x) ≤
      (108/175 : ℝ) * (BE11.base N * 0.140016098656182 + 6 * totalErr N) := by
  have hpoint : ∀ x ∈ bandOneSlice N,
      max 0 (Article169.R70A01.fee N x - 0) * Anchor57.actual N x ≤
        (108/175 : ℝ) * (R66A11.fee N 1 x.1 x.2 * Anchor57.actual N x) := by
    intro x hx
    obtain ⟨hp,ht,hq,_⟩ := mem_filter.mp hx
    rw [sub_zero,max_eq_right (fee_switch hp ht hq).1]
    simpa [mul_assoc] using
      (mul_le_mul_of_nonneg_right (fee_switch hp ht hq).2 (actual_nonneg N x))
  have hlocal :
      (∑ x ∈ bandOneSlice N,
        R66A11.fee N 1 x.1 x.2 * Anchor57.actual N x) ≤ R66A11.debit N 1 := by
    unfold R66A11.debit
    refine sum_le_sum_of_subset_of_nonneg (bandOne_subset) ?_
    intro x hx _
    exact mul_nonneg (fee1_nonneg hx) (actual_nonneg N x)
  have hscale :
      (∑ x ∈ bandOneSlice N,
        max 0 (Article169.R70A01.fee N x - 0) * Anchor57.actual N x) ≤
        (108/175 : ℝ) * R66A11.debit N 1 := by
    calc
      _ ≤ ∑ x ∈ bandOneSlice N,
          (108/175 : ℝ) * (R66A11.fee N 1 x.1 x.2 * Anchor57.actual N x) :=
        sum_le_sum hpoint
      _ = (108/175 : ℝ) *
          (∑ x ∈ bandOneSlice N,
            R66A11.fee N 1 x.1 x.2 * Anchor57.actual N x) := by rw [mul_sum]
      _ ≤ (108/175 : ℝ) * R66A11.debit N 1 :=
        mul_le_mul_of_nonneg_left hlocal (by norm_num)
  have hdebit : R66A11.debit N 1 ≤
      BE11.base N * 0.140016098656182 + 6 * totalErr N := by
    have hnon : ∀ i ∈ range 16, 0 ≤ R66A11.debit N i := by
      intro i hi
      unfold R66A11.debit
      refine sum_nonneg fun x hx ↦ ?_
      obtain ⟨hm,_⟩ := mem_filter.mp hx
      obtain ⟨hr,_⟩ := mem_product.mp hm
      obtain ⟨hrlo,_⟩ := BM19.band_size hr
      have hd : 0 < 0.178 + V04.size N x.1 := by
        unfold ordinary at hrlo
        linarith
      unfold R66A11.fee
      split
      · simpa using (actual_nonneg N x)
      · exact mul_nonneg (div_nonneg (BG01.pay_nonneg _ _) hd.le)
          (actual_nonneg N x)
    have hone : 1 ∈ (range 16 : Finset ℕ) := by simp
    have hs := R70A13.pair_bound hn he
    have hsub : (∑ i ∈ range 16, R66A11.debit N i) ≥ R66A11.debit N 1 := by
      exact (single_le_sum (s := range 16) (f := fun i ↦ R66A11.debit N i)
        (fun i hi ↦ hnon i hi) hone)
    exact hsub.trans hs
  exact hscale.trans (mul_le_mul_of_nonneg_left hdebit (by norm_num))

theorem band_one_upper (N : ℕ) (hn : threshold ≤ N) (he : Even N) :
    (∑ x ∈ bandOneSlice N,
      max 0 (Article169.R70A01.fee N x - 0) * Anchor57.actual N x) ≤
      1.2 * H N + 4 * totalErr N := by
  have hb : BE11.base N ≤ 12.902353 * H N := Integrated56.product hn he
  have hp : 0 ≤ H N := (P13.hpos (above hn)).le
  have hs := switched_sum N hn he
  have hc : (108/175 : ℝ) *
      (12.902353 * 0.140016098656182) ≤ (1.2 : ℝ) := by norm_num
  have hec : (108/175 : ℝ) * 6 ≤ (4 : ℝ) := by norm_num
  calc
    _ ≤ (108/175 : ℝ) *
        (BE11.base N * 0.140016098656182 + 6 * totalErr N) := hs
    _ ≤ (108/175 : ℝ) *
        (12.902353 * H N * 0.140016098656182 + 6 * totalErr N) := by
      gcongr
    _ ≤ 1.2 * H N + 4 * totalErr N := by
      have he0 : 0 ≤ totalErr N := by unfold totalErr; positivity
      nlinarith [hc, hec, he0]

#print axioms band_one_upper
end Article169.R71A01
