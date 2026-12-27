import R66A14

/-!
Recover the entire 0-i pair count from the bilinear lower polynomial
of R66A14. Both first moments are used before charging the discrepancy.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 65536
open scoped Classical
namespace Article169.Pair74
open Finset Real Sift Anchor57 Charge55
open private Article169.R66A14.ids Article169.R66A14.mass
  Article169.R66A14.pair_integral Article169.R66A14.pairsAt
  Article169.R66A14.lossAt Article169.R66A14.ap Article169.R66A14.idx
  Article169.R66A14.avg Article169.R66A14.lo Article169.R66A14.wt
  Article169.R66A14.pf Article169.R66A14.gap Article169.R66A14.X
  Article169.R66A14.x0 Article169.R66A14.A Article169.R66A14.B
  Article169.R66A14.E1 Article169.R66A14.F1 from R66A14
open private Article169.BQ11.orientation Article169.BQ11.product_eq from Route60.Q11
variable {N i : ℕ}

def rate (i : ℕ) : ℚ :=
  ([12048073477,11896954788,17077537428,15352672811,8029428220] : List ℕ).getD
    (i-3) 0 / (10^11 : ℚ)

private def meanQ (i : ℕ) : ℚ :=
  Article169.R66A14.A i + Article169.R66A14.B i * Article169.R66A14.avg 0 + Article169.R66A14.E1 i * Article169.R66A14.avg i - Article169.R66A14.F1 i * Article169.R66A14.avg 0 * Article169.R66A14.avg i

private theorem table : ∀ i ∈ Article169.R66A14.ids, 0 ≤ Article169.R66A14.E1 i - Article169.R66A14.F1 i * Article169.R66A14.avg 0 ∧
    0 ≤ meanQ i ∧ rate i ≤ 12.9023388 * Article169.R66A14.lo 0 * Article169.R66A14.lo i * meanQ i := by
  decide +kernel

private theorem lower_axis (hn : threshold ≤ N) (hi : i ∈ Article169.R66A14.ids) :
    (meanQ i : ℝ) * Article169.R66A14.wt N i ≤
      ∑ q ∈ J12a.band N i, Article169.R66A14.pf i (Article169.R66A14.avg 0) (Article169.R66A14.gap N i q) * Z13.a q := by
  have hs : 0 ≤ (Article169.R66A14.E1 i : ℝ) - Article169.R66A14.F1 i * Article169.R66A14.avg 0 := by exact_mod_cast (table i hi).1
  have hm := (Article169.R66A14.mass hn (Article169.R66A14.idx hi).2).2.2.2
  have h := mul_le_mul_of_nonneg_left hm hs
  unfold meanQ Article169.R66A14.pf
  push_cast
  simp only [sub_mul, add_mul, sum_sub_distrib, sum_add_distrib, mul_assoc, ← mul_sum]
  unfold Article169.R66A14.wt at *
  linarith only [h]

private theorem loss (hn : threshold ≤ N) (he : Even N) (hi : i ∈ Article169.R66A14.ids) :
    (∑ q ∈ J12a.band N i, Article169.R66A14.lossAt N q) ≤ 3 * totalErr N := by
  obtain ⟨hl,hu⟩ := Article169.R66A14.idx hi
  have hi' : i < 16 := by omega
  have hb : (∑ t ∈ bag N i, BG08.loss N (BE07.radius N) t) ≤ (1 + 2) * totalErr N :=
    BM17.mixed_abs_sum (D := BE07.radius N) hn (fun _ ht ↦ ⟨[0,i],BM06.eligible hn hi' ht⟩)
      (fun _ ht ↦ BM15.support hn hi' ht) false (by norm_num)
      (fun _ _ ↦ BL17.beta_le_two hn he _ _)
  rw [bag,sum_image (fun _ hx _ hy h ↦
    Article169.BQ11.orientation (by omega : 1 ≤ i) hx hy h),
    Article169.BQ11.product_eq N (by omega : 1 ≤ i),sum_product,sum_comm] at hb
  norm_num only [show (1:ℝ) + 2 = 3 by norm_num] at hb
  exact hb

theorem lower (hn : threshold ≤ N) (he : Even N) (hl : 3 ≤ i) (hu : i < 8) :
    (rate i : ℝ) * H N - 3 * totalErr N ≤ block N i := by
  have hi : i ∈ Article169.R66A14.ids := mem_Ico.mpr ⟨hl,hu⟩
  obtain ⟨_,h0,hc⟩ := table i hi
  have h0' : 0 ≤ (meanQ i : ℝ) := Rat.cast_nonneg.mpr h0
  have ht : (rate i : ℝ) ≤ 12.9023388 * (Article169.R66A14.lo 0 : ℝ) * Article169.R66A14.lo i * meanQ i := by
    have h := (Rat.cast_le (K := ℝ)).mpr hc
    push_cast at h
    norm_num at h ⊢
    exact h
  have hm := Article169.R66A14.mass hn (by decide : 0 < 8)
  have ha := Article169.R66A14.mass hn hu
  have hx := mul_le_mul (BG08.base_lower hn he) hm.2.1 hm.1 (Article169.R66A14.x0 he)
  have hy := mul_le_mul_of_nonneg_left ha.2.1 h0'
  have hz := mul_le_mul hx (hy.trans (lower_axis hn hi))
    (mul_nonneg h0' ha.1) (mul_nonneg (Article169.R66A14.x0 he) (hm.1.trans hm.2.1))
  have hb : (rate i : ℝ) * H N ≤ Article169.R66A14.X N * Article169.R66A14.wt N 0 *
      ∑ q ∈ J12a.band N i, Article169.R66A14.pf i (Article169.R66A14.avg 0) (Article169.R66A14.gap N i q) * Z13.a q := by
    refine (mul_le_mul_of_nonneg_right ht (P13.hpos (above hn)).le).trans ?_
    exact (le_of_eq (by ring)).trans hz
  have hsum : (rate i : ℝ) * H N ≤ ∑ q ∈ J12a.band N i,
      (Article169.R66A14.pairsAt N q + Article169.R66A14.lossAt N q) := by
    rw [mul_sum] at hb
    refine hb.trans (sum_le_sum fun q hq ↦ ?_)
    refine le_trans (le_of_eq ?_) (Article169.R66A14.pair_integral hn he hi hq)
    ring
  rw [sum_add_distrib, ← sub_le_iff_le_add] at hsum
  refine (sub_le_sub le_rfl (loss hn he hi)).trans (hsum.trans_eq ?_)
  rw [block, Article169.BQ11.product_eq N (by omega : 1 ≤ i), sum_product, sum_comm]
  rfl

#print axioms lower
end Article169.Pair74

