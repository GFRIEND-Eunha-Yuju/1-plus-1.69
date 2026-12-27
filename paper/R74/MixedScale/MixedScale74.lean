import R70A16
import R71A09
import TripleGrid74

/-! Keep the common mass in the seven mixed terms. First-band triples
have code 12. Bound the loss on the union by the largest coefficient. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 18000000
open scoped Classical
namespace Article169.MixedScale74
open Finset Sift Duo55 Charge55 GoldbachBelowTwo.Sieve Base60 Fine66
open private Article169.BQ14.mainSum Article169.BQ14.rows Article169.BQ14.pack
  Article169.BQ14.support Article169.BQ14.transpose Article169.BQ14.moment
  Article169.BQ14.apart Article169.BQ14.side_eq from Route60.Q14
open private Article169.Fine66.divisors from Fine66Bounds
open private Article169.R71A09.num03 from R71A09
open private Article169.R70A16.Cover Article169.R70A16.cells Article169.R70A16.value
  Article169.R70A16.rectangle Article169.R70A16.cover Article169.R70A16.coverOther
  Article169.R70A16.local_sieve Article169.R70A16.code_band Article169.R70A16.code_rows
  Article169.R70A16.code_side Article169.R70A16.digit Article169.R70A16.code
  Article169.R70A16.loss Article169.R70A16.main_le Article169.R70A16.num01
  Article169.R70A16.num10 Article169.R70A16.num11 Article169.R70A16.num12
  Article169.R70A16.num20 Article169.R70A16.num21 from R70A16
variable {N i j : ℕ} {S T I J : Finset ℕ}

def mass (N : ℕ) := T09.X N * Q11.density (small N ordinary)

private theorem rect (hn : threshold ≤ N) (he : Even N)
    (hs : Article169.R70A16.Cover N S I) (ht : Article169.R70A16.Cover N T J) (hd : Disjoint S T)
    {v : ℚ} (hv : Article169.R70A16.value I J ≤ v) :
    Article169.BQ14.mainSum N S T ≤ ((v : ℝ) / 2) * mass N := by
  have hx := mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  have h := (Article169.R70A16.rectangle hn he hs ht hd).trans
    (mul_le_mul_of_nonneg_left (Rat.cast_le.mpr hv) hx)
  unfold mass
  linarith only [h]

private theorem two_bands (hn : threshold ≤ N) (he : Even N) (hi : i < 3) (hj : j < 3)
    (hne : i ≠ j) {v : ℚ} (hv : Article169.R70A16.value (Article169.R70A16.cells i) (Article169.R70A16.cells j) ≤ v) :
    tri N i j ≤ ((v : ℝ) / 2) * mass N + Article169.R70A16.loss N (fun k ↦ k = Article169.R70A16.digit i + 2 * Article169.R70A16.digit j) := by
  have hs := Article169.R70A16.cover hn hi
  have ht := Article169.R70A16.cover hn hj
  have hd : Disjoint (J12a.band N i) (J12a.band N j) :=
    disjoint_left.mpr fun _ hp hq ↦ hne ((mem_filter.mp hp).2.symm.trans (mem_filter.mp hq).2)
  change Article169.BQ14.moment N (J12a.band N i) (J12a.band N j) ≤ _
  rw [Article169.BQ14.transpose hs.2.1 ht.2.1 hd]
  exact (Article169.R70A16.local_sieve hn he (Article169.BQ14.support hs.2.1 ht.2.1 hd)
    (P := fun k ↦ k = Article169.R70A16.digit i + 2 * Article169.R70A16.digit j) (Article169.R70A16.code_rows hd)).trans
    (add_le_add (rect hn he hs ht hd hv) le_rfl)

private theorem side (hn : threshold ≤ N) (he : Even N) :
    BQ14.sideTriples N ≤ (0.021641917429029276064 / 2) * mass N +
      Article169.R70A16.loss N (fun k ↦ 4 ≤ k ∧ k ≤ 6) := by
  have hs := Article169.R70A16.cover hn (by decide : 0 < 3)
  have ht := Article169.R70A16.coverOther hn
  have hd := Article169.BQ14.apart N
  rw [Article169.BQ14.side_eq hn, Article169.BQ14.transpose hs.2.1 ht.2.1 hd]
  refine (Article169.R70A16.local_sieve hn he (Article169.BQ14.support hs.2.1 ht.2.1 hd)
    (P := fun k ↦ 4 ≤ k ∧ k ≤ 6) (Article169.R70A16.code_side N)).trans (add_le_add ?_ le_rfl)
  have h := rect hn he hs ht hd Article169.R71A09.num03
  push_cast at h
  exact h

private theorem cube_mass (hn : threshold ≤ N) (he : Even N) :
    cube N 1 ≤ (0.0041094157485181 / 6) * mass N + Article169.R70A16.loss N (fun k ↦ k = 3) := by
  have hs := Article169.R70A16.cover hn (by decide : 1 < 3)
  have heq : cube N 1 = ∑ t ∈ (J12a.band N 1).powersetCard 3,
      V04.restricted N ordinary (fun _ => 1) (modulus t) := by
    simp only [cube,BQ16.countAt,← Prime55.count_eq,S14.count,← sum_boole]
    rw [sum_comm (s := (J12a.band N 1).powersetCard 3)]
    refine sum_congr rfl fun p hp ↦ ?_
    rw [sum_boole,Article169.Fine66.divisors hs.2.1,card_powersetCard]
  rw [heq]
  have sub : (J12a.band N 1).powersetCard 3 ⊆ (early N).powersetCard 3 := by
    intro t ht
    obtain ⟨h,hc⟩ := mem_powersetCard.mp ht
    exact mem_powersetCard.mpr ⟨h.trans hs.2.1,hc⟩
  have hk : ∀ t ∈ (J12a.band N 1).powersetCard 3, Article169.R70A16.code N t = 3 := by
    intro t ht
    obtain ⟨h,hc⟩ := mem_powersetCard.mp ht
    rw [Article169.R70A16.code_band h,hc]
    decide
  refine (Article169.R70A16.local_sieve hn he sub (P := fun k ↦ k = 3) hk).trans (add_le_add ?_ le_rfl)
  refine Article169.R70A16.main_le hn he hs (K := 0.0041094157485181/6) ?_
  have h := (Rat.cast_le (K := ℝ)).mpr Article169.R70A16.num11
  norm_num at h ⊢
  exact h

private theorem first (hn : threshold ≤ N) (he : Even N) :
    Base58.triples N ≤ 0.00160891918284432 * mass N + Article169.R70A16.loss N (fun k ↦ k = 12) := by
  rw [Base58.triples, BM17.anchor_eq]
  have hs := Article169.R70A16.cover hn (by decide : 0 < 3)
  have sub : (J12a.band N 0).powersetCard 3 ⊆ (early N).powersetCard 3 := by
    intro t ht
    obtain ⟨h,hc⟩ := mem_powersetCard.mp ht
    exact mem_powersetCard.mpr ⟨h.trans hs.2.1,hc⟩
  refine (Article169.R70A16.local_sieve hn he sub (P := fun k ↦ k = 12) ?_).trans
    (add_le_add (TripleGrid74.main000 hn he) le_rfl)
  intro t ht
  obtain ⟨h,hc⟩ := mem_powersetCard.mp ht
  rw [Article169.R70A16.code_band h,hc]
  decide


private theorem point (k : ℕ) (x : ℝ) (hx : 0 ≤ x)
    {b c : ℝ} (hb : b ≤ c) (hc : 12.4425897 ≤ c) :
    4.7105121 * (if 4 ≤ k ∧ k ≤ 6 then x else 0) +
      2.1347711 * (if k = 6 then x else 0) +
      12.4425897 * (if k = 9 then x else 0) +
      5.1283021 * (if k = 3 then x else 0) +
      1.1137466 * (if k = 1 then x else 0) +
      4.2695411 * (if k = 8 then x else 0) +
      3.6026956 * (if k = 2 then x else 0) +
      b * (if k = 12 then x else 0) ≤ c * x := by
  have h₁ := mul_le_mul_of_nonneg_right hb hx
  have h₂ := mul_le_mul_of_nonneg_right hc hx
  by_cases hk : k ≤ 12
  · interval_cases k <;> norm_num <;> linarith only [hx, h₁, h₂]
  · simp only [ite_eq_right (by omega : ¬ (4 ≤ k ∧ k ≤ 6)),
      ite_eq_right (by omega : ¬ (k = 6)),
      ite_eq_right (by omega : ¬ (k = 9)),
      ite_eq_right (by omega : ¬ (k = 3)),
      ite_eq_right (by omega : ¬ (k = 1)),
      ite_eq_right (by omega : ¬ (k = 8)),
      ite_eq_right (by omega : ¬ (k = 2)),
      ite_eq_right (by omega : ¬ (k = 12))]
    linarith only [hx, h₁, h₂]

private theorem joint_error (hn : threshold ≤ N) (he : Even N)
    {b c : ℝ} (hb : b ≤ c) (hc : 12.4425897 ≤ c) :
    4.7105121 * Article169.R70A16.loss N (fun k ↦ 4 ≤ k ∧ k ≤ 6) +
      2.1347711 * Article169.R70A16.loss N (fun k ↦ k = 6) +
      12.4425897 * Article169.R70A16.loss N (fun k ↦ k = 9) +
      5.1283021 * Article169.R70A16.loss N (fun k ↦ k = 3) +
      1.1137466 * Article169.R70A16.loss N (fun k ↦ k = 1) +
      4.2695411 * Article169.R70A16.loss N (fun k ↦ k = 8) +
      3.6026956 * Article169.R70A16.loss N (fun k ↦ k = 2) +
      b * Article169.R70A16.loss N (fun k ↦ k = 12) ≤
      3 * c * totalErr N := by
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left (BM17.error hn he)
    (by linarith only [hc] : (0:ℝ) ≤ c)).trans_eq (by ring))
  simp only [Article169.R70A16.loss, mul_sum, ← sum_add_distrib]
  exact sum_le_sum fun t _ ↦ point (Article169.R70A16.code N t) (BG17.err N t) (abs_nonneg _) hb hc

private theorem prices (hn : threshold ≤ N) (he : Even N)
    {b c : ℝ} (h0 : 0 ≤ b) (hb : b ≤ c) (hc : 12.4425897 ≤ c) :
    4.7105121 * BQ14.sideTriples N +
      2.1347711 * tri N 0 1 +
      12.4425897 * tri N 1 0 +
      5.1283021 * cube N 1 +
      1.1137466 * tri N 1 2 +
      4.2695411 * tri N 2 0 +
      3.6026956 * tri N 2 1 +
      b * Base58.triples N ≤
    (243952033873378284444942851 / 1875000000000000000000000000 +
      b * 0.00160891918284432) * mass N +
      3 * c * totalErr N := by
  have h01 := two_bands hn he (by decide : 0 < 3) (by decide : 1 < 3) (by decide) Article169.R70A16.num01
  have h10 := two_bands hn he (by decide : 1 < 3) (by decide : 0 < 3) (by decide) Article169.R70A16.num10
  have h12 := two_bands hn he (by decide : 1 < 3) (by decide : 2 < 3) (by decide) Article169.R70A16.num12
  have h20 := two_bands hn he (by decide : 2 < 3) (by decide : 0 < 3) (by decide) Article169.R70A16.num20
  have h21 := two_bands hn he (by decide : 2 < 3) (by decide : 1 < 3) (by decide) Article169.R70A16.num21
  push_cast at h01 h10 h12 h20 h21
  norm_num [Article169.R70A16.digit] at h01 h10 h12 h20 h21
  linarith only [side hn he, h01, h10, cube_mass hn he, h12, h20, h21,
    mul_le_mul_of_nonneg_left (first hn he) h0, joint_error hn he hb hc]

/-- The first-band coefficient includes the Tail74 and BP16 charges. -/
theorem priced (hn : threshold ≤ N) (he : Even N) :
    4.7105121 * BQ14.sideTriples N +
      2.1347711 * tri N 0 1 +
      12.4425897 * tri N 1 0 +
      5.1283021 * cube N 1 +
      1.1137466 * tri N 1 2 +
      4.2695411 * tri N 2 0 +
      3.6026956 * tri N 2 1 +
      35.7946184 * Base58.triples N ≤
    (351934499222788773833982851 / 1875000000000000000000000000) * mass N +
      107.3838552 * totalErr N := by
  linarith only [prices hn he (b := 35.7946184) (c := 35.7946184)
    (by norm_num) le_rfl (by norm_num)]

/-- Leave first-band triples unpriced when a rank inequality can cancel them. -/
theorem mixed (hn : threshold ≤ N) (he : Even N) :
    4.7105121 * BQ14.sideTriples N +
      2.1347711 * tri N 0 1 +
      12.4425897 * tri N 1 0 +
      5.1283021 * cube N 1 +
      1.1137466 * tri N 1 2 +
      4.2695411 * tri N 2 0 +
      3.6026956 * tri N 2 1 ≤
    (243952033873378284444942851 / 1875000000000000000000000000) * mass N +
      37.3277691 * totalErr N := by
  linarith only [prices hn he (b := 0) (c := 12.4425897)
    le_rfl (by norm_num) le_rfl]

end Article169.MixedScale74
