import R66A10

/-! A strict improvement of the R66A10 first-band T upper bound.
The improvement keeps the certified quadrature and sharpens only the final
mass-density rational rounding. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 16000000
open scoped Classical
namespace Article169.R71A10
open Finset Filter Real Sift Duo55 Charge55 GoldbachBelowTwo.Sieve
open private Article169.BL01.split_mass from Route55.L01
open private Article169.BN17.first_sub Article169.BN17.ap_nonneg from Route58.N17
variable {N : ℕ}

/-- The old mass and density certificates retain enough rational slack for a
strictly smaller product constant. -/
theorem scale_sharp (hn : threshold ≤ N) (he : Even N) :
    T09.X N * Q11.density (small N ordinary) ≤ 12.90233953981291 * H N := by
  have hl : 0 < log N := by linarith only [K15.huge hn]
  have hc : 0 < CN N := by linarith only [Sector.cn N]
  have hd : Q11.density (small N ordinary) ≤ 12.9023395398 * CN N / log N := by
    rw [le_div_iff₀ hl]
    exact (BD10.density_upper hn he (by norm_num [ordinary] : 0.01 ≤ ordinary)
      (by norm_num [ordinary])).trans (mul_le_mul_of_nonneg_right
        (by norm_num [ordinary]) hc.le)
  refine ((mul_le_mul_of_nonneg_left hd (BL01.mass_nonneg N)).trans
    (mul_le_mul_of_nonneg_right (R66A10.mass_le hn) (by positivity))).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (by norm_num : (1.000000000001 : ℝ) * 12.9023395398 ≤ 12.90233953981291)
    (P13.hpos (above hn)).le)
  unfold H
  exact le_of_eq (by ring)

/-- Re-run the certified first-band sieve with the sharpened normalization. -/
theorem explicit_sharp (hn : threshold ≤ N) (he : Even N) :
    Base58.triples N ≤ 0.0207588755618 * H N + 3 * totalErr N := by
  rw [Base58.triples, BM17.anchor_eq]
  have hsub : (J12a.band N 0).powersetCard 3 ⊆
      (early N).powersetCard 3 := by
    intro t ht
    obtain ⟨h, hc⟩ := mem_powersetCard.mp ht
    exact mem_powersetCard.mpr ⟨h.trans (Article169.BN17.first_sub N), hc⟩
  have hm : (∑ t ∈ (J12a.band N 0).powersetCard 3,
      BG17.main N t) ≤
      0.00160892336601 * (T09.X N * Q11.density (small N ordinary)) :=
    R66A10.main000 hn he
  refine (BM17.sieve hn he hsub).trans (add_le_add (hm.trans ?_) le_rfl)
  refine (mul_le_mul_of_nonneg_left (scale_sharp hn he) (by norm_num)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (by norm_num : (0.00160892336601 : ℝ) * 12.90233953981291 ≤
      0.0207588755618)
    (P13.hpos (above hn)).le

end Article169.R71A10
