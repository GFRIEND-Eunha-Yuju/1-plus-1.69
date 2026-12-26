import Article169.M67
import Article169.M68
import Article169.R51
import Article169.R52
import Article169.R53
import Article169.R54
import Article169.R55
import Article169.R56

/-! Bounds at the actual ordinary cutoff and at the wider cutoff
available on the high sector. Both use the sieve with slope one. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 2300000
open scoped Classical
namespace Article169.Counts
open Finset Real Selberg Y15 Sift
variable {N : ℕ}

theorem upper (hn : threshold ≤ N) (he : Even N) {b q C : ℝ}
    (hb : 0.01 ≤ b) (hb' : b ≤ 0.2) (hq : 0 < q)
    (hr : 2*b + 0.0001 ≤ (1-q)*0.489)
    (hc : 0.82^2 / (0.845*q*b^2) ≤ C) :
    ((K05.base N (Cut.z N b)).card:ℝ) ≤ (C + 2/10^100) * H N := by
  let z := Cut.z N b
  have hz : 3 ≤ z := R51.three_le_z hn hb
  have ht := Sector.at_tower hn
  have hl : 0 < log N := by linarith only [ht]
  have hN : 0 < N := lt_trans (by decide) (above hn)
  have hcn : 0 < CN N := by linarith only [Sector.cn N]
  have ha : 0 < K13.A N z := prod_pos fun p h =>
    inv_pos.mpr (sub_pos.mpr (a_mem_Ioo he (mem_filter.mp h).2).2)
  obtain ⟨hd,hd',_⟩ := M68.limit_bounds hn
  have hD : 1 ≤ M68.limit N := by omega
  have hv : 0 < log (M68.limit N) := by linarith only [hl,hd']
  obtain ⟨hzl,hzu⟩ := R51.log_z hn hb
  have hg : K13.A N z * q ≤ G N z (M68.limit N) := by
    refine (mul_le_mul_of_nonneg_left ?_ ha.le).trans (K13.G_lower he hd z)
    rw [le_sub_comm,div_le_iff₀ hv]
    have hq' : 0 ≤ 1-q := by linarith only [hr,hb]
    have hu : log z ≤ b * log N + 1 := hzu
    linarith only [M68.first N (show 2 ≤ z by omega),hu,ht,
      mul_le_mul_of_nonneg_right hr hl.le,mul_le_mul_of_nonneg_left hd' hq']
  have h₀ := Q11.density_nonneg ((primes z).erase 2)
    (fun p h => (mem_filter.mp (mem_of_mem_erase h)).2)
  have h₁ := R52.density_bound_div hn hz hb hzl M68.initial
  have h₂ := M68.product_lower hN he hz
  have h₃ := R53.scalar (by linarith only [hb] : 0 < b) hl ha hcn hq h₀ h₁ h₂ hg
  have h₄ := h₃.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hc hcn.le) (G_pos he hD z).le)
  exact R54.base_upper hn he hD (R51.z_le hn hb hb') h₄ (M68.endpoint hn he z)

theorem survivors (hn : threshold ≤ N) (he : Even N) :
    ((V20.survivors N).card:ℝ) ≤ (170 + 2/10^100) * H N := by
  rw [R55.survivors_eq hn]
  exact upper hn he (q:=0.64) (by norm_num [ordinary]) (by norm_num [ordinary])
    (by norm_num) (by norm_num [ordinary]) R53.low_constant

theorem score_lower (hn : threshold ≤ N) (he : Even N) :
    -76165 * H N ≤ Net.score N := by
  linarith only [M67.pooled_lower N, survivors hn he, (abs_le.mp (Net.accuracy hn he)).2,
    P13.hpos (above hn)]

theorem dead (hn : threshold ≤ N) (he : Even N) :
    ((Cut.dead N).card:ℝ) ≤ (93 + 2/10^100) * H N := by
  refine (Nat.cast_le.mpr (card_le_card (R56.dead_subset_base hn))).trans ?_
  exact upper hn he (q:=0.34) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) R53.high_constant

theorem sector (hn : threshold ≤ N) (he : Even N) :
    (Sector.highB N:ℝ) ≤ (93 + 3/10^100) * H N := by
  linarith only [dead hn he,R56.highB_le hn]

theorem strict_pairs (hn : threshold ≤ N) (he : Even N) :
    (OffDiagonal.count N:ℝ) ≤ (93 + 3/10^100) * H N :=
  (Nat.cast_le.mpr (OffDiagonal.sandwich hn).1).trans (sector hn he)

theorem excluded (hn : threshold ≤ N) (he : Even N) :
    (B b170 N:ℝ) ≤ (93 + 4/10^100) * H N := by
  linarith only [sector hn he,Sector.reduction hn,P13.hpos (above hn)]

end Article169.Counts
