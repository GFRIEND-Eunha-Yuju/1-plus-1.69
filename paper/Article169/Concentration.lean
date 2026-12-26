import Article169.F13
import Article169.F14
import Article169.F15
import Article169.F16
import Article169.F17
import Article169.G13
import Article169.G17
import Article169.Savings

/-! Cantelli's inequality at the two integer cutoffs and a joint
bound for retained angular mass and excluded prime pairs. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2200000
open scoped Classical
namespace Article169.Concentration
open Finset Real Selberg Y15 Sift Thin
variable {N : ℕ}

theorem upper (hn : threshold ≤ N) (he : Even N) {b q c C : ℝ}
    (hb : 0.01 ≤ b) (hb' : b ≤ 0.2) (hq : 0 < q) (hc : 0 < c)
    (hr : let z := Cut.z N b
          let h := log (M68.limit N) - K13.L N z
          let B := (log z)^2 + 50 * log z
          0 < h + c ∧ q ≤ 1 - (B + c^2)/(h+c)^2)
    (hconst : 0.774^2 ≤ C * 0.8713 * q * b^2) :
    ((K05.base N (Cut.z N b)).card:ℝ) ≤ (C + 2/10^100) * H N := by
  let z := Cut.z N b
  have hz : 3 ≤ z := R51.three_le_z hn hb
  have hl : 0 < log N := by linarith only [Sector.at_tower hn]
  have hN : 0 < N := lt_trans (by decide) (above hn)
  have hcn : 0 < CN N := by linarith only [Sector.cn N]
  have ha : 0 < K13.A N z := prod_pos fun p h =>
    inv_pos.mpr (sub_pos.mpr (a_mem_Ioo he (mem_filter.mp h).2).2)
  have hd := (M68.limit_bounds hn).1
  have hD : 1 ≤ M68.limit N := le_trans (by decide) hd
  have hg : K13.A N z * q ≤ G N z (M68.limit N) := by
    refine (mul_le_mul_of_nonneg_left hr.2 ha.le).trans (F15.cantelli he hd hc hr.1 ?_)
    rw [F14.variance he]
    exact mul_le_mul_of_nonneg_left (F13.variance_bound N hz) ha.le
  let v := Q11.density ((primes z).erase 2)
  have hv : 0 ≤ v := Q11.density_nonneg _ fun p h => (mem_filter.mp (mem_of_mem_erase h)).2
  have hb0 : 0 < b := by linarith
  have hf : v * log N ≤ 0.774/b := F16.density_bound_div hn hz hb (R51.log_z hn hb).1
  have hv' := pow_le_pow_left₀ (mul_nonneg (mul_nonneg hv hl.le) hb0.le)
    ((le_div_iff₀ hb0).mp hf) 2
  have hprod : 0.8713 ≤ CN N * K13.A N z * v^2 := G13.product_lower_strong hN he hz
  have hm : (log N)^2 ≤ C * CN N * G N z (M68.limit N) := by
    have hC : 0 ≤ C := by
      by_contra! h
      have hi : C * 0.8713 * q * b^2 < 0 :=
        mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos h
          (by norm_num)) hq) (by positivity)
      linarith only [hi,hconst]
    apply le_of_mul_le_mul_right _ (show 0 < 0.8713*q*b^2 by positivity)
    linarith only [mul_le_mul_of_nonneg_right hprod
        (show 0 ≤ (log N)^2*q*b^2 by positivity),
      mul_le_mul_of_nonneg_left (hv'.trans hconst)
        (show 0 ≤ CN N*K13.A N z*q by positivity),
      mul_le_mul_of_nonneg_left hg (show 0 ≤ C * CN N * 0.8713*q*b^2 by positivity)]
  exact R54.base_upper hn he hD (R51.z_le hn hb hb') hm (M68.endpoint hn he z)

theorem survivors (hn : threshold ≤ N) (he : Even N) :
    ((V20.survivors N).card : ℝ) ≤ 97.662 * H N := by
  rw [R55.survivors_eq hn]
  have hl : 0 < log N := by linarith only [Sector.at_tower hn]
  have h := upper hn he (b:=ordinary) (q:=0.92945793) (C:=97.6618)
    (c:=0.025*log N) (by norm_num [ordinary]) (by norm_num [ordinary]) (by norm_num)
    (by positivity) (F17.ordinary_sharp hn) (by norm_num [ordinary])
  exact h.trans (mul_le_mul_of_nonneg_right (by norm_num) (P13.hpos (above hn)).le)

theorem wide (hn : threshold ≤ N) (he : Even N) :
    ((K05.base N (Cut.high N)).card:ℝ) ≤ 50.653 * H N := by
  have hl : 0 < log N := by linarith only [Sector.at_tower hn]
  have h := upper hn he (b:=0.16) (q:=0.53024566) (C:=50.6521)
    (c:=0.153*log N) (by norm_num) (by norm_num) (by norm_num) (by positivity)
    (F17.high_sharp hn) (by norm_num)
  exact h.trans (mul_le_mul_of_nonneg_right (by norm_num) (P13.hpos (above hn)).le)

theorem pairs (hn : threshold ≤ N) (he : Even N) :
    (OffDiagonal.count N:ℝ) ≤ 50.654 * H N := by
  have h : (OffDiagonal.count N:ℝ) ≤ Sector.highB N := Nat.cast_le.mpr (OffDiagonal.sandwich hn).1
  have hd : ((Cut.dead N).card:ℝ) ≤ (K05.base N (Cut.high N)).card :=
    Nat.cast_le.mpr (card_le_card (R56.dead_subset_base hn))
  linarith only [h,hd,R56.highB_le hn,wide hn he,P13.hpos (above hn)]

theorem angular (hn : threshold ≤ N) (he : Even N) :
    cost N + 14.8301887 * (OffDiagonal.count N:ℝ) +
      10.8679245 * (piece N 4 1).card ≤ 1609 * H N := by
  have h : (OffDiagonal.count N:ℝ) ≤ Sector.highB N := Nat.cast_le.mpr (OffDiagonal.sandwich hn).1
  have hu : ((Angle.live N).card:ℝ) + (Cut.dead N).card ≤ (V20.survivors N).card :=
    by exact_mod_cast Shared.union_le hn
  have hs : ((angles N).card:ℝ) ≤ (Angle.live N).card := Nat.cast_le.mpr
    (card_le_card (filter_subset _ _))
  linarith only [h,hu,hs,G17.cost_le hn,wide hn he,survivors hn he,
    R56.highB_le hn,P13.hpos (above hn)]

theorem old_joint (hn : threshold ≤ N) (he : Even N) :
    Five.total N + 74.0377358 * (OffDiagonal.count N:ℝ) ≤ 7231 * H N := by
  have h : ((Angle.live N).card:ℝ) + (Cut.dead N).card ≤ (V20.survivors N).card :=
    by exact_mod_cast Shared.union_le hn
  have hc : (OffDiagonal.count N:ℝ) ≤ Sector.highB N := Nat.cast_le.mpr (OffDiagonal.sandwich hn).1
  linarith only [h,hc,M69.total_le_live N,survivors hn he,R56.highB_le hn,P13.hpos (above hn)]

end Article169.Concentration
