import Route55.Charge55
import Route55.L02
import Route55.L07
import Route55.L09
import Route55.L14
import Route55.Duo55

/-! Sum the actual prime counts over full bands. A common error bound
is valid for any family of levels satisfying the product restriction. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 4500000
open scoped Classical
namespace Article169.Band55
open Finset Real Sift Thin Kernel53 Ideal53 V20 Prime55 Charge55
variable {N d i : ℕ} {D f : ℝ}

theorem total_nonneg (N : ℕ) : 0 ≤ totalErr N := sum_nonneg fun _ _ => abs_nonneg _

theorem small_error (hn : threshold ≤ N) (hb : Prefix54.Uniform N) :
    totalErr N ≤ H N / 10^139 := by
  have hN : 1 < N := above hn
  have hbig : 4 ≤ N := by
    have hl := K15.huge hn
    have h : (4:ℝ) ≤ N := by
      linarith only [hl,log_le_sub_one_of_pos (by positivity : 0 < (N:ℝ))]
    exact_mod_cast h
  have h := Pair54.absolute hn hb
  rw [Sharp54.mass_eq hbig] at h
  exact h

theorem price_cap (hn : threshold ≤ N) (he : Even N)
    (hf : Kernel53.factor true N ordinary D ≤ f) (hf0 : 0 ≤ f) :
    scalar N D ≤ 12.92002 * H N * f := by
  have hl : 0 < log N := by linarith only [K15.huge hn]
  have hc : 0 < CN N := by linarith only [Sector.cn N]
  have hd := (positive_density he ordinary).le
  have h := mul_le_mul_of_nonneg_left hf hd
  have h₁ := h.trans (mul_le_mul_of_nonneg_right (BL02.density_1292 hn he) hf0)
  unfold scalar
  refine (mul_le_mul_of_nonneg_left h₁ (BL01.mass_nonneg N)).trans ?_
  refine (mul_le_mul_of_nonneg_right (BL01.mass_le hn) (by positivity :
    0 ≤ 12.92 * CN N / log N * f)).trans ?_
  have heq : 1.000001 * N / log N * (12.92 * CN N / log N * f) =
      (1.000001 * 12.92) * H N * f := by
    unfold H
    ring
  rw [heq]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by norm_num) (P13.hpos (above hn)).le) hf0

theorem count_band (N i : ℕ) :
    J12a.bandCount N i = ∑ q ∈ J12a.band N i, S14.count N q := by
  rw [BL14.bandCount_eq]
  unfold BL14.hits
  rw [sum_comm]
  exact sum_congr rfl fun q _ => by rw [sum_boole,S14.count]

theorem band (hn : threshold ≤ N) (he : Even N)
    (hi : i < 16)
    (hu : ∀ q ∈ J12a.band N i, (q:ℝ) * Kernel53.level N ordinary D ≤ (N:ℝ)^(0.499899:ℝ))
    (hf : Kernel53.factor true N ordinary D ≤ f) (hf0 : 0 ≤ f) :
    J12a.bandCount N i ≤ (12.92002 * H N * f) * (BL09.width i:ℝ) + 3 * totalErr N := by
  let a (d : ℕ) := if d ∈ J12a.band N i then D else (N:ℝ)^(0.20539:ℝ)
  have ha : admissible N a := by
    intro d hd
    unfold a
    split
    · exact hu d (by assumption)
    · exact admissible_fixed hn d hd
  have hs : J12a.band N i ⊆ G19.late N := filter_subset _ _
  have herr := (sum_le_sum_of_subset_of_nonneg (f := excess N a) hs
    (fun _ _ _ => abs_nonneg _)).trans (Charge55.error hn he ha)
  have hp := P13.hpos (above hn)
  rw [count_band]
  refine le_trans ?_ (add_le_add
    (mul_le_mul_of_nonneg_left (BL09.band_numeric hn hi)
      (by positivity : 0 ≤ 12.92002 * H N * f)) herr)
  rw [mul_sum,← sum_add_distrib]
  refine sum_le_sum fun q hq => (Charge55.pointwise hn he (hs hq) a).trans (add_le_add ?_ le_rfl)
  have hq1 := (facts hn (hs hq)).1.one_le
  rw [show a q = D from ite_eq_left hq,mul_one_div]
  exact div_le_div_of_nonneg_right (price_cap hn he hf hf0)
    (sub_nonneg.mpr (by exact_mod_cast hq1))

end Article169.Band55
