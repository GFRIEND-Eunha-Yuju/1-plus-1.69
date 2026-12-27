import Pair77

/-! Keep the exact excess over the two endpoint prices. Weight the
lower sieve by distance to the right endpoint before aggregating. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 18000000
open scoped Classical
namespace Article169.Gap78
open Finset Sift Base57 BQ16 Charge55 Kernel53 Ideal53 Prime55 BE11
open private Article169.A76N18.one_factor Article169.A76N18.two_factor from A76N18
open private Article169.BE11.band_error from Route56.E11
open private Article169.R66A14.mass Article169.R66A14.range_gap
  Article169.R66A14.gap Article169.R66A14.lo Article169.R66A14.avg
  Article169.R66A14.edge Article169.R66A14.width Article169.R66A14.wt from R66A14
variable {N p i : ℕ}

def distance (N i q : ℕ) := (Range52.edge (i+1)) - V04.size N q
def earn (N p i : ℕ) := ∑ q ∈ J12a.band N i with q ∣ N-p, distance N i q
def extra (N p : ℕ) := earn N p 1 + earn N p 2
def gross (N : ℕ) := ∑ p ∈ V20.survivors N, extra N p

theorem swap (N i : ℕ) :
    (∑ p ∈ V20.survivors N, earn N p i) =
    ∑ q ∈ J12a.band N i, distance N i q * S14.count N q := by
  simp only [earn,sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun r _ ↦ ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
  rfl

private theorem single (hn : threshold ≤ N) (he : Even N) (hi : i < 8)
    {c w L : ℝ} (hc : 0 ≤ c) (hw : 0 ≤ w) (hl : 0 ≤ L)
    (hf : c ≤ Kernel53.factor false N ordinary ((N:ℝ)^BD15.power i))
    (hwid : (Article169.R66A14.width i:ℝ) ≤ L)
    (hm : w ≤ ∑ d ∈ J12a.band N i, distance N i d * Z13.a d) :
    c * w * base N - L * (3 * totalErr N) ≤ ∑ p ∈ V20.survivors N, earn N p i := by
  let D := fun d => if d ∈ J12a.band N i then (N:ℝ)^BD15.power i else (N:ℝ)^(0.20539:ℝ)
  have ha : admissible N D := by
    intro d hd
    unfold D
    split
    · exact BD15.support hn (show i < 16 by omega) (by assumption)
    · exact admissible_fixed hn d hd
  let err := fun d => |test false N d ordinary (D d) (realAP N) -
      price false N d ordinary (D d) (T09.X N)|
  have hs : J12a.band N i ⊆ G19.late N := filter_subset _ _
  have herr := (sum_le_sum_of_subset_of_nonneg (f:=err) hs
    (fun _ _ _ => abs_nonneg _)).trans (Article169.BE11.band_error hn he D ha)
  have hp := (mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le)
  have hx : c * w * base N ≤ (base N * Kernel53.factor false N ordinary ((N:ℝ)^BD15.power i)) *
      (∑ d ∈ J12a.band N i, distance N i d * Z13.a d) := by
    rw [mul_comm _ (base N),← mul_assoc]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hf hp) hm hw (mul_nonneg hp (hc.trans hf))
  rw [swap]
  refine (sub_le_sub hx (mul_le_mul_of_nonneg_left herr hl)).trans ?_
  rw [mul_sum,mul_sum,← sum_sub_distrib]
  refine sum_le_sum fun d hd ↦ ?_
  have hg : 0 ≤ distance N i d ∧ distance N i d ≤ L := by
    obtain ⟨h₁,h₂⟩ := Article169.R66A14.range_gap hi hd
    exact ⟨h₁,h₂.trans hwid⟩
  have pr := (facts hn (hs hd)).1
  have heq : price false N d ordinary (D d) (T09.X N) =
      base N * Kernel53.factor false N ordinary ((N:ℝ)^BD15.power i) * Z13.a d := by
    rw [price, Nat.totient_prime pr,Nat.cast_sub pr.one_le,Nat.cast_one,base,Z13.a,
      show D d = (N:ℝ)^BD15.power i from ite_eq_left hd]
    ring
  have hy : price false N d ordinary (D d) (T09.X N) - err d ≤ S14.count N d := by
    rw [Prime55.count_eq]
    refine le_trans ?_ (Test53.tests hn he (by norm_num [ordinary] : 0 < ordinary) d (D d)).1
    unfold err
    rw [sub_le_comm,abs_sub_comm]
    exact le_abs_self _
  rw [heq] at hy
  linarith only [mul_le_mul_of_nonneg_left hy hg.1,
    mul_le_mul_of_nonneg_right hg.2 (show 0 ≤ err d from abs_nonneg _)]

private theorem moment (hn : threshold ≤ N) (hi : i < 8) {l a : ℝ}
    (ha : 0 ≤ a) (hl : (Article169.R66A14.lo i : ℝ) = l)
    (hv : (Article169.R66A14.avg i : ℝ) = a) :
    a * l ≤ ∑ d ∈ J12a.band N i, distance N i d * Z13.a d := by
  obtain ⟨_,h,_,hw⟩ := Article169.R66A14.mass hn hi
  rw [hl] at h
  rw [hv] at hw
  exact (mul_le_mul_of_nonneg_left h ha).trans hw

theorem lower (hn : threshold ≤ N) (he : Even N) :
    0.02375140749420776459 * (H N + 0.999999999999 * (H N / Real.log N)) -
      0.0885 * totalErr N ≤ gross N := by
  have h₁ := single hn he (by decide : 1 < 8) (by norm_num : (0:ℝ) ≤ 0.990329)
    (by norm_num : (0:ℝ) ≤ 0.00740626 * 0.129356020) (by norm_num : (0:ℝ) ≤ 0.0145)
    (Article169.A76N18.one_factor hn)
    (by norm_num [Article169.R66A14.width,Article169.R66A14.edge,Tables.edges,List.getD])
    (moment hn (by decide : 1 < 8) (by norm_num)
      (by norm_num [Article169.R66A14.lo,BL09.width,List.getD])
      (by norm_num [Article169.R66A14.avg,List.getD]))
  have h₂ := single hn he (by decide : 2 < 8) (by norm_num : (0:ℝ) ≤ 0.986453)
    (by norm_num : (0:ℝ) ≤ 0.007647773 * 0.118247826) (by norm_num : (0:ℝ) ≤ 0.015)
    (Article169.A76N18.two_factor hn)
    (by norm_num [Article169.R66A14.width,Article169.R66A14.edge,Tables.edges,List.getD])
    (moment hn (by decide : 2 < 8) (by norm_num)
      (by norm_num [Article169.R66A14.lo,BL09.width,List.getD])
      (by norm_num [Article169.R66A14.avg,List.getD]))
  unfold gross extra
  rw [sum_add_distrib]
  unfold base at h₁ h₂
  have hp := P13.hpos (above hn)
  linarith only [h₁,h₂,hp,R71A08.base_tight hn he,div_nonneg hp.le (Real.log_natCast_nonneg N)]

#print axioms lower
end Article169.Gap78
