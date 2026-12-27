import Strong66

/-! A lower sieve for the third binomial moment of first-band incidences.
Use a common level before summing over the three distinct prime divisors. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 6000000
open scoped Classical
namespace Article169.Triple67
open Finset Real Sift Charge55 Duo55 GoldbachBelowTwo.Sieve
open private Article169.BG17.fits Article169.BG17.edge_le from Route57.G17
open private Article169.BG08.constant_lower from Route57.G08
open private Article169.BM17.in_early from Route57.M17
variable {N p : ℕ} {t : Finset ℕ}

def window (N : ℕ) := (J12a.band N 0).powersetCard 3
def radius0 (N : ℕ) := (N:ℝ)^(0.184899:ℝ)

private theorem lev (hn : threshold ≤ N) :
    Kernel53.level N ordinary (radius0 N) = radius0 N :=
  max_eq_right (rpow_le_rpow_of_exponent_le
    (by exact_mod_cast (show 1 < N from above hn).le : (1:ℝ) ≤ N)
    (by norm_num [ordinary] : ordinary ≤ (0.184899:ℝ)))

theorem support (hn : threshold ≤ N) (ht : t ∈ window N) :
    (modulus t:ℝ) * Kernel53.level N ordinary (radius0 N) ≤ (N:ℝ)^(0.499899:ℝ) := by
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp ht
  have h : (modulus t:ℝ) ≤ (N:ℝ)^(0.315:ℝ) := by
    have he : (0.315:ℝ) = Range52.edge (0+1) * (t.card:ℝ) := by
      rw [hc]
      norm_num [Range52.edge,Tables.edges,List.getD]
    rw [modulus, Nat.cast_prod, he, rpow_mul_natCast (Nat.cast_nonneg N),← prod_const]
    exact prod_le_prod₀ (fun _ _ ↦ Nat.cast_nonneg _) fun _ hp ↦
      Article169.BG17.edge_le hn (hs hp) (by decide)
  rw [lev hn,radius0]
  refine (mul_le_mul_of_nonneg_right h (by positivity)).trans ?_
  rw [← rpow_add (zero_lt_one.trans hN)]
  norm_num

private theorem factor (hn : threshold ≤ N) :
    0.1966 ≤ Kernel53.factor false N ordinary (radius0 N) := by
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have hp := zero_lt_one.trans hN
  have hs : log (Kernel53.level N ordinary (radius0 N)) / log (Core53.z N ordinary) =
      2.12448951 := by
    rw [lev hn,radius0,Core53.z,log_rpow hp,log_rpow hp,
      div_eq_iff (mul_pos (by norm_num [ordinary]) (log_pos hN)).ne']
    unfold ordinary
    ring
  have hl : 0.1173 ≤ log (2.12448951 - 1) := by
    let x := (0.12448951:ℝ) / 2.12448951
    have h := sum_range_le_log_div (show 0 ≤ x by norm_num [x])
      (show x < 1 by norm_num [x]) 3
    rw [show (1+x)/(1-x) = 2.12448951 - 1 by norm_num [x]] at h
    norm_num [x,sum_range_succ] at h
    norm_num
    linarith only [h]
  have h := mul_le_mul Article169.BG08.constant_lower hl (by norm_num) cBuchstab_pos.le
  simp only [Kernel53.factor, Bool.false_eq_true, ite_false, hs]
  rw [buchstabf_eq_on_2_4 _ (by norm_num) (by norm_num)]
  rw [le_sub_iff_add_le, le_div_iff₀ (by norm_num)]
  linarith only [h,Positive54.eps_small]

theorem reciprocal (hn : threshold ≤ N) :
    0.00110183797 ≤ Z10.layer (J12a.band N 0) 3 := by
  have pr (p : ℕ) (hp : p ∈ J12a.band N 0) := BD05.early_prime N p (Article169.BM17.in_early hp)
  have h₀ (p : ℕ) (hp : p ∈ J12a.band N 0) : 0 ≤ Z13.a p :=
    div_nonneg zero_le_one (sub_nonneg.mpr (by exact_mod_cast (pr p hp).one_le))
  have h₁ (p : ℕ) (hp : p ∈ J12a.band N 0) : Z13.a p ≤ 1/10^9 := by
    have hL := K15.huge hn
    have hb := (I17.late_range hn (mem_filter.mp (mem_filter.mp (Article169.BM17.in_early hp)).1).1).1
    unfold V04.size ordinary at hb
    rw [le_div_iff₀ (by linarith only [hL] : 0 < log N)] at hb
    have hlog := log_le_sub_one_of_pos (show (0:ℝ) < p by exact_mod_cast (pr p hp).pos)
    exact one_div_le_one_div_of_le (by norm_num) (by linarith only [hlog,hb,hL])
  have hu : Z10.mass (J12a.band N 0) ≤ 0.187682164 := by
    refine le_trans (BL09.band_numeric hn (by decide : 0 < 16)) ?_
    norm_num [BL09.width,List.getD]
  have hl : 0.187682162 ≤ Z10.mass (J12a.band N 0) := BD11.band0 hn
  have hsq : (∑ p ∈ J12a.band N 0, (Z13.a p)^2) ≤ 1/10^9 * 0.187682164 := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ) ≤ 1/10^9))
    rw [Z10.mass,mul_sum]
    refine sum_le_sum fun p hp ↦ ?_
    rw [sq]
    exact mul_le_mul_of_nonneg_right (h₁ p hp) (h₀ p hp)
  have hcube : 0 ≤ ∑ p ∈ J12a.band N 0, (Z13.a p)^3 :=
    sum_nonneg fun p hp ↦ pow_nonneg (h₀ p hp) _
  have h := mul_le_mul hu hsq (sum_nonneg fun _ _ ↦ sq_nonneg _) (by norm_num)
  linarith only [BM17.reciprocal_exact _ pr,h,hcube,pow_le_pow_left₀ (by norm_num) hl 3]

theorem triples (hn : threshold ≤ N) (he : Even N) :
    0.0027949 * H N - 3 * totalErr N ≤ Base58.triples N := by
  have hsub : window N ⊆ (early N).powersetCard 3 := by
    intro t ht
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp ht
    exact mem_powersetCard.mpr ⟨fun _ hp ↦ Article169.BM17.in_early (hs hp),hc⟩
  have herr : (∑ t ∈ window N, BG08.loss N (fun _ ↦ radius0 N) t) ≤ 3 * totalErr N := by
    rw [show (3:ℝ) = 1 + 2 by norm_num]
    refine BM17.mixed_abs_sum (D := fun _ ↦ radius0 N) hn ?_ (fun _ ht ↦ support hn ht)
      false (by norm_num) (fun _ _ ↦ BL17.beta_le_two hn he _ _)
    intro t ht
    obtain ⟨l,_,hl⟩ := Article169.BG17.fits hn (hsub ht)
    exact ⟨l,hl⟩
  rw [Base58.triples,BM17.anchor_eq]
  refine le_trans (b := (∑ t ∈ window N, Ideal53.price false N (modulus t) ordinary
    (radius0 N) (T09.X N)) - ∑ t ∈ window N, BG08.loss N (fun _ ↦ radius0 N) t)
    (sub_le_sub ?_ herr) ?_
  swap
  · rw [← sum_sub_distrib]
    refine sum_le_sum fun t _ ↦ le_trans ?_
      (Test53.tests hn he (by norm_num [ordinary] : 0 < ordinary) (modulus t) (radius0 N)).1
    rw [BG08.loss,sub_le_comm,abs_sub_comm]
    exact le_abs_self _
  · have hP := P13.hpos (above hn)
    have hX := mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
    have h := mul_le_mul (BG08.base_lower hn he) (factor hn) (by norm_num) hX
    have hx := mul_le_mul h (reciprocal hn) (by norm_num)
      (mul_nonneg hX (le_trans (by norm_num) (factor hn)))
    refine le_trans (by linarith only [hP] : (0.0027949:ℝ) * H N ≤
      12.9023388 * H N * 0.1966 * 0.00110183797) (hx.trans ?_)
    rw [Z10.layer,mul_sum]
    refine le_of_eq (sum_congr rfl fun t _ ↦ ?_)
    unfold Ideal53.price
    ring

#print axioms triples
end Article169.Triple67

