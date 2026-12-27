import Finish67
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! Use a chord of log to turn the upper integral for the first band
into a lower bound for the opposite sieve at the same variable level. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 6500000
open scoped Classical
namespace Article169.Dual69
open Finset Real Sift Duo55 Charge55 GoldbachBelowTwo.Sieve
open private Article169.BG17.fits Article169.BG17.edge_le from Route57.G17
open private Article169.BG08.constant_lower from Route57.G08
open private Article169.BM17.in_early from Route57.M17
attribute [local irreducible] Mertens52.eps
variable {N : ℕ} {t : Finset ℕ}

theorem chord {s : ℝ} (hl : 2.12448951 ≤ s) (hu : s ≤ 2.74383951) :
    0.7084203 * s - 1.3877025 ≤ log (s-1) := by
  have ha : 0.11732916 ≤ log (1.12448951:ℝ) := by
    let x := (0.12448951:ℝ)/2.12448951
    have h := sum_range_le_log_div (show 0 ≤ x by norm_num [x]) (by norm_num [x]) 4
    rw [show (1+x)/(1-x) = 1.12448951 by norm_num [x]] at h
    norm_num [x,sum_range_succ] at h
    linarith only [h]
  have hb : 0.55608929 ≤ log (1.74383951:ℝ) := by
    let x := (0.74383951:ℝ)/2.74383951
    have h := sum_range_le_log_div (show 0 ≤ x by norm_num [x]) (by norm_num [x]) 7
    rw [show (1+x)/(1-x) = 1.74383951 by norm_num [x]] at h
    norm_num [x,sum_range_succ] at h
    linarith only [h]
  let a := (2.74383951-s)/0.61935
  let b := (s-2.12448951)/0.61935
  have ap : 0 ≤ a := div_nonneg (sub_nonneg.mpr hu) (by norm_num)
  have bp : 0 ≤ b := div_nonneg (sub_nonneg.mpr hl) (by norm_num)
  have h := strictConcaveOn_log_Ioi.concaveOn.2
    (show (1.12448951:ℝ) ∈ Set.Ioi 0 by norm_num)
    (show (1.74383951:ℝ) ∈ Set.Ioi 0 by norm_num)
    ap bp (by unfold a b; ring)
  simp only [smul_eq_mul] at h
  rw [show a * 1.12448951 + b * 1.74383951 = s-1 by unfold a b; ring] at h
  refine le_trans ?_ ((add_le_add (mul_le_mul_of_nonneg_left ha ap)
    (mul_le_mul_of_nonneg_left hb bp)).trans h)
  unfold a b
  norm_num at hl hu ⊢
  linarith only [hl,hu]

theorem dual {s : ℝ} (hl : 2.12448951 ≤ s) (hu : s ≤ 2.74383951) :
    2.523495 + (25000 * Mertens52.eps) ≤
    buchstabf cBuchstab s + 1.3877025 * (buchstabF cBuchstab s + 25000 * Mertens52.eps) := by
  have hs : 0 < s := by linarith only [hl]
  have hp : 0 ≤ 25000 * Mertens52.eps := by rw [S12.preGen_error]; positivity
  have h : 2.523495 ≤ cBuchstab * log (s-1) / s + 1.3877025 * (cBuchstab / s) := by
    rw [← mul_div_assoc, ← add_div, le_div_iff₀ hs]
    linarith only [mul_le_mul_of_nonneg_left (chord hl hu) cBuchstab_pos.le,
      mul_le_mul_of_nonneg_right Article169.BG08.constant_lower hs.le,hs]
  rw [buchstabf_eq_on_2_4 _ (by linarith only [hl]) (by linarith only [hu]),
    buchstabF_on_zero_three _ hs (by linarith only [hu])]
  linarith only [h,hp]

private theorem early (ht : t ∈ Triple67.window N) : t ∈ (Duo55.early N).powersetCard 3 := by
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp ht
  exact mem_powersetCard.mpr ⟨fun _ hp ↦ Article169.BM17.in_early (hs hp),hc⟩

theorem range_level (hn : threshold ≤ N) (ht : t ∈ Triple67.window N) :
    let s := log (Kernel53.level N ordinary (BE07.radius N t)) / log (Core53.z N ordinary)
    2.12448951 ≤ s ∧ s ≤ 2.74383951 := by
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have h0 := zero_lt_one.trans hN
  have low : (N:ℝ) ^ (ordinary * 3) ≤ (modulus t:ℝ) := by
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp ht
    rw [show ordinary * 3 = ordinary * (t.card:ℝ) by rw [hc];norm_num,modulus,Nat.cast_prod,
      rpow_mul_natCast (Nat.cast_nonneg N),← prod_const]
    refine prod_le_prod₀ (fun _ _ ↦ by positivity) fun p hp ↦ ?_
    have h := (F18.mem_late.mp (mem_filter.mp (mem_filter.mp
      (Article169.BM17.in_early (hs hp))).1).1).2.1
    exact Nat.ceil_le.mp h
  have hm : 0 < (modulus t:ℝ) := lt_of_lt_of_le (by positivity) low
  have left : (N:ℝ) ^ (0.184899:ℝ) ≤ Kernel53.level N ordinary (BE07.radius N t) := by
    refine le_trans ?_ (le_max_right _ _)
    rw [BE07.radius,le_div_iff₀ hm,mul_comm]
    exact (mul_le_mul_of_nonneg_left (le_max_right _ _) hm.le).trans (Triple67.support hn ht)
  have right : Kernel53.level N ordinary (BE07.radius N t) ≤
      (N:ℝ) ^ (0.499899 - ordinary * 3) := by
    apply le_of_mul_le_mul_left _ hm
    refine (BG17.support hn (early ht)).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right low (by positivity))
    rw [← rpow_add h0,add_sub_cancel]
  have hZ : 0 < ordinary * log N := mul_pos (by norm_num [ordinary]) (log_pos hN)
  have ha := log_le_log (by positivity) left
  have hb := log_le_log (lt_of_lt_of_le (by positivity) left) right
  rw [log_rpow h0] at ha hb
  dsimp only [Core53.z]
  rw [log_rpow h0,le_div_iff₀ hZ,div_le_iff₀ hZ]
  unfold ordinary at ha hb ⊢
  constructor <;> linarith only [ha,hb]

theorem factors (hn : threshold ≤ N) (ht : t ∈ Triple67.window N) :
    2.523495 ≤ Kernel53.factor false N ordinary (BE07.radius N t) +
      1.3877025 * Kernel53.factor true N ordinary (BE07.radius N t) := by
  obtain ⟨hl,hu⟩ := range_level hn ht
  simp only [Kernel53.factor,Bool.false_eq_true,ite_false,ite_true]
  linarith only [dual hl hu]

def lowerPrice (N : ℕ) (t : Finset ℕ) :=
  Ideal53.price false N (modulus t) ordinary (BE07.radius N t) (T09.X N)

theorem prices (hn : threshold ≤ N) (he : Even N) :
    2.523495 * (T09.X N * Q11.density (small N ordinary)) * Z10.layer (J12a.band N 0) 3 ≤
    (∑ t ∈ Triple67.window N, lowerPrice N t) +
    1.3877025 * ∑ t ∈ Triple67.window N, BG17.main N t := by
  rw [Z10.layer,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun t ht ↦ ?_
  have hc := mul_nonneg (div_nonneg (BL01.mass_nonneg N)
    (Nat.cast_nonneg (modulus t).totient : (0:ℝ) ≤ _)) (positive_density he ordinary).le
  have h := mul_le_mul_of_nonneg_left (factors hn ht) hc
  unfold lowerPrice BG17.main Ideal53.price
  convert h using 1 <;> ring

theorem main (hn : threshold ≤ N) (he : Even N) :
    0.00706758677476 * H N ≤ ∑ t ∈ Triple67.window N, lowerPrice N t := by
  have hx := mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  have h := mul_le_mul_of_nonneg_left (Triple67.reciprocal hn)
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 2.523495) hx)
  have hp := prices hn he
  unfold Triple67.window at hp ⊢
  linarith only [h,hp,R66A10.main000 hn he,BG08.base_lower hn he,P13.hpos (above hn)]

theorem triples (hn : threshold ≤ N) (he : Even N) :
    0.00706758677476 * H N - 3 * totalErr N ≤ Base58.triples N := by
  have herr : (∑ t ∈ Triple67.window N, BG08.loss N (BE07.radius N) t) ≤ 3 * totalErr N := by
    rw [show (3:ℝ) = 1 + 2 by norm_num]
    refine BM17.mixed_abs_sum (D := BE07.radius N) hn ?_ (fun _ ht ↦ BG17.support hn (early ht))
      false (by norm_num) (fun _ _ ↦ BL17.beta_le_two hn he _ _)
    intro t ht
    obtain ⟨l,_,hl⟩ := Article169.BG17.fits hn (early ht)
    exact ⟨l,hl⟩
  rw [Base58.triples,BM17.anchor_eq]
  refine le_trans (sub_le_sub (main hn he) herr) ?_
  rw [← sum_sub_distrib]
  refine sum_le_sum fun t _ ↦ le_trans ?_
    (Test53.tests hn he (by norm_num [ordinary] : 0 < ordinary) (modulus t) (BE07.radius N t)).1
  rw [BG08.loss,sub_le_comm,abs_sub_comm]
  exact le_abs_self _

end Article169.Dual69

#print axioms Article169.Dual69.chord
#print axioms Article169.Dual69.dual
#print axioms Article169.Dual69.range_level
#print axioms Article169.Dual69.factors
#print axioms Article169.Dual69.prices
#print axioms Article169.Dual69.main
#print axioms Article169.Dual69.triples
