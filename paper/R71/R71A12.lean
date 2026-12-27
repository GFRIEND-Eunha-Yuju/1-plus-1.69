import Coupled69
import Route60.Q01
import Route60.Q03
import Route60.Q13
import Route60.Q04

/-! Lower sieve on the full mixed family 00i, i = 1,2. Each unordered pair
of anchors receives one mark outside band zero. Count the same mark in
the discarded normalized rows, where it cannot belong to either active rank. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000
open scoped Classical
namespace Article169.R71A12
open Finset Filter Real Sift Duo55 Charge55 GoldbachBelowTwo.Sieve Anchor57 Base59
open Base60 (other off missed)
open private Article169.BQ14.rows Article169.BQ14.pack Article169.BQ14.unique
  Article169.BQ14.first Article169.BQ14.side_sub Article169.BQ14.apart
  Article169.BQ14.support Article169.BQ14.missed_main Article169.BQ14.mainSum
  Article169.BQ14.missed_eq Article169.BQ14.transpose from Route60.Q14
open private Article169.BQ01.other_eq from Route60.Q01
open private Article169.BG17.fits from Route57.G17
open private Article169.BG08.constant_lower from Route57.G08
open private Article169.R66A01.constant_lower from R66A01
attribute [local irreducible] Mertens52.eps
variable {N p r : ℕ} {t : Finset ℕ}

private def family (N : ℕ) :=
  (Article169.BQ14.rows (other N) (J12a.band N 0)).image Article169.BQ14.pack

private theorem subset (N : ℕ) : family N ⊆ (early N).powersetCard 3 :=
  Article169.BQ14.support (Article169.BQ14.side_sub N) (Article169.BQ14.first N)
    (Article169.BQ14.apart N).symm

private theorem reciprocal (hn : threshold ≤ N) :
    0.00436087244933 ≤ ∑ t ∈ family N, 1 / ((modulus t).totient : ℝ) := by
  have hd := (Article169.BQ14.apart N).symm
  have hm : 0.247603846 ≤ Z10.mass (other N) := by
    have dis : Disjoint (J12a.band N 1) (J12a.band N 2) := by
      refine disjoint_left.mpr fun q h₁ h₂ ↦ ?_
      exact (by decide : (1:ℕ) ≠ 2) ((mem_filter.mp h₁).2.symm.trans (mem_filter.mp h₂).2)
    rw [Article169.BQ01.other_eq,Z10.mass,sum_union dis]
    linarith only [BD11.band1 hn,BD11.band2 hn]
  refine le_trans (by norm_num : (0.00436087244933:ℝ) ≤ 0.247603846 * 0.0176122969)
    ((mul_le_mul hm (BD11.pair00 hn) (by norm_num) (by linarith only [hm])).trans_eq ?_)
  rw [family,sum_image (Article169.BQ14.unique hd),Article169.BQ14.rows,sum_product,
    Z10.mass,Z10.layer,sum_mul]
  refine sum_congr rfl fun q hq ↦ ?_
  rw [mul_sum]
  refine sum_congr rfl fun u hu ↦ ?_
  have pq := BD05.early_prime N q (mem_sdiff.mp hq).1
  have sub := (mem_powersetCard.mp hu).1
  have nq : q ∉ u := fun h ↦ disjoint_left.mp hd hq (sub h)
  have co : Nat.Coprime q (modulus u) := by
    refine Nat.coprime_prod_right_iff.mpr fun a ha ↦ ?_
    exact (Nat.coprime_primes pq (BD05.early_prime N a
      (Article169.BQ14.first N (sub ha)))).mpr (fun h ↦ nq (h.symm ▸ ha))
  change _ = 1 / ((modulus (insert q u)).totient : ℝ)
  rw [show modulus (insert q u) = q * modulus u from prod_insert nq,
    Nat.totient_mul co,Nat.totient_prime pq,Nat.cast_mul,Nat.cast_sub pq.one_le,Nat.cast_one]
  simp only [one_div,mul_inv]

/-- The marked prime costs at least 0.105 in the exponent. -/
private theorem level_range (hn : threshold ≤ N) (ht : t ∈ family N) :
    let s := log (Kernel53.level N ordinary (BE07.radius N t)) / log (Core53.z N ordinary)
    0 < s ∧ s ≤ 2.5374 := by
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have h0 := zero_lt_one.trans hN
  have lo : (N:ℝ) ^ (0.105 + ordinary * 2) ≤ (modulus t:ℝ) := by
    obtain ⟨⟨q,u⟩,hx,rfl⟩ := mem_image.mp ht
    obtain ⟨hq,hu⟩ := mem_product.mp hx
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp hu
    have nq : q ∉ u := fun h ↦ disjoint_left.mp (Article169.BQ14.apart N) (hs h) hq
    have ql : (N:ℝ) ^ (0.105:ℝ) ≤ q := by
      obtain ⟨he,hnq⟩ := mem_sdiff.mp hq
      have hv : Tables.level N q ≠ 0 := fun e ↦ hnq (mem_filter.mpr ⟨(mem_filter.mp he).1,e⟩)
      rw [ne_eq,Q01.level_zero_iff] at hv
      change ¬ V04.size N q < 21/200 at hv
      have hq0 : 0 < (q:ℝ) := by exact_mod_cast (BD05.early_prime N q he).pos
      rw [← log_le_log_iff (by positivity) hq0,log_rpow h0]
      exact (le_div_iff₀ (log_pos hN)).mp (by norm_num [V04.size] at hv ⊢; exact hv)
    change _ ≤ (modulus (insert q u):ℝ)
    rw [modulus,prod_insert nq,Nat.cast_mul,rpow_add h0]
    refine mul_le_mul ql ?_ (by positivity) (by positivity)
    rw [show (2:ℝ) = (u.card:ℝ) by rw [hc]; norm_num,
      Nat.cast_prod,rpow_mul_natCast (Nat.cast_nonneg N),← prod_const]
    refine prod_le_prod₀ (fun _ _ ↦ by positivity) fun q hq ↦ ?_
    exact Nat.ceil_le.mp (F18.mem_late.mp (mem_filter.mp (mem_filter.mp (hs hq)).1).1).2.1
  have hm : 0 < (modulus t:ℝ) := lt_of_lt_of_le (by positivity) lo
  have right : Kernel53.level N ordinary (BE07.radius N t) ≤
      (N:ℝ) ^ (0.499899 - (0.105 + ordinary * 2)) := by
    apply le_of_mul_le_mul_left _ hm
    refine (BG17.support hn (subset N ht)).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right lo (by positivity))
    rw [← rpow_add h0,add_sub_cancel]
  have hZ : 0 < ordinary * log N := mul_pos (by norm_num [ordinary]) (log_pos hN)
  have left : (N:ℝ) ^ ordinary ≤ Kernel53.level N ordinary (BE07.radius N t) := le_max_left _ _
  have ha := log_le_log (by positivity) left
  have hb := log_le_log (lt_of_lt_of_le (by positivity) left) right
  rw [log_rpow h0] at ha hb
  dsimp only [Core53.z]
  rw [log_rpow h0,div_le_iff₀ hZ]
  refine ⟨div_pos (hZ.trans_le ha) hZ,?_⟩
  unfold ordinary at hb hZ ⊢
  linarith only [hb,hZ]

private theorem chord {s : ℝ} (hl : 2 ≤ s) (hu : s ≤ 2.5374) :
    0.8 * s - 1.6 ≤ log (s-1) := by
  have he : 0.42992 ≤ log (1.5374:ℝ) := by
    let x := (0.5374:ℝ) / 2.5374
    have h := sum_range_le_log_div (show 0 ≤ x by norm_num [x]) (by norm_num [x]) 4
    rw [show (1+x)/(1-x) = 1.5374 by norm_num [x]] at h
    norm_num [x,sum_range_succ] at h
    linarith only [h]
  let a := (s-2)/0.5374
  have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr hl) (by norm_num)
  have hb : 0 ≤ 1-a := by
    apply sub_nonneg.mpr
    exact (div_le_iff₀ (by norm_num : (0:ℝ) < 0.5374)).mpr (by linarith only [hu])
  have h := strictConcaveOn_log_Ioi.concaveOn.2
    (show (1.5374:ℝ) ∈ Set.Ioi 0 by norm_num) (show (1:ℝ) ∈ Set.Ioi 0 by norm_num)
    ha hb (by ring)
  simp only [smul_eq_mul,log_one,mul_zero,add_zero] at h
  rw [show a * 1.5374 + (1-a) * 1 = s-1 by unfold a; ring] at h
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left he ha).trans h)
  unfold a
  exact le_of_eq (by ring)

private theorem dual {s : ℝ} (hs : 0 < s) (hu : s ≤ 2.5374) :
    2.84971579 ≤ buchstabf cBuchstab s - 25000 * Mertens52.eps +
      1.6 * (buchstabF cBuchstab s + 25000 * Mertens52.eps) := by
  have hp : 0 ≤ 25000 * Mertens52.eps := by rw [S12.preGen_error]; positivity
  rw [buchstabF_on_zero_three _ hs (by linarith only [hu])]
  suffices h : 2.84971579 ≤ buchstabf cBuchstab s + 1.6 * (cBuchstab / s) by
    linarith only [h,hp]
  have hK : (2.84971579 : ℝ) ≤ 0.8 * 3.56214474 := by norm_num
  by_cases hl : 2 ≤ s
  · rw [buchstabf_eq_on_2_4 _ hl (by linarith only [hu]),← mul_div_assoc,← add_div,
      le_div_iff₀ hs]
    have hKs := mul_le_mul_of_nonneg_right hK hs.le
    linarith only [mul_le_mul_of_nonneg_left (chord hl hu) cBuchstab_pos.le,
      mul_le_mul_of_nonneg_right Article169.R66A01.constant_lower hs.le,hKs]
  · rw [buchstabf_le_two _ (le_of_not_ge hl),zero_add,← mul_div_assoc,le_div_iff₀ hs]
    have hsprime : s < 2 := lt_of_not_ge hl
    have hlt := mul_lt_mul_of_pos_left hsprime (by norm_num : (0:ℝ) < 2.84971579)
    have hc := mul_le_mul_of_nonneg_left Article169.R66A01.constant_lower
      (by norm_num : (0:ℝ) ≤ 1.6)
    have hK2 : (2.84971579 : ℝ) * 2 ≤ 1.6 * 3.56214474 := by norm_num
    linarith only [hlt,hc,hK2]

private theorem prices (hn : threshold ≤ N) (he : Even N) :
    0.01228265 * H N ≤ ∑ t ∈ family N, Dual69.lowerPrice N t := by
  have hprice : 2.84971579 * (T09.X N * Q11.density (small N ordinary)) *
      (∑ t ∈ family N, 1 / ((modulus t).totient : ℝ)) ≤
      (∑ t ∈ family N, Dual69.lowerPrice N t) + 1.6 * ∑ t ∈ family N, BG17.main N t := by
    rw [mul_sum,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun t ht ↦ ?_
    have hc := mul_nonneg (div_nonneg (BL01.mass_nonneg N)
      (Nat.cast_nonneg (modulus t).totient : (0:ℝ) ≤ _)) (positive_density he ordinary).le
    have hf : 2.84971579 ≤ Kernel53.factor false N ordinary (BE07.radius N t) +
        1.6 * Kernel53.factor true N ordinary (BE07.radius N t) := by
      obtain ⟨hl,hu⟩ := level_range hn ht
      simp only [Kernel53.factor,Bool.false_eq_true,ite_false,ite_true]
      exact dual hl hu
    have h := mul_le_mul_of_nonneg_left hf hc
    unfold Dual69.lowerPrice BG17.main Ideal53.price
    convert h using 1 <;> ring
  have hx := mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  have h := mul_le_mul_of_nonneg_left (reciprocal hn)
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 2.84971579) hx)
  have hu : (∑ t ∈ family N, BG17.main N t) ≤ 0.092536179463 * H N :=
    Article169.BQ14.missed_main hn he
  linarith only [h,hprice,hu,BG08.base_lower hn he,P13.hpos (above hn)]

/-- Both mixed bands are summed before applying the single distribution error budget. -/
theorem mixed_lower (hn : threshold ≤ N) (he : Even N) :
    0.01228265 * H N - 3 * totalErr N ≤ missed N := by
  have herr : (∑ t ∈ family N, BG08.loss N (BE07.radius N) t) ≤ 3 * totalErr N := by
    rw [show (3:ℝ) = 1 + 2 by norm_num]
    refine BM17.mixed_abs_sum (D := BE07.radius N) hn ?_
      (fun _ ht ↦ BG17.support hn (subset N ht)) false (by norm_num)
      (fun _ _ ↦ BL17.beta_le_two hn he _ _)
    intro t ht
    obtain ⟨l,_,hl⟩ := Article169.BG17.fits hn (subset N ht)
    exact ⟨l,hl⟩
  rw [Article169.BQ14.missed_eq hn,Article169.BQ14.transpose (Article169.BQ14.side_sub N)
    (Article169.BQ14.first N) (Article169.BQ14.apart N).symm]
  refine le_trans (sub_le_sub (prices hn he) herr) ?_
  rw [← sum_sub_distrib]
  refine sum_le_sum fun t _ ↦ le_trans ?_
    (Test53.tests hn he (by norm_num [ordinary] : 0 < ordinary) (modulus t) (BE07.radius N t)).1
  rw [BG08.loss,sub_le_comm,abs_sub_comm]
  exact le_abs_self _
