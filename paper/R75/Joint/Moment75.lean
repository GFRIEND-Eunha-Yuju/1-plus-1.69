import R71A12
import R70A16

/-! Lower sieve on the 001 triples alone. The upper price is taken
on exactly the same family, before any distribution loss is added. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000
open scoped Classical
namespace Article169.Moment75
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


open private Article169.R71A12.family Article169.R71A12.dual
  Article169.R71A12.level_range from R71A12
open private Article169.R70A16.cover Article169.R70A16.scaled
  Article169.R70A16.num10 from R70A16
open private Article169.BQ14.moment from Route60.Q14

private def marked (N : ℕ) :=
  (Article169.BQ14.rows (J12a.band N 1) (J12a.band N 0)).image Article169.BQ14.pack

private theorem sub (N : ℕ) : J12a.band N 1 ⊆ other N := by
  rw [Article169.BQ01.other_eq]
  exact subset_union_left

private theorem dis (N : ℕ) : Disjoint (J12a.band N 1) (J12a.band N 0) :=
  (Article169.BQ14.apart N).symm.mono_left (sub N)

private theorem incl (N : ℕ) : marked N ⊆ Article169.R71A12.family N :=
  image_mono Article169.BQ14.pack (product_subset_product (sub N) (Subset.refl ((J12a.band N 0).powersetCard 2)))

private theorem subset (N : ℕ) : marked N ⊆ (early N).powersetCard 3 :=
  Article169.BQ14.support ((sub N).trans (Article169.BQ14.side_sub N))
    (Article169.BQ14.first N) (dis N)

private theorem reciprocal (hn : threshold ≤ N) :
    0.00227825663004233 ≤ ∑ t ∈ marked N, 1 / ((modulus t).totient : ℝ) := by
  have hd := dis N
  have hm : 0.129356020 ≤ Z10.mass (J12a.band N 1) := BD11.band1 hn
  refine le_trans (by norm_num : (0.00227825663004233:ℝ) ≤ 0.129356020 * 0.0176122969)
    ((mul_le_mul hm (BD11.pair00 hn) (by norm_num) (by linarith only [hm])).trans_eq ?_)
  rw [marked,sum_image (Article169.BQ14.unique hd),Article169.BQ14.rows,sum_product,
    Z10.mass,Z10.layer,sum_mul]
  refine sum_congr rfl fun q hq ↦ ?_
  rw [mul_sum]
  refine sum_congr rfl fun u hu ↦ ?_
  have pq := BD05.early_prime N q (Article169.BQ14.side_sub N (sub N hq))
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

private theorem prices (hn : threshold ≤ N) (he : Even N) :
    0.00936324720795 * H N ≤ ∑ t ∈ marked N, Dual69.lowerPrice N t := by
  have hprice : 2.84971579 * (T09.X N * Q11.density (small N ordinary)) *
      (∑ t ∈ marked N, 1 / ((modulus t).totient : ℝ)) ≤
      (∑ t ∈ marked N, Dual69.lowerPrice N t) + 1.6 * ∑ t ∈ marked N, BG17.main N t := by
    rw [mul_sum,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun t ht ↦ ?_
    have hc := mul_nonneg (div_nonneg (BL01.mass_nonneg N)
      (Nat.cast_nonneg (modulus t).totient : (0:ℝ) ≤ _)) (positive_density he ordinary).le
    have hf : 2.84971579 ≤ Kernel53.factor false N ordinary (BE07.radius N t) +
        1.6 * Kernel53.factor true N ordinary (BE07.radius N t) := by
      obtain ⟨hl,hu⟩ := Article169.R71A12.level_range hn (incl N ht)
      simp only [Kernel53.factor,Bool.false_eq_true,ite_false,ite_true]
      exact Article169.R71A12.dual hl hu
    have h := mul_le_mul_of_nonneg_left hf hc
    unfold Dual69.lowerPrice BG17.main Ideal53.price
    convert h using 1 <;> ring
  have hx := mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  have h := mul_le_mul_of_nonneg_left (reciprocal hn)
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 2.84971579) hx)
  have hu : (∑ t ∈ marked N, BG17.main N t) ≤ 0.046502305868881 * H N :=
    Article169.R70A16.scaled hn he
      (Article169.R70A16.cover hn (by decide : 1 < 3))
      (Article169.R70A16.cover hn (by decide : 0 < 3)) (dis N)
      Article169.R70A16.num10 (by norm_num) (by norm_num)
  linarith only [h,hprice,hu,BG08.base_lower hn he,P13.hpos (above hn)]

theorem mixed_lower (hn : threshold ≤ N) (he : Even N) :
    0.00936324720795 * H N - 3 * totalErr N ≤ Fine66.tri N 1 0 := by
  have herr : (∑ t ∈ marked N, BG08.loss N (BE07.radius N) t) ≤ 3 * totalErr N := by
    rw [show (3:ℝ) = 1 + 2 by norm_num]
    refine BM17.mixed_abs_sum (D := BE07.radius N) hn ?_
      (fun _ ht ↦ BG17.support hn (subset N ht)) false (by norm_num)
      (fun _ _ ↦ BL17.beta_le_two hn he _ _)
    intro t ht
    obtain ⟨l,_,hl⟩ := Article169.BG17.fits hn (subset N ht)
    exact ⟨l,hl⟩
  change _ ≤ Article169.BQ14.moment N (J12a.band N 1) (J12a.band N 0)
  rw [Article169.BQ14.transpose ((sub N).trans (Article169.BQ14.side_sub N))
    (Article169.BQ14.first N) (dis N)]
  refine le_trans (sub_le_sub (prices hn he) herr) ?_
  rw [← sum_sub_distrib]
  refine sum_le_sum fun t _ ↦ le_trans ?_
    (Test53.tests hn he (by norm_num [ordinary] : 0 < ordinary) (modulus t) (BE07.radius N t)).1
  rw [BG08.loss,sub_le_comm,abs_sub_comm]
  exact le_abs_self _


#print axioms mixed_lower
end Article169.Moment75
