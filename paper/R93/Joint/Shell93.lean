import A93N11
import A93N10

/-! A symmetric logarithm estimate for the narrow shell. The ordered
prime pairs already present in the inner box are removed before
charging the complementary prime count. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 3500000
open scoped Classical
namespace Article169.Shell93
open Finset Real A93N11
open A88N05 (region survivors)
open A93N10 (defect)
open B90N09 (primeMass)
variable {N : ℕ}

theorem volume (hn : threshold ≤ N) :
    0.00011571492796754957585810 * ((N:ℝ)/log N) ≤ ((shell N).card:ℝ) ∧
    ((shell N).card:ℝ) ≤ 0.00011571492796754957585811 * ((N:ℝ)/log N) := by
  have hs := nested hn
  have hc := congrArg (Nat.cast (R:=ℝ)) (card_sdiff_add_card_eq_card
    (show region (mid N) (mid N) N ⊆ region (outer N) (outer N) N from
      filter_subset_filter _ (product_subset_product hs hs)))
  rw [Nat.cast_add] at hc
  let x : ℝ := (1-0.41175)/0.41175
  let y : ℝ := (1-0.41176401384)/0.41176401384
  have hx : 0 < x := by norm_num [x]
  have hy : 0 < y := by norm_num [y]

  let z := (x-y)/(x+y)
  have hz := sum_range_sub_log_div_le (x:=z) (by norm_num [z,x,y]) 4
  rw [show (1+z)/(1-z) = x/y by unfold z; field_simp; ring,
    log_div hx.ne' hy.ne'] at hz
  norm_num [sum_range_succ,z,x,y] at hz
  have ht : 210 / log N ≤ 210 / 10^40 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (Grid80.tall hn)
  rw [show 210 / log N = 120 / log N + 90 / log N by ring] at ht
  obtain ⟨hl,hu⟩ := abs_le.mp hz
  have h₁ : 0.00011571492796754957585810 ≤ (2*log x - 120/log N) - (2*log y + 90/log N) := by
    unfold x y; linarith only [hl,hu,ht]
  have h₂ : (2*log x + 90/log N) - (2*log y - 120/log N) ≤ 0.00011571492796754957585811 := by
    unfold x y; linarith only [hl,hu,ht]
  have nn := div_nonneg (Nat.cast_nonneg (α:=ℝ) N) (log_natCast_nonneg N)
  have lo := A86N05.band_lower hn (a:=0.41175) le_rfl (by norm_num)
  have li := A86N05.band_lower hn (a:=0.41176401384) (by norm_num) (by norm_num)
  rw [← C89N05.region_eq_band hn le_rfl] at lo
  rw [← C89N05.region_eq_band hn (by norm_num : (0.41175:ℝ) ≤ 0.41176401384)] at li
  simp only [shell,outer,mid] at hc ⊢
  dsimp only [x,y] at h₁ h₂
  constructor
  · linarith only [mul_le_mul_of_nonneg_right h₁ nn,hc,lo,
      C89N05.region_card hn (a:=0.41176401384) (by norm_num) (by norm_num)]
  · linarith only [mul_le_mul_of_nonneg_right h₂ nn,hc,li,
      C89N05.region_card hn (a:=0.41175) le_rfl (by norm_num)]

theorem hit_bounds (hn : threshold ≤ N) (he : Even N) :
    0.0006416596414072689719305 * H N < ((hits N (shell N)).card:ℝ) ∧
    ((hits N (shell N)).card:ℝ) < 0.000925723264897430489674 * H N := by
  have h₁ := rectangle hn he (S:=strip N) (T:=outer N) sdiff_subset (Subset.refl _)
    (A88N05.band_above hn (by norm_num))
  have h₂ := rectangle hn he (nested hn) (T:=strip N) sdiff_subset (band_strip hn)
  obtain ⟨hs,hd⟩ := split_shell hn
  have hc : ((shell N).card:ℝ) =
      (region (strip N) (outer N) N).card + ((region (mid N) (strip N) N).card:ℝ) := by
    rw [hs,card_union_of_disjoint hd,Nat.cast_add]
  have hh : ((hits N (shell N)).card:ℝ) =
      (hits N (region (strip N) (outer N) N)).card +
      ((hits N (region (mid N) (strip N) N)).card:ℝ) := by
    unfold hits
    rw [hs,filter_union,card_union_of_disjoint
      (Disjoint.mono (filter_subset _ _) (filter_subset _ _) hd),Nat.cast_add]
  have hp : 0 ≤ CN N := by linarith only [Sector.cn N]
  have hl := log_natCast_nonneg N
  have lo := mul_le_mul_of_nonneg_left (volume hn).1 (show 0 ≤ L N by unfold L; positivity)
  have hi := mul_le_mul_of_nonneg_left (volume hn).2 (show 0 ≤ U N by unfold U; positivity)
  rw [hc,mul_add,show L N * (0.00011571492796754957585810 * ((N:ℝ)/log N)) =
      5.545175999999 * 0.00011571492796754957585810 * H N by unfold L H; ring] at lo
  rw [hc,mul_add,show U N * (0.00011571492796754957585811 * ((N:ℝ)/log N)) =
      (8.000033195 + 8.000033195 * (1/10^40)) * 0.00011571492796754957585811 * H N by unfold U H; ring] at hi
  rw [hh]
  constructor
  · linarith only [lo,h₁.1,h₂.1,P13.hpos (above hn)]
  · linarith only [hi,h₁.2,h₂.2,P13.hpos (above hn)]


theorem inner_live (hn : threshold ≤ N) :
    A93N10.live N ⊆ survivors (mid N) (mid N) N := by
  have hN : (1:ℝ) ≤ N := by exact_mod_cast (show 1 < N from above hn).le
  have h : A90N09.Coupled.band N ⊆ mid N := by
    intro r hr
    obtain ⟨h₀,h₁,h₂⟩ := mem_filter.mp hr
    exact mem_filter.mpr ⟨h₀,h₁,(rpow_le_rpow_of_exponent_le hN
      (by norm_num [A90N09.edge] : (0.41176401384:ℝ) ≤ A90N09.edge)).trans_lt h₂⟩
  exact (filter_subset _ _).trans (filter_subset_filter _ (filter_subset_filter _
    (product_subset_product h h)))

theorem prime_cap (hn : threshold ≤ N) :
    (((survivors (outer N) (outer N) N \ survivors (mid N) (mid N) N).card):ℝ) +
      2 * ((A93N10.hits N).card:ℝ) ≤ 2 * (D b170 N:ℝ) + 2 * defect N := by
  have hs : survivors (mid N) (mid N) N ⊆ survivors (outer N) (outer N) N :=
    filter_subset_filter _ (filter_subset_filter _ (product_subset_product (nested hn) (nested hn)))
  have hc := Nat.cast_le (α:=ℝ) |>.mpr
    ((card_sdiff_add_card_eq_card hs).le.trans (outer_card N))
  push_cast at hc
  have hl : primeMass N ≤ ((survivors (mid N) (mid N) N).card:ℝ) := by
    rw [A93N10.mass_card]
    exact Nat.cast_le.mpr (card_le_card (inner_live hn))
  linarith only [hc,hl,A93N10.gap_identity hn]

theorem partition (hn : threshold ≤ N) :
    ((excess N).card:ℝ) ≤ ((hits N (shell N)).card:ℝ) ∧
    ((hits N (shell N)).card:ℝ) + 2 * (A93N10.hits N).card ≤
      (excess N).card + 2 * (D b170 N:ℝ) + 2 * defect N + H N / 10^99 := by
  let P := survivors (outer N) (outer N) N \ survivors (mid N) (mid N) N
  constructor
  · apply Nat.cast_le.mpr
    apply card_le_card
    intro x hx
    obtain ⟨hc,hi⟩ := mem_sdiff.mp hx
    obtain ⟨hh,_,hf⟩ := mem_filter.mp hc
    have hb := (mem_sdiff.mp hh).1
    rw [← base_eq hn] at hb
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hb,fun h ↦ hi (mem_inter.mpr ⟨hc,h⟩)⟩,hf⟩
  have hs : hits N (shell N) ⊆ (excess N ∪ P) ∪ Product85.tiny N 1 := by
    intro x hx
    obtain ⟨hx,hf⟩ := mem_filter.mp hx
    obtain ⟨ho,hi⟩ := mem_sdiff.mp hx
    have hb := ho
    rw [base_eq hn] at hb
    by_cases ht : N-x.1*x.2 ≤ 1
    · exact mem_union_right _ (mem_filter.mpr ⟨hb,ht⟩)
    apply mem_union_left
    by_cases hp : (N-x.1*x.2).Prime
    · exact mem_union_right _ (mem_sdiff.mpr ⟨mem_filter.mpr ⟨ho,hp⟩,
        fun h ↦ hi (mem_filter.mp h).1⟩)
    exact mem_union_left _ (mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_sdiff.mpr
      ⟨hb,fun h ↦ hp (mem_filter.mp h).2⟩,lt_of_not_ge ht,hf⟩,fun h ↦ hi (mem_inter.mp h).2⟩)
  have hc := Nat.cast_le (α:=ℝ) |>.mpr ((card_le_card hs).trans
    ((card_union_le _ _).trans (Nat.add_le_add (card_union_le _ _) (Product85.tiny_le N 1))))
  push_cast at hc
  unfold P at hc
  linarith only [hc,prime_cap hn,A92N20.four_small hn,P13.hpos (above hn)]


theorem interval (hn : threshold ≤ N) (he : Even N) :
    0.00064165964140726897193 * H N + 2 * (A93N10.hits N).card <
      ((excess N).card:ℝ) + 2 * (D b170 N:ℝ) ∧
    ((excess N).card:ℝ) < 0.000925723264897430489674 * H N := by
  obtain ⟨a,b⟩ := hit_bounds hn he
  obtain ⟨c,d⟩ := partition hn
  exact ⟨by linarith only [a,d,(A93N10.defect_bounds hn).2,P13.hpos (above hn)],c.trans_lt b⟩

theorem sufficient (hn : threshold ≤ N) (he : Even N)
    (h : ((excess N).card:ℝ) ≤ 0.00063478112540726897193 * H N +
      2 * (A93N10.hits N).card) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  linarith only [h,(interval hn he).1]

#print axioms volume
#print axioms interval
#print axioms sufficient
end Article169.Shell93
