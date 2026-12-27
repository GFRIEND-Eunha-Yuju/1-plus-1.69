import Side75A11
import Side75A04
import Side75A18

/-! The ordered projection is injective even off the clean set. Localize
the first prime, charge half the ordered collisions, and bound the excess
at multiplicity four or higher by the fourth binomial moment. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000
open scoped Classical
namespace Article169.Next75A11
open Finset Sift Charge55 R70A01 Anchor57
open private Article169.BP03.shape from Route59.P03
open private Article169.R70A01.unique from R70A01
open private Article169.BQ19.rows from Route60.Q19
open private Article169.R66A13.weighted_pairs from R66A13
open private Article169.BN16.length_le from Route58.N16
variable {N p r : ℕ} {x : ℕ × ℕ}

def low (N : ℕ) := (panel N).filter fun x ↦ V04.size N x.1 < 0.09
def anchors (N : ℕ) := (J12a.band N 0).filter fun r ↦ V04.size N r < 0.09
def w (N r : ℕ) : ℝ := if r ∈ anchors N then 1 else 0
def pool (N : ℕ) := (low N).biUnion (BP03.orderedHits N)
def ordered (N : ℕ) := ∑ x ∈ low N, BP03.orderedActual N x

theorem ordered_eq (N : ℕ) : ordered N = ((pool N).card : ℝ) := by
  have hd : Set.PairwiseDisjoint (↑(low N) : Set (ℕ × ℕ)) (BP03.orderedHits N) := by
    intro x hx y hy he
    exact disjoint_left.mpr fun p hp hq ↦ he
      (Article169.R70A01.unique (mem_filter.mp hx).1 hp (mem_filter.mp hy).1 hq)
  rw [pool,card_biUnion hd,Nat.cast_sum]
  rfl

theorem true_anchor (hp : p ∈ pool N) :
    p ∈ V20.survivors N ∧ ∃ r ∈ anchors N, start N p = {r} := by
  obtain ⟨x,hx,hh⟩ := mem_biUnion.mp hp
  obtain ⟨hm,hu⟩ := mem_filter.mp hx
  have hr := (mem_product.mp (mem_filter.mp (mem_filter.mp hm).1).1).1
  exact ⟨(mem_filter.mp (mem_filter.mp (mem_filter.mp hh).1).1).1,
    x.1,mem_filter.mpr ⟨hr,hu⟩,(Article169.BP03.shape (mem_filter.mp hm).1 hh).2⟩

private theorem weight (N r : ℕ) : 0 ≤ w N r ∧ w N r ≤ 1 := by
  unfold w
  split <;> norm_num

theorem isolation (hn : threshold ≤ N) :
    ordered N + 0.5 * (∑ x ∈ Anchor57.pairs N 0, w N x.1 * Anchor57.actual N x) ≤
      (∑ r ∈ J12a.band N 0, w N r * S14.count N r) + 2 * Quartic70.fourth N := by
  have h₁ : (∑ r ∈ J12a.band N 0, w N r * S14.count N r) =
      ∑ p ∈ V20.survivors N, ∑ r ∈ start N p, w N r := by
    simp only [start, sum_filter]
    rw [sum_comm (s := V20.survivors N)]
    refine sum_congr rfl fun r _ ↦ ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
    rfl
  have h₂ : (∑ x ∈ Anchor57.pairs N 0, w N x.1 * Anchor57.actual N x) =
      ∑ p ∈ V20.survivors N, ∑ x ∈ (start N p).offDiag, w N x.1 := by
    rw [sum_congr rfl (fun x hx ↦ congrArg (w N x.1 * ·) (BM13.actual_of_pair hx))]
    simp only [mul_sum, mul_ite, mul_one, mul_zero]
    rw [sum_comm]
    refine sum_congr rfl fun p _ ↦ ?_
    have h : (Anchor57.pairs N 0).filter (fun x ↦ x.1 ∣ N-p ∧ x.2 ∣ N-p) =
        (start N p).offDiag := by
      ext x
      simp only [Anchor57.pairs, start, mem_filter, mem_product, mem_offDiag]
      tauto
    rw [← sum_filter, h]
  have h₃ : ordered N = ∑ p ∈ V20.survivors N, if p ∈ pool N then (1:ℝ) else 0 := by
    rw [ordered_eq,sum_boole]
    have eq : (V20.survivors N).filter (· ∈ pool N) = pool N := by
      ext p
      exact mem_filter.trans ⟨And.right,fun hp ↦ ⟨(true_anchor hp).1,hp⟩⟩
    rw [eq]
  rw [h₁,h₂,h₃,Quartic70.fourth,mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun p hp ↦ ?_
  let t := start N p
  have hdiag : (∑ x ∈ t.offDiag, w N x.1) = ((t.card-1:ℕ):ℝ) * ∑ r ∈ t, w N r := by
    rw [Article169.BQ19.rows, mul_sum]
    refine sum_congr rfl fun r hr ↦ ?_
    dsimp only
    rw [sum_const, nsmul_eq_mul, card_erase_of_mem hr]
  rw [hdiag]
  by_cases ha : p ∈ pool N
  · obtain ⟨_,r,hr,he⟩ := true_anchor ha
    simp [t,he,ha,w,hr,Nat.choose]
  rw [ite_eq_right ha,zero_add]
  have hzero : 0 ≤ ∑ r ∈ t, w N r := sum_nonneg fun r _ ↦ (weight N r).1
  have hle : (∑ r ∈ t, w N r) ≤ (t.card:ℝ) := by
    simpa only [sum_const,nsmul_eq_mul,mul_one] using
      (sum_le_sum (s := t) fun r _ ↦ (weight N r).2)
  have hk : t.card ≤ 11 := by
    unfold t
    rw [BN01.card hn hp]
    exact List.count_le_length.trans (Article169.BN16.length_le hp)
  change 0.5 * (((t.card-1:ℕ):ℝ) * (∑ r ∈ t, w N r)) ≤
    (∑ r ∈ t, w N r) + 2 * (t.card.choose 4 : ℝ)
  generalize t.card = k at hk hle ⊢
  interval_cases k <;> norm_num [Nat.choose] at hle ⊢ <;> linarith only [hle,hzero]

private theorem factor (hn : threshold ≤ N) (hr : r ∈ anchors N) :
    Kernel53.factor true N ordinary (BE08.radius N r) ≤ 1.003981 := by
  have hs : (0:ℝ) ≤ (BE15.slope 0 : ℝ) := by
    exact_mod_cast (by decide +kernel : (0:ℚ) ≤ BE15.slope 0)
  have h : BE15.offset 0 + BE15.slope 0 * 0.09 ≤ (1.003981:ℚ) := by decide +kernel
  have h' := (Rat.cast_le (K := ℝ)).mpr h
  norm_num only [Rat.cast_add, Rat.cast_mul, Rat.cast_ofScientific] at h'
  refine (BE15.factor hn (by decide : 0 < 16) (mem_filter.mp hr).1).trans
    ((add_le_add le_rfl (mul_le_mul_of_nonneg_left (mem_filter.mp hr).2.le hs)).trans ?_)
  linarith only [h']

private theorem width (hn : threshold ≤ N) : (∑ r ∈ anchors N, 1 / ((r:ℝ)-1)) ≤ 0.03353148321 := by
    have hs : anchors N ⊆ G19.late N := fun _ hr ↦ (mem_filter.mp (mem_filter.mp hr).1).1
    refine le_trans (BE08.reciprocal hn (by norm_num [ordinary] : 0 < ordinary)
      (by norm_num [ordinary] : ordinary ≤ 0.09) hs ?_) ?_
    · intro r hr
      have hn' : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
      have h0 := zero_lt_one.trans hn'
      have hr' : (0:ℝ) < r := by exact_mod_cast (Prime55.facts hn (hs hr)).1.pos
      obtain ⟨ha,hb⟩ := mem_filter.mp hr
      rw [Cut.z,Cut.z,Nat.ceil_le,Nat.lt_ceil,
        ← Real.log_le_log_iff (Real.rpow_pos_of_pos h0 _) hr',
        ← Real.log_lt_log_iff hr' (Real.rpow_pos_of_pos h0 _),Real.log_rpow h0,Real.log_rpow h0]
      exact ⟨(le_div_iff₀ (Real.log_pos hn')).mp (BM19.band_size ha).1,
        (div_lt_iff₀ (Real.log_pos hn')).mp hb⟩
    · rw [← le_sub_iff_add_le,Real.log_le_iff_le_exp (by norm_num [ordinary])]
      refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 8)
      norm_num [sum_range_succ,Nat.factorial,ordinary]

theorem analytic (hn : threshold ≤ N) (he : Even N) :
    ordered N ≤ 0.40084421771 * H N + 13.8 * totalErr N := by
  have hs : anchors N ⊆ G19.late N := fun _ hr ↦ (mem_filter.mp (mem_filter.mp hr).1).1
  have hm := width hn
  have hsing := BE08.count_with hn he hs (by norm_num : (0:ℝ) ≤ 1.003981)
    (fun _ hr ↦ factor hn hr) (le_refl (∑ r ∈ anchors N, 1 / ((r:ℝ)-1)))
  have hE : (∑ r ∈ anchors N, excess N (BE08.radius N) r) ≤ 3 * totalErr N :=
    (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ ↦ abs_nonneg _)).trans
      (Charge55.error hn he (BE08.admissible hn))
  have select (g : ℕ → ℝ) :
      (∑ r ∈ J12a.band N 0, w N r * g r) = ∑ r ∈ anchors N, g r := by
    have eq : (J12a.band N 0).filter (· ∈ anchors N) = anchors N := by
      ext r
      rw [mem_filter]
      exact ⟨And.right, fun h ↦ ⟨(mem_filter.mp h).1,h⟩⟩
    simp only [w, ite_mul, one_mul, zero_mul, ← sum_filter, eq]
  have hi := isolation hn
  rw [select (S14.count N)] at hi
  have hpair := Article169.R66A13.weighted_pairs hn he (w N) (weight N)
  have eq : (∑ r ∈ J12a.band N 0, w N r / ((r:ℝ)-1)) = ∑ r ∈ anchors N, 1 / ((r:ℝ)-1) := by
    simpa only [mul_one_div] using select (fun r ↦ 1 / ((r:ℝ)-1))
  rw [eq, BE11.base] at hpair
  have hb := mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  linarith only [hi,hsing,hpair,hE,Quartic70.bound hn he,
    mul_le_mul_of_nonneg_left hm hb,Integrated56.product hn he,P13.hpos (above hn)]

/-- The side coordinate is never replaced by a common fee. The denominator
uses the actual anchor, with the first two terms of its geometric expansion. -/
def credit (N : ℕ) (x : ℕ × ℕ) :=
  Base57.pay N x.2 * (1 / 0.268 + (0.09 - V04.size N x.1) / 0.268^2)

theorem fee_credit (hx : x ∈ low N) : R70A01.fee N x + credit N x ≤ 1 := by
  obtain ⟨hp,hu⟩ := mem_filter.mp hx
  have hl := (BM19.band_size (mem_product.mp (mem_filter.mp (mem_filter.mp hp).1).1).1).1
  unfold ordinary at hl
  have hd : 0 < 0.178 + V04.size N x.1 := by linarith only [hl]
  rw [R70A01.fee,BN11.price,credit,← le_sub_iff_add_le,div_le_iff₀ hd]
  refine sub_nonneg.mp ?_
  convert mul_nonneg (mul_nonneg (BG01.pay_nonneg N x.2)
    (sq_nonneg (0.09 - V04.size N x.1))) (by norm_num : (0:ℝ) ≤ 1/0.268^2) using 1
  ring

def feeSum (N : ℕ) := ∑ x ∈ low N, R70A01.fee N x * BP03.orderedActual N x
def saved (N : ℕ) := ∑ x ∈ low N, credit N x * BP03.orderedActual N x

theorem priced (hn : threshold ≤ N) (he : Even N) :
    feeSum N + saved N ≤ 0.40084421771 * H N + 13.8 * totalErr N := by
  rw [feeSum,saved,← sum_add_distrib]
  refine le_trans ?_ (analytic hn he)
  refine sum_le_sum fun x hx ↦ ?_
  rw [← add_mul]
  exact mul_le_of_le_one_left (Nat.cast_nonneg _) (fee_credit hx)

theorem saved_nonneg (N : ℕ) : 0 ≤ saved N := by
  refine sum_nonneg fun x hx ↦ mul_nonneg ?_ (Nat.cast_nonneg _)
  exact mul_nonneg (BG01.pay_nonneg _ _) (add_nonneg (by norm_num)
    (div_nonneg (sub_nonneg.mpr (mem_filter.mp hx).2.le) (by norm_num)))

#print axioms analytic
#print axioms priced

open private Article169.BM04.price_pair from Route57.M04

/- Adapt the R70A01.injective_sieve to label two. -/
open Anchor57 in
private theorem sieve_two (hn : threshold ≤ N) (he : Even N) {T : Finset (ℕ × ℕ)}
    (ht : T ⊆ pairs N 2) (w : ℕ × ℕ → ℝ) (hw : ∀ x ∈ T, 0 ≤ w x ∧ w x ≤ 1) :
    (∑ x ∈ T, w x * Anchor57.actual N x) ≤
      15.363 * H N * (∑ x ∈ T, w x * Z13.a x.1 * Z13.a x.2) +
        3 * Charge55.totalErr N := by
  have hi : 2 < 16 := by decide
  have hcap : (BM10.cap 2 : ℝ) ≤ 1.190712 := by
    have h : BM10.cap 2 ≤ (1.190712:ℚ) := by decide +kernel
    have h' := (Rat.cast_le (K := ℝ)).mpr h
    push_cast at h'
    exact h'
  have hC : 12.902353 * H N * (BM10.cap 2 : ℝ) ≤ 15.363 * H N := by
    linarith only [mul_le_mul_of_nonneg_left hcap (P13.hpos (above hn)).le,P13.hpos (above hn)]
  have herr := distinct_error hn he hi (by decide)
  have hsub : (∑ x ∈ T, err N 2 {x.1,x.2}) ≤ Anchor57.loss N 2 :=
    sum_le_sum_of_subset_of_nonneg ht fun _ _ _ ↦ abs_nonneg _
  refine le_trans ?_ (add_le_add le_rfl (hsub.trans herr))
  rw [mul_sum,← sum_add_distrib]
  refine sum_le_sum fun x hx ↦ ?_
  obtain ⟨hm,hne⟩ := mem_filter.mp (ht hx)
  obtain ⟨hr,hs⟩ := mem_product.mp hm
  have pr := (Prime55.facts hn (mem_filter.mp hr).1).1
  have ps := (Prime55.facts hn (mem_filter.mp hs).1).1
  have ha : Anchor57.actual N x ≤
      Ideal53.price true N (modulus {x.1,x.2}) ordinary (levelD N 2) (T09.X N) +
      err N 2 {x.1,x.2} := by
    refine (Test53.tests hn he (by norm_num [ordinary] : 0 < ordinary)
      (modulus {x.1,x.2}) (levelD N 2)).2.trans ?_
    rw [add_comm,← sub_le_iff_le_add]
    exact le_abs_self _
  obtain ⟨h0,h1⟩ := hw x hx
  refine (mul_le_mul_of_nonneg_left ha h0).trans ?_
  rw [mul_add]
  refine add_le_add ?_ (mul_le_of_le_one_left (abs_nonneg _) h1)
  have hr0 : 0 ≤ Z13.a x.1 := div_nonneg zero_le_one
    (sub_nonneg.mpr (by exact_mod_cast pr.one_le))
  have hs0 : 0 ≤ Z13.a x.2 := div_nonneg zero_le_one
    (sub_nonneg.mpr (by exact_mod_cast ps.one_le))
  have hm' := Article169.BM04.price_pair hn he pr ps hne (BM10.factor hn hi) (BM10.cap0 hi)
  refine (mul_le_mul_of_nonneg_left hm' h0).trans ?_
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hC hr0) hs0) h0).trans_eq ?_
  ring

open private Article169.Side75A04.mean from Side75A04
open private Article169.Side75A18.pair from Side75A18
open private Article169.BP11.cut_iff from Route59.P11
open private Article169.BQ11.product_eq from Route60.Q11

def side (N s : ℕ) : ℝ := max 0 (V04.size N s - 187/1500)

private theorem side_lt (hn : threshold ≤ N) (hr : r ∈ J12a.band N 2) :
    V04.size N r < 0.1345 := by
  have hp := (Prime55.facts hn (mem_filter.mp hr).1).1
  rw [BD11.band_eq hn (by decide : 2 < 16),
    show Range52.edge (2+1) = 0.1345 by norm_num [Range52.edge,Tables.edges,List.getD]] at hr
  exact (Article169.BP11.cut_iff hn hp).mp
    (mem_range.mp (mem_filter.mp (mem_sdiff.mp (mem_filter.mp hr).1).1).1)

private theorem side_mean (hn : threshold ≤ N) :
    (∑ s ∈ J12a.band N 2, side N s * Z13.a s) ≤ 0.000368555 := by
  have hl : 0.07592069 ≤ Real.log (0.1345 / (187/1500)) := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    refine (Real.exp_bound' (by norm_num) (by norm_num) (n := 8) (by decide)).trans ?_
    norm_num [sum_range_succ,Nat.factorial]
  have h := Article169.Side75A04.mean hn (by norm_num : (0.01:ℝ) ≤ 187/1500)
    (by norm_num : (187:ℝ)/1500 ≤ 0.1345) (by norm_num) (S := J12a.band N 2)
    (fun _ hs ↦ ⟨(mem_filter.mp hs).1,side_lt hn hs⟩)
  refine h.trans ?_
  linarith only [hl]

def rect (N : ℕ) := anchors N ×ˢ J12a.band N 2
def front (N : ℕ) := (low N).filter fun x ↦ V04.size N x.2 < 0.1345

theorem free (hx : x ∈ low N) (hs : V04.size N x.2 ≤ 187/1500) :
    Panel74.residue N x = 0 := by
  apply Panel74.zero (mem_filter.mp hx).1
  unfold level
  linarith only [(mem_filter.mp hx).2,hs]

theorem ramp_bound (hx : x ∈ front N) :
    26.8 * Panel74.residue N x ≤ 100 * side N x.2 := by
  obtain ⟨hm,hs⟩ := mem_filter.mp hx
  obtain ⟨hp,hu⟩ := mem_filter.mp hm
  have hl := (BM19.band_size (mem_product.mp (mem_filter.mp (mem_filter.mp hp).1).1).1).1
  unfold ordinary at hl
  have hd : 0 < 0.178 + V04.size N x.1 := by linarith only [hl]
  have h : Panel74.residue N x ≤ side N x.2 / 0.268 := by
    refine max_le (div_nonneg (le_max_left _ _) (by norm_num)) ?_
    rw [R70A01.fee,R70A04.price,← sub_div,div_le_div_iff₀ hd (by norm_num)]
    unfold BN11.price Base57.pay Base57.y R70A04.share R66A12.high
    rw [max_eq_left (by linarith only [hs] : V04.size N x.2 - 0.2945 ≤ 0),
      max_eq_right (by linarith only [hs] : 0 ≤ 0.2945 - V04.size N x.2),
      max_eq_right (by norm_num : (0:ℝ) ≤ 0.2945/3 - 0)]
    have hg : V04.size N x.2 - 187/1500 ≤ side N x.2 := le_max_right _ _
    have hb : side N x.2 ≤ 0.268 := max_le (by norm_num) (by linarith only [hs])
    linarith only [hg,mul_nonneg (sub_nonneg.mpr hu.le) (sub_nonneg.mpr hb)]
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 0.268)] at h
  linarith only [h]

private theorem live (hn : threshold ≤ N) (hx : x ∈ front N)
    (hh : Panel74.residue N x ≠ 0) : x ∈ rect N := by
  obtain ⟨hm,hs⟩ := mem_filter.mp hx
  have hl : 187/1500 < V04.size N x.2 := lt_of_not_ge (fun h ↦ hh (free hm h))
  have hp := Article169.Side75A18.pair hn (mem_filter.mp hm).1 (by decide : 2 < 16)
    (by norm_num [Range52.edge,Tables.edges,List.getD]; linarith only [hl])
    (by norm_num [Range52.edge,Tables.edges,List.getD]; linarith only [hs])
  obtain ⟨ha,hb⟩ := mem_product.mp (mem_filter.mp hp).1
  exact mem_product.mpr ⟨mem_filter.mpr ⟨ha,(mem_filter.mp hm).2⟩,hb⟩

private theorem rect_bound (hn : threshold ≤ N) (he : Even N) :
    (∑ x ∈ rect N, (100 * side N x.2) * Anchor57.actual N x) ≤
      (26.8 * 0.00070843) * H N + 3 * totalErr N := by
  have ht : rect N ⊆ Anchor57.pairs N 2 := by
    rw [Article169.BQ11.product_eq N (by decide : 1 ≤ 2)]
    exact product_subset_product (filter_subset _ _) (Subset.refl _)
  refine le_trans (sieve_two hn he ht (fun x ↦ 100 * side N x.2) ?_) ?_
  · intro x hx
    have h := side_lt hn (mem_product.mp hx).2
    exact ⟨mul_nonneg (by norm_num) (le_max_left _ _),by
      unfold side
      rw [mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 100)]
      exact max_le (by norm_num) (by linarith only [h])⟩
  · have hm := mul_le_mul (width hn) (side_mean hn)
      (sum_nonneg fun s hs ↦ mul_nonneg (le_max_left _ _) (div_nonneg zero_le_one
        (sub_nonneg.mpr (by exact_mod_cast (Prime55.facts hn (mem_filter.mp hs).1).1.one_le))))
      (by norm_num)
    have eq : (∑ x ∈ rect N, 100 * side N x.2 * Z13.a x.1 * Z13.a x.2) =
        100 * ((∑ r ∈ anchors N, 1 / ((r:ℝ)-1)) *
          ∑ s ∈ J12a.band N 2, side N s * Z13.a s) := by
      rw [rect,sum_product,sum_mul_sum,mul_sum]
      refine sum_congr rfl fun r _ ↦ ?_
      rw [mul_sum]
      refine sum_congr rfl fun s _ ↦ ?_
      dsimp only [Z13.a]
      ring
    rw [eq]
    linarith only [mul_le_mul_of_nonneg_left hm (P13.hpos (above hn)).le,P13.hpos (above hn)]

/-- On the lower sides, the whole surviving post-panel fee is covered
by the first positive moment on label two. No loss on label one. -/
theorem front_bound (hn : threshold ≤ N) (he : Even N) :
    (∑ x ∈ front N, Panel74.residue N x * BP03.orderedActual N x) ≤
      0.00070843 * H N + (15/134) * totalErr N := by
  let S := (front N).filter fun x ↦ Panel74.residue N x ≠ 0
  have hsub : S ⊆ rect N := fun _ hx ↦ live hn (mem_filter.mp hx).1 (mem_filter.mp hx).2
  have eq : (∑ x ∈ S, Panel74.residue N x * BP03.orderedActual N x) =
      ∑ x ∈ front N, Panel74.residue N x * BP03.orderedActual N x := by
    refine sum_subset (filter_subset _ _) fun x hx ho ↦ ?_
    rw [show Panel74.residue N x = 0 by
      exact of_not_not (fun h ↦ ho (mem_filter.mpr ⟨hx,h⟩)),zero_mul]
  have hh : 26.8 * (∑ x ∈ S, Panel74.residue N x * BP03.orderedActual N x) ≤
      ∑ x ∈ rect N, (100 * side N x.2) * Anchor57.actual N x := by
    rw [mul_sum]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub ?_)
    · refine sum_le_sum fun x hx ↦ ?_
      rw [← mul_assoc]
      exact mul_le_mul (ramp_bound (mem_filter.mp hx).1)
        ((BP03.orderedActual_le_primeActual N x).trans (BP03.primeActual_le_actual N x))
        (Nat.cast_nonneg _) (mul_nonneg (by norm_num) (le_max_left _ _))
    · exact fun x _ _ ↦ mul_nonneg (mul_nonneg (by norm_num) (le_max_left _ _))
        ((Nat.cast_nonneg _).trans (BP03.primeActual_le_actual N x))
  rw [eq] at hh
  linarith only [hh,rect_bound hn he]

#print axioms true_anchor
#print axioms isolation
#print axioms free
#print axioms front_bound

theorem rank_three (hn : threshold ≤ N) (he : Even N) :
    R66A11.rankWeight N 3 + saved N ≤ 0.40084421771 * H N + 13.8 * totalErr N +
      ∑ x ∈ panel N with ¬ V04.size N x.1 < 0.09, R70A01.fee N x * BP03.orderedActual N x := by
  have h := R70A01.ordered hn
  rw [← sum_filter_add_sum_filter_not (panel N) (fun x ↦ V04.size N x.1 < 0.09)] at h
  have hp := priced hn he
  unfold feeSum low at hp
  linarith only [h,hp]

def restLow (N : ℕ) := ∑ x ∈ low N with ¬ V04.size N x.2 < 0.1345,
  Panel74.residue N x * BP03.orderedActual N x

/-- Choose the cheaper of two estimates for exactly the same low-anchor
rows before adjoining the disjoint remaining rows to the common panel. -/
theorem common (hn : threshold ≤ N) (he : Even N) :
    R66A11.rankWeight N 3 + R66A11.rankWeight N 4 + Panel74.surplus N + Panel74.unused N ≤
      R66A12.bill N (R70A04.price N) +
      (min (0.40084421771 * H N + 13.8 * totalErr N - saved N)
        (0.00070843 * H N + (15/134) * totalErr N + restLow N) +
        ∑ x ∈ panel N with ¬ V04.size N x.1 < 0.09,
          Panel74.residue N x * BP03.orderedActual N x) := by
  refine le_trans (Panel74.common hn) (add_le_add le_rfl ?_)
  rw [← sum_filter_add_sum_filter_not (panel N) (fun x ↦ V04.size N x.1 < 0.09)]
  refine add_le_add (le_min ?_ ?_) le_rfl
  · refine le_trans ?_ (le_sub_iff_add_le.mpr (priced hn he))
    refine sum_le_sum fun x hx ↦ mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
    have hr := (BM19.band_size (mem_product.mp
      (mem_filter.mp (mem_filter.mp (mem_filter.mp hx).1).1).1).1).1
    unfold ordinary at hr
    exact max_le (fee_bounds (mem_filter.mp hx).1).1 (sub_le_self _
      (div_nonneg (le_max_left _ _) (by linarith only [hr])))
  · rw [← sum_filter_add_sum_filter_not _ (fun x ↦ V04.size N x.2 < 0.1345)]
    exact add_le_add (front_bound hn he) le_rfl

#print axioms rank_three
#print axioms common
end Article169.Next75A11
