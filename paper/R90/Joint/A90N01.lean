import Tight89
import B89N01
import B89N19
import B89N17
import B89N04

/-! R90. Use the full signed account on b=0 and the two different
switches. Each part of the panel credit is spent only once. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 5500000
open scoped Classical
namespace Article169.A90N01
open Finset Real Charge55
open Cut87 (bill)
open A88N10 (target)
open B89N01 (bonus rankReturn)
open Close86 (gap)
variable {N p : ℕ}

def carry (N : ℕ) := bonus N - rankReturn N + A88N19.exterior N +
  0.089 * B89N05.waste N + 0.00006244271969 * (H N / log N)

theorem carry_nn (hn : threshold ≤ N) : 0 ≤ carry N := by
  have hx : 0 ≤ A88N19.exterior N := add_nonneg (A88N08.outside_nn hn)
    (mul_nonneg (by norm_num) (A78N17.plus_nonneg N))
  unfold carry
  linarith only [(B89N01.bonus_ge hn).2,hx,B89N05.waste_nn hn,
    div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)]

theorem credit (hn : threshold ≤ N) (he : Even N) :
    0.000553319249163718 * H N + rankReturn N + carry N < Panel87.credit N := by
  rw [Panel87.credit,A88N02.credit_identity hn,carry]
  linarith only [B89N01.negative_floor hn he,A88N19.outside_floor hn he,
    B89N05.credit_floor hn he]

theorem zero_net (hn : threshold ≤ N) (he : Even N) :
    bill N (A88N01.zero N) - Panel87.credit N + rankReturn N +
      carry N + Tight89.margin N < 0.396869142750836282 * H N := by
  change bill N (target N) - _ + _ + _ + _ < _
  linarith only [credit hn he,Tight89.zero hn he]

theorem sector (hn : threshold ≤ N) (he : Even N) :
    bill N (A88N01.zero N) - Panel87.credit N + rankReturn N <
      0.396869142750836282 * H N := by
  linarith only [zero_net hn he,carry_nn hn,Tight89.margin_nn N]

theorem survivor (hn : threshold ≤ N) (he : Even N) :
    0.091919505838061502 * H N + rankReturn N + carry N +
      A88N14.unusedError N + Tight89.extra N <
    bill N (target N) + bill N (Volume88.sideRows N) + 0.178 * gap N := by
  have h := Tight89.survivor hn he
  rw [Bill88.net,Volume88.split hn,Bill88.reserve] at h
  linarith only [h,credit hn he]

open GoldbachBelowTwo.Sieve GoldbachBelowTwo.Sieve.Linear GoldbachBelowTwo.Lower170 GoldbachBelowTwo.Lower170.Wire
open C86N10 (big partners)
open A88N10 (box price actual events Idx box_nn data bounds injective)
open B89N05 (payment weight)
open B89N05.Triangle (Good baseline big_band)
open C86N05 (rem W strip)
open private Article169.B89N05.Flex.small_pairs from B89N05
open private Article169.B89N10.actual_charge from B89N10

/-- The actual upper-sieve value, including nonsifted returns.
The weight here uses exponent 0.166666 on the remainder. -/
def refundAt (N : ℕ) (x : ℕ × ℕ) : ℝ :=
  if (rem N x).Prime then 0 else payment N (weight N) x

def returned (N m : ℕ) := ∑ q ∈ partners N m, refundAt N (m,q)

theorem nonnegative (hn : threshold ≤ N) {m q : ℕ} (hq : q ∈ partners N m) :
    0 ≤ refundAt N (m,q) := by
  have h : (m,q) ∈ A88N05.region {m} (big N) N :=
    mem_filter.mpr ⟨mem_product.mpr ⟨mem_singleton_self _,(mem_filter.mp hq).1⟩,
      (mem_filter.mp hq).2⟩
  unfold refundAt
  split
  · exact le_rfl
  exact le_trans (by unfold siftInd; split <;> norm_num) (B89N05.Flex.dominates _ _ hn h)

/-- Positive discrepancies are taken after adding the nonprime
payments. The short-prime exception is charged on the same subset. -/
theorem funded (hn : threshold ≤ N) (he : Even N) {S : Finset ℕ} (hs : Good N S) :
    ∑ m ∈ S, (actual N m + returned N m - baseline N m) ≤ H N / 10^99 := by
  have hc : B89N05.Flex.Compatible S (big N) N := by
    intro q hq
    refine ⟨fun m hm => (hs m hm).2.2 q hq,?_⟩
    intro t ht
    obtain ⟨h,hl⟩ := mem_filter.mp ht
    exact (B89N05.Flex.eligible hn (mem_filter.mp h).2
      (by linarith only [hl,log_natCast_nonneg N])).2 q hq
  have hr : S ⊆ Ioc (Product85.w N) N :=
    fun m hm => mem_Ioc.mpr ⟨(hs m hm).1,(hs m hm).2.1⟩
  have hsw := B89N05.Flex.switched S _ hn he (big_band N) hr hc
  have ht := Article169.B89N05.Flex.small_pairs S _ hn hr (big_band N)
  let R := A88N05.region S (big N) N
  have hi : (∑ m ∈ S, (actual N m + returned N m)) ≤
      (∑ x ∈ R, payment N (weight N) x) +
      (((A88N05.survivors S (big N) N).filter fun x => rem N x ≤ B89N05.z N).card:ℝ) := by
    rw [A88N05.survivors,filter_filter,← sum_boole]
    unfold R
    rw [← sum_add_distrib,A88N05.region,sum_filter,sum_product]
    refine sum_le_sum fun m hm => ?_
    simp only
    rw [← sum_filter,actual,events,← sum_boole,returned,← sum_add_distrib]
    refine sum_le_sum fun q hq => ?_
    have h : (m,q) ∈ R := mem_filter.mpr
      ⟨mem_product.mpr ⟨hm,(mem_filter.mp hq).1⟩,(mem_filter.mp hq).2⟩
    have h0 : 0 ≤ payment N (weight N) (m,q) :=
      le_trans (by unfold siftInd; split <;> norm_num) (B89N05.Flex.dominates _ _ hn h)
    unfold refundAt
    by_cases hp : (rem N (m,q)).Prime
    · rw [ite_eq_left hp]
      by_cases hz : rem N (m,q) ≤ B89N05.z N
      · rw [ite_eq_left (And.intro hp hz)]
        split <;> linarith only [h0]
      have h1 := B89N05.Flex.prime_eq S (big N) hn (mem_filter.mpr ⟨h,hp⟩) (lt_of_not_ge hz)
      rw [h1]
      split_ifs <;> norm_num
    have hp' : ¬ (N-m*q).Prime := hp
    rw [ite_eq_right hp,ite_eq_right (fun h => hp' h.1 : ¬ ((N-m*q).Prime ∧ A86N09.z N < N-m*q)),
      ite_eq_right (fun h => hp h.1 : ¬ ((rem N (m,q)).Prime ∧ rem N (m,q) ≤ B89N05.z N))]
    simp only [zero_add,add_zero,le_refl]
  have eq : (R.card:ℝ) = ∑ m ∈ S, ((partners N m).card:ℝ) := by
    unfold R
    rw [A88N05.region,← sum_boole,sum_product]
    exact sum_congr rfl fun m _ => by rw [sum_boole]; rfl
  have hn0 : 0 ≤ CN N := by linarith only [Sector.cn N]
  have hu : (8.000033195 + 8.000033195 * (1/10^40)) * CN N / log N ≤
      8.000033196 * CN N / log N :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) hn0)
      (log_natCast_nonneg N)
  unfold baseline
  rw [sum_sub_distrib,← mul_sum,← eq]
  unfold R at *
  linarith only [hi,hsw,ht,P13.hpos (above hn),
    mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg (α:=ℝ) (A88N05.region S (big N) N).card)]

def crossFee (N : ℕ) := ∑ i ∈ box N, price N i *
  max (baseline N (A88N10.prod i) - actual N (A88N10.prod i)) (returned N (A88N10.prod i))

theorem fee_weighted (hn : threshold ≤ N) (he : Even N) :
    (∑ i ∈ box N, price N i * actual N (A88N10.prod i)) + crossFee N ≤
      (∑ i ∈ box N, price N i * baseline N (A88N10.prod i)) + H N / 10^99 := by
  let d (i : Idx) := actual N (A88N10.prod i) + returned N (A88N10.prod i) -
    baseline N (A88N10.prod i)
  let S := (box N).filter fun i => 0 < d i
  have hs : S ⊆ box N := filter_subset _ _
  have h := funded hn he (S:=S.image A88N10.prod)
    (fun m hm => B89N05.Triangle.ready hn m (image_mono A88N10.prod hs hm))
  rw [sum_image ((injective N).mono (show (↑S : Set Idx) ⊆ ↑(box N) from hs))] at h
  apply sub_le_iff_le_add'.mp
  rw [crossFee,← sum_add_distrib,← sum_sub_distrib]
  refine le_trans ?_ h
  unfold S
  rw [sum_filter]
  refine sum_le_sum fun i hi => ?_
  obtain ⟨_,_,_,_,h1,h2,h3,h4⟩ := data hi
  obtain ⟨_,hp,_⟩ := bounds h1 h2 h3 h4
  change price N i ≤ 1 at hp
  rw [← mul_add,← mul_sub]
  by_cases hx : 0 < d i
  · rw [ite_eq_left hx,max_eq_right (by unfold d at hx; linarith only [hx])]
    exact mul_le_of_le_one_left hx.le hp
  rw [ite_eq_right hx,max_eq_left (by unfold d at hx; linarith only [hx])]
  exact le_of_eq (by ring)

theorem cross_nn (hn : threshold ≤ N) : 0 ≤ crossFee N :=
  sum_nonneg fun _ hi => mul_nonneg (box_nn hi)
    (le_max_of_le_right (sum_nonneg fun _ hq => nonnegative hn hq))

open A88N10 (ys ker W_nn volume)
theorem charge (hn : threshold ≤ N) (he : Even N) :
    bill N (target N) + crossFee N ≤ (8.000033196 * 1.00002) * H N * volume N + H N / 10^98 := by
  have hp := P13.hpos (above hn)
  have h := sum_le_sum (s:=box N) (fun _ h => B89N05.Triangle.pointwise hn h)
  rw [← mul_sum] at h
  conv_rhs at h => rw [A88N10.box,sum_sigma]
  have hi : (∑ r ∈ strip N 0.16935 0.2945, ∑ s ∈ ys N r,
      W N r * (W N s * ker (V04.size N r) (V04.size N s))) ≤ volume N := by
    refine sum_le_sum fun r hr => ?_
    rw [← mul_sum]
    apply mul_le_mul_of_nonneg_left _ (W_nn _ _)
    refine sum_le_sum_of_subset_of_nonneg (filter_subset _ _) ?_
    intro s hs _
    obtain ⟨_,ha,hb⟩ := mem_filter.mp hr
    obtain ⟨_,hl,hu⟩ := mem_filter.mp hs
    obtain ⟨hf,_,hz,hx,hy⟩ := bounds ha hb hl hu
    exact mul_nonneg (W_nn _ _) (div_nonneg hf (mul_nonneg (mul_pos hx hy).le (by linarith)))
  have hm := h.trans (mul_le_mul_of_nonneg_left hi (by positivity))
  linarith only [hp,hm,fee_weighted hn he,Article169.B89N10.actual_charge hn,Product86.cutoff_small hn]

theorem switched (hn : threshold ≤ N) (he : Even N) :
    bill N (target N) + crossFee N ≤ 0.397422462 * H N := by
  have hp := P13.hpos (above hn)
  linarith only [charge hn he,hp,mul_le_mul_of_nonneg_left (A88N10.volume_bound hn) hp.le]

/-- Every high b=0 row contributes its full magnitude to the half-price
bound, since the medium-pair account is not used on this branch. -/
theorem rank_recovery (hn : threshold ≤ N) :
    B89N01.fullRank N ≤ B89N15.unmarked N := by
  have hs : B89N01.high N ⊆ A88N08.zeros N := by
    intro p hp
    obtain ⟨hf,hb,_⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨hf,hb⟩
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (f:=fun p => max (-C86N02.row N p) 0) hs (fun _ _ _ => le_max_right _ _))
  refine sum_le_sum fun p hp => ?_
  obtain ⟨hf,hb,_⟩ := mem_filter.mp hp
  rw [← B89N01.high_identity hn hf hb]
  exact le_max_left _ _

def residualRows (N : ℕ) := B89N15.other N \ C86N04.four N

theorem half (hn : threshold ≤ N) (he : Even N) :
    Close87.left N + B89N15.retained N + B89N04.changeBack N +
      0.089 * (residualRows N).card ≤ bill N (target N) + 0.440692158745486861 * H N := by
  have heq := Nat.cast_add (R:=ℝ) (residualRows N).card (C86N04.four N).card
  unfold residualRows at heq
  rw [card_sdiff_add_card_eq_card (B89N15.quartic_sub hn)] at heq
  have hs := B89N17.split_peak hn he
  unfold Close87.net at hs
  unfold residualRows
  linarith only [hs,B89N17.separate hn,B89N15.all_three hn he,
    B89N04.four_identity N,B89N04.half_cost hn he,heq]

section Curvature
open V04 (size)
open A88N10 (c mid lowerLine lowerArea foot top inner eps row quad den num integral)
variable {x y a b l : ℝ}

/-- Two errors of the affine majorant have complementary zeros.
We keep a common curvature lower bound before integrating. -/
lemma sharpen (ha : 0.16935 ≤ x) (hb : x ≤ c) (hl : 0.225 ≤ l) (hl' : 0.45-x ≤ l)
    (hu : l ≤ y) (hy : y ≤ c) :
    ker x y ≤ lowerLine x l y - 4.25*(c-l)^2 := by
  have hx : 0 < x := by linarith
  have hx' : 0 < 1-x := by unfold c at hb; linarith
  have hxy : 0 < 1-x-y := by unfold c at *; linarith
  have hxl : 0 < 1-x-l := by linarith
  have hxc : 0 < 1-x-c := by unfold c at *; linarith
  have hy' : 0 < y := by linarith
  have hm : 0 < mid l := by unfold mid c; linarith
  have h0 : x*(1-x) ≤ 0.21 := by
    unfold c at hb
    linarith only [mul_nonneg (show 0 ≤ 0.3-x by linarith) (show 0 ≤ 0.7-x by linarith)]
  have h1 : 17 * (x*(1-x)*((1-x-l)*(1-x-c)*(1-x-y))) ≤ 0.589 := by
    have h := mul_le_mul h0 (mul_le_mul (mul_le_mul
      (by linarith : 1-x-l ≤ 0.55) (by unfold c; linarith : 1-x-c ≤ 0.54)
      hxc.le (by norm_num)) (by linarith : 1-x-y ≤ 0.55) hxy.le (by norm_num))
      (by positivity) (by norm_num)
    linarith only [h]
  have h2 : 17 * (x*(1-x)*((mid l)^2*y)) ≤ 0.411-x := by
    have h := mul_le_mul h0 (mul_le_mul (pow_le_pow_left₀ hm.le
      (show mid l ≤ 0.295 by unfold mid c; unfold c at hy; linarith) 2)
      (show y ≤ 0.295 by unfold c at hy; linarith) hy'.le (by norm_num))
      (by positivity) (by norm_num)
    unfold c at hb
    linarith only [h,hb]
  have e : lowerLine x l y - ker x y =
      (0.589 / (x*(1-x)*((1-x-l)*(1-x-c)*(1-x-y)))) * ((y-l)*(c-y)) +
      ((0.411-x) / (x*(1-x)*((mid l)^2*y))) * (mid l-y)^2 := by
    rw [lowerLine,ker,A88N10.fee,min_eq_right (by unfold c at hy; linarith)]
    field_simp
    ring
  rw [le_sub_comm,e]
  refine le_trans (le_of_eq ?_) (add_le_add
    (mul_le_mul_of_nonneg_right ((le_div_iff₀ (by positivity)).mpr h1)
      (mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hy)))
    (mul_le_mul_of_nonneg_right ((le_div_iff₀ (by positivity)).mpr h2) (sq_nonneg _)))
  unfold mid
  ring

lemma sharper_low (hn : threshold ≤ N) (ha : 0.16935 ≤ x) (hb : x ≤ c)
    (hl : l = foot x) :
    (∑ s ∈ strip N l c, W N s * ker x (size N s)) ≤ lowerArea x l - 4.25*(c-l)^3 + eps*100 := by
  obtain ⟨hl0,hlc,hc⟩ := A88N10.domain ha hb
  rw [← hl] at hl0 hlc
  have hx : 0 < x := by linarith
  have hx' : 0 < 1-x := by unfold c at hb; linarith
  have hxc : 0 < 1-x-c := by unfold c at *; linarith
  have hxl : 0 < 1-x-l := by linarith
  have hm : 0 < mid l := by unfold mid c; linarith
  have hl1 : 0.45-x ≤ l := (le_max_right _ _).trans hl.ge
  let g (y : ℝ) := lowerLine x l y - 4.25*(c-l)^2
  have hnn : 0 ≤ g l := by
    refine le_trans ?_ (sharpen ha hb hl0 hl1 le_rfl hlc)
    have hf := (bounds ha hb hl.ge (hlc.trans hc)).1
    exact div_nonneg hf (mul_nonneg (mul_nonneg hx.le (by linarith)) hxl.le)
  have hmax : lowerLine x l c ≤ 100 := by
    rw [lowerLine,div_le_iff₀ (mul_pos hx hx')]
    have hyy : 0 ≤ (0.411-x)*((2*mid l-c)/(mid l)^2) := by
      apply mul_nonneg
      · unfold c at hb; linarith
      exact div_nonneg (by unfold mid; linarith) (sq_nonneg _)
    have h1 : (1-x-l-c+c)/((1-x-l)*(1-x-c)) ≤ 3 := by
      rw [sub_add_cancel,div_le_iff₀ (mul_pos hxl hxc)]
      have he : 0 ≤ 3*(1-x-c)-1 := by unfold c at *; linarith
      linarith only [mul_nonneg hxl.le he]
    linarith only [hyy,h1,mul_le_mul ha (show 0.7 ≤ 1-x by unfold c at hb; linarith)
      (by norm_num) hx.le]
  have hg : g c ≤ 100 := (sub_le_self (lowerLine x l c) (show 0 ≤ 4.25*(c-l)^2 by positivity)).trans hmax
  let F (y : ℝ) := (y-l) * (g y + g l)/2
  have h := A88N10.rise hn (by linarith only [hl0] : 0.10 ≤ l) hlc g F hnn (by
    intro u v hu huv hv
    have hmono : lowerLine x l u ≤ lowerLine x l v := by
      unfold lowerLine
      apply div_le_div_of_nonneg_right _ (by positivity)
      apply sub_le_sub
      · exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by linarith) (by positivity))
          (by norm_num)
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by linarith) (sq_nonneg _))
        (by unfold c at hb; linarith)
    have hmg : g u ≤ g v := sub_le_sub hmono le_rfl
    refine ⟨hmg,?_⟩
    have he : F v-F u = (v-u)*(g v + g u)/2 := by
      unfold F g lowerLine
      ring
    rw [he]
    linarith only [mul_le_mul_of_nonneg_left hmg (sub_nonneg.mpr huv)])
  refine (sum_le_sum fun s hs => mul_le_mul_of_nonneg_left
    (sharpen ha hb hl0 hl1 (mem_filter.mp hs).2.1 (mem_filter.mp hs).2.2) (W_nn _ _)).trans
      (h.trans (add_le_add ?_ (mul_le_mul_of_nonneg_left hg (by norm_num [eps]))))
  apply le_of_eq
  unfold F g lowerArea lowerLine mid
  ring


lemma precise (hn : threshold ≤ N) (ha : 0.16935 ≤ x) (hb : x ≤ c) :
    inner N x ≤ row x - 4.25*(c-foot x)^3 := by
  obtain ⟨_,hl,hr⟩ := A88N10.domain ha hb
  refine (A88N10.cut_sum N _ hl hr (fun _ hs => A88N10.inner_nn N ha hb hs)).trans ?_
  refine (add_le_add (sharper_low hn ha hb rfl) (A88N10.high_integral hn ha hb)).trans_eq ?_
  unfold row
  ring

lemma down (hn : threshold ≤ N) (ha : 0.10 ≤ a) (hab : a ≤ b)
    {u v w : ℝ} (hu : 0 ≤ quad a u v w b) (hv : v ≤ 0) (hw : 0 ≤ w) :
    (∑ r ∈ strip N a b, W N r * quad a u v w (size N r)) ≤
       u*(b-a)+v*(b-a)^2/2-w*(b-a)^3/3+eps*u := by
  let F := fun x => u*(x-a)+v*(x-a)^2/2-w*(x-a)^3/3
  refine (A88N10.fall hn ha hab (quad a u v w) F hu ?_).trans_eq (by unfold F quad; ring)
  intro i j hi hij hj
  unfold quad F
  constructor
  · linarith only [mul_nonpos_of_nonpos_of_nonneg hv (sub_nonneg.mpr hij),
        mul_nonneg hw (mul_nonneg (sub_nonneg.mpr hij) (show 0 ≤ j+i-2*a by linarith))]
  linarith only [mul_nonpos_of_nonpos_of_nonneg hv (sq_nonneg (j-i)),
    mul_nonneg hw (mul_nonneg (sq_nonneg (j-i)) (show 0 ≤ i+2*j-3*a by linarith))]

lemma estimate (hn : threshold ≤ N) (ha : 0.16935 ≤ a) (_hab : a ≤ b) (hb : b ≤ c)
    {u v w budget : ℝ}
    (hq : (∑ r ∈ strip N a b, W N r * quad a u v w (size N r)) ≤ budget)
    (h : ∀ x, a ≤ x → x ≤ b → row x ≤ quad a u v w x + 4.25*(c-foot x)^3) :
    (∑ r ∈ strip N a b, W N r * inner N (size N r)) ≤ budget := by
  refine le_trans ?_ hq
  refine sum_le_sum fun r hr => ?_
  obtain ⟨_,hl,hr⟩ := mem_filter.mp hr
  exact mul_le_mul_of_nonneg_left ((precise hn (ha.trans hl) (hr.trans hb)).trans
    (sub_le_iff_le_add.mpr (h _ hl hr))) (W_nn _ _)

private lemma divide (_hn : threshold ≤ N) {m : ℝ} (ha : 0.16935 ≤ a) (hl : a ≤ m)
    (hu : m ≤ b) (hb : b ≤ c) :
    (∑ r ∈ strip N a b, W N r * inner N (size N r)) ≤
      (∑ r ∈ strip N a m, W N r * inner N (size N r)) +
      (∑ r ∈ strip N m b, W N r * inner N (size N r)) := by
  refine A88N10.cut_sum N _ hl hu ?_
  intro r hr
  obtain ⟨_,h1,h2⟩ := mem_filter.mp hr
  exact mul_nonneg (W_nn _ _) (sum_nonneg fun _ hs =>
    A88N10.inner_nn N (ha.trans h1) (h2.trans hb) hs)

set_option maxHeartbeats 13000000 in
private lemma slab0 (hn : threshold ≤ N) :
    (∑ r ∈ strip N 0.16935 0.19, W N r * inner N (size N r)) ≤ 0.006065266528 := by
  refine estimate (u:=0.24947417) (v:=4.39464111) (w:=7.95923373) hn (by norm_num) (by norm_num) (by norm_num [c]) ?_ ?_
  · exact (A88N10.quad_integral hn (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)).trans (by norm_num [integral,eps])
  intro x ha hb
  have hl : foot x = (0.45-x) := max_eq_right (by linarith)
  rw [hl]
  apply A88N10.clear (by linarith) (by unfold c; linarith) hl
  have eq : den x (0.45-x) * (quad 0.16935 0.24947417 4.39464111 7.95923373 x + 4.25*(c-(0.45-x))^3) - num x (0.45-x) =
      (37030568938045527594451197955170375/29414923258484530680259871)*(x-0.16935)^0*(0.19-x)^9 +
      (13904354209834090467898141803836375/4202131894069218668608553)*(x-0.16935)^1*(0.19-x)^8 +
      (15877940132544840803927394110340377/294149232584845306802598710)*(x-0.16935)^2*(0.19-x)^7 +
      (7932191827768376585600427585276533/63031978411038280029128295)*(x-0.16935)^3*(0.19-x)^6 +
      (1158038364333538114723726197779865911/42021318940692186686085530)*(x-0.16935)^4*(0.19-x)^5 +
      (816172945281142497136905298945367120/12606395682207656005825659)*(x-0.16935)^5*(0.19-x)^4 +
      (801333252145034590918537414982893030/12606395682207656005825659)*(x-0.16935)^6*(0.19-x)^3 +
      (874845112028601286182425920525954000/29414923258484530680259871)*(x-0.16935)^7*(0.19-x)^2 +
      (69129272498573172762703736488400000/12606395682207656005825659)*(x-0.16935)^8*(0.19-x)^1 +
      (43622146797152053909485680000000/29414923258484530680259871)*(x-0.16935)^9*(0.19-x)^0 := by
    unfold num den mid top c eps quad
    ring
  rw [eq]
  have hl' := sub_nonneg.mpr ha
  have hu' := sub_nonneg.mpr hb
  positivity

set_option maxHeartbeats 13000000 in
private lemma slab1 (hn : threshold ≤ N) :
    (∑ r ∈ strip N 0.19 0.207, W N r * inner N (size N r)) ≤ 0.006308708869 := by
  refine estimate (u:=0.33686458) (v:=4.07127736) (w:=3.83995788) hn (by norm_num) (by norm_num) (by norm_num [c]) ?_ ?_
  · exact (A88N10.quad_integral hn (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)).trans (by norm_num [integral,eps])
  intro x ha hb
  have hl : foot x = (0.45-x) := max_eq_right (by linarith)
  rw [hl]
  apply A88N10.clear (by linarith) (by unfold c; linarith) hl
  have eq : den x (0.45-x) * (quad 0.19 0.33686458 4.07127736 3.83995788 x + 4.25*(c-(0.45-x))^3) - num x (0.45-x) =
      (3247906555438722849380575/1117572148107728)*(x-0.19)^0*(0.207-x)^9 +
      (51627985938214941963826055/6705432888646368)*(x-0.19)^1*(0.207-x)^8 +
      (1277089045998396843086609/4470288592430912)*(x-0.19)^2*(0.207-x)^7 +
      (89203851946569720095622989/134108657772927360)*(x-0.19)^3*(0.207-x)^6 +
      (21846204260257864841464687657/335271644432318400)*(x-0.19)^4*(0.207-x)^5 +
      (170961392099641869067687118319/1117572148107728000)*(x-0.19)^5*(0.207-x)^4 +
      (252554930103015794752507462189/1676358222161592000)*(x-0.19)^6*(0.207-x)^3 +
      (15819314463531603142162015841/223514429621545600)*(x-0.19)^7*(0.207-x)^2 +
      (7328445459611648924368847529/558786074053864000)*(x-0.19)^8*(0.207-x)^1 +
      (348393298983057687151641/44702885924309120)*(x-0.19)^9*(0.207-x)^0 := by
    unfold num den mid top c eps quad
    ring
  rw [eq]
  have hl' := sub_nonneg.mpr ha
  have hu' := sub_nonneg.mpr hb
  positivity

set_option maxHeartbeats 13000000 in
private lemma slab2 (hn : threshold ≤ N) :
    (∑ r ∈ strip N 0.207 0.225, W N r * inner N (size N r)) ≤ 0.007926386343 := by
  refine estimate (u:=0.40500039) (v:=3.93828949) (w:=0.83517289) hn (by norm_num) (by norm_num) (by norm_num [c]) ?_ ?_
  · exact (A88N10.quad_integral hn (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)).trans (by norm_num [integral,eps])
  intro x ha hb
  have hl : foot x = (0.45-x) := max_eq_right (by linarith)
  rw [hl]
  apply A88N10.clear (by linarith) (by unfold c; linarith) hl
  have eq : den x (0.45-x) * (quad 0.207 0.40500039 3.93828949 0.83517289 x + 4.25*(c-(0.45-x))^3) - num x (0.45-x) =
      (8180821461194466314059715/4984901206474752)*(x-0.207)^0*(0.225-x)^9 +
      (12053106038970609553070321/2769389559152640)*(x-0.207)^1*(0.225-x)^8 +
      (38687875121525745564563/230782463262720)*(x-0.207)^2*(0.225-x)^7 +
      (20240716926640769513705749/51926054234112000)*(x-0.207)^3*(0.225-x)^6 +
      (255626433468023437002995353/6923473897881600)*(x-0.207)^4*(0.225-x)^5 +
      (333554108305817269014488323/3846374387712000)*(x-0.207)^5*(0.225-x)^4 +
      (143150347957314294496772077/1675034007552000)*(x-0.207)^6*(0.225-x)^3 +
      (897289664806421377693889/22333786767360)*(x-0.207)^7*(0.225-x)^2 +
      (44372182968490092078695/5955676471296)*(x-0.207)^8*(0.225-x)^1 +
      (728615553316172250875/160803264724992)*(x-0.207)^9*(0.225-x)^0 := by
    unfold num den mid top c eps quad
    ring
  rw [eq]
  have hl' := sub_nonneg.mpr ha
  have hu' := sub_nonneg.mpr hb
  positivity

set_option maxHeartbeats 13000000 in
private lemma slab3 (hn : threshold ≤ N) :
    (∑ r ∈ strip N 0.225 0.24, W N r * inner N (size N r)) ≤ 0.00717409785 := by
  refine estimate (u:=0.47568757) (v:=0.92783727) (w:=58.30879505) hn (by norm_num) (by norm_num) (by norm_num [c]) ?_ ?_
  · exact (A88N10.quad_integral hn (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)).trans (by norm_num [integral,eps])
  intro x ha hb
  have hl : foot x = x := max_eq_left (by linarith)
  rw [hl]
  apply A88N10.clear (by linarith) (by unfold c; linarith) hl
  have eq : den x x * (quad 0.225 0.47568757 0.92783727 58.30879505 x + 4.25*(c-x)^3) - num x x =
      (165236817586066906771/9972720000)*(x-0.225)^0*(0.24-x)^9 +
      (2165612471009091006673/49863600000)*(x-0.225)^1*(0.24-x)^8 +
      (225589021201895065309/249318000000)*(x-0.225)^2*(0.24-x)^7 +
      (2622798328630786530607/1246590000000)*(x-0.225)^3*(0.24-x)^6 +
      (8641297776901031370316607/24152681250000)*(x-0.225)^4*(0.24-x)^5 +
      (4038235742087606994632843/4830536250000)*(x-0.225)^5*(0.24-x)^4 +
      (51920806933616587948849/63559687500)*(x-0.225)^6*(0.24-x)^3 +
      (6044593936154609112212/15889921875)*(x-0.225)^7*(0.24-x)^2 +
      (1109273917496953391632/15889921875)*(x-0.225)^8*(0.24-x)^1 +
      (647882163326377216/26483203125)*(x-0.225)^9*(0.24-x)^0 := by
    unfold num den mid top c eps quad
    ring
  rw [eq]
  have hl' := sub_nonneg.mpr ha
  have hu' := sub_nonneg.mpr hb
  positivity

set_option maxHeartbeats 13000000 in
private lemma slab4 (hn : threshold ≤ N) :
    (∑ r ∈ strip N 0.24 0.26, W N r * inner N (size N r)) ≤ 0.009228952693 := by
  refine estimate (u:=0.47658958) (v:=(-0.83465348)) (w:=50.96557964) hn (by norm_num) (by norm_num) (by norm_num [c]) ?_ ?_
  · exact (down hn (by norm_num) (by norm_num) (by norm_num [quad])
      (by norm_num) (by norm_num)).trans (by norm_num [eps])
  intro x ha hb
  have hl : foot x = x := max_eq_left (by linarith)
  rw [hl]
  apply A88N10.clear (by linarith) (by unfold c; linarith) hl
  have eq : den x x * (quad 0.24 0.47658958 (-0.83465348) 50.96557964 x + 4.25*(c-x)^3) - num x x =
      (180758672032196029887/99200000000)*(x-0.24)^0*(0.26-x)^9 +
      (1866959434918121118833/396800000000)*(x-0.24)^1*(0.26-x)^8 +
      (24863274819927200827/396800000000)*(x-0.24)^2*(0.26-x)^7 +
      (691769802784647388723/4761600000000)*(x-0.24)^3*(0.26-x)^6 +
      (3354025665491353846963513/90470400000000)*(x-0.24)^4*(0.26-x)^5 +
      (6185333046055904204981/72376320000)*(x-0.24)^5*(0.26-x)^4 +
      (744053085203119854870883/9047040000000)*(x-0.24)^6*(0.26-x)^3 +
      (3409758364094525578235293/90470400000000)*(x-0.24)^7*(0.26-x)^2 +
      (615307675952819504532157/90470400000000)*(x-0.24)^8*(0.26-x)^1 +
      (12489963711094275733/7539200000000)*(x-0.24)^9*(0.26-x)^0 := by
    unfold num den mid top c eps quad
    ring
  rw [eq]
  have hl' := sub_nonneg.mpr ha
  have hu' := sub_nonneg.mpr hb
  positivity

set_option maxHeartbeats 13000000 in
private lemma slab5 (hn : threshold ≤ N) :
    (∑ r ∈ strip N 0.26 0.2945, W N r * inner N (size N r)) ≤ 0.012824313658 := by
  refine estimate (u:=0.43969935) (v:=(-2.88848783)) (w:=45.75601388) hn (by norm_num) (by norm_num) (by norm_num [c]) ?_ ?_
  · exact (down hn (by norm_num) (by norm_num) (by norm_num [quad])
      (by norm_num) (by norm_num)).trans (by norm_num [eps])
  intro x ha hb
  have hl : foot x = x := max_eq_left (by linarith)
  rw [hl]
  apply A88N10.clear (by linarith) (by unfold c; linarith) hl
  have eq : den x x * (quad 0.26 0.43969935 (-2.88848783) 45.75601388 x + 4.25*(c-x)^3) - num x x =
      (481547649795788302325288960/20881279735154398881)*(x-0.26)^0*(0.2945-x)^9 +
      (1133038729555922469707412608/20881279735154398881)*(x-0.26)^1*(0.2945-x)^8 +
      (8548500923926071167479600/20881279735154398881)*(x-0.26)^2*(0.2945-x)^7 +
      (3169962056771549577271402/3367948344379741755)*(x-0.26)^3*(0.2945-x)^6 +
      (626309587844496566334189267529/2088127973515439888100)*(x-0.26)^4*(0.2945-x)^5 +
      (7710414145413069626855441002142/13050799834471499300625)*(x-0.26)^5*(0.2945-x)^4 +
      (122617717446090027018939636647477/261015996689429986012500)*(x-0.26)^6*(0.2945-x)^3 +
      (8838994047707067109474171392293/52203199337885997202500)*(x-0.26)^7*(0.2945-x)^2 +
      (1445482210238140256526369392714/65253999172357496503125)*(x-0.26)^8*(0.2945-x)^1 +
      (1118937452270172894766913/110787774486175715625)*(x-0.26)^9*(0.2945-x)^0 := by
    unfold num den mid top c eps quad
    ring
  rw [eq]
  have hl' := sub_nonneg.mpr ha
  have hu' := sub_nonneg.mpr hb
  positivity

theorem volume_bound (hn : threshold ≤ N) : volume N ≤ 0.049527725941 := by
  exact ((divide hn (a:=0.16935) (m:=0.225) (b:=0.2945) (by norm_num) (by norm_num) (by norm_num) (by norm_num [c])).trans
    (add_le_add ((divide hn (a:=0.16935) (m:=0.19) (b:=0.225) (by norm_num) (by norm_num) (by norm_num) (by norm_num [c])).trans
      (add_le_add (slab0 hn) ((divide hn (a:=0.19) (m:=0.207) (b:=0.225) (by norm_num) (by norm_num) (by norm_num) (by norm_num [c])).trans
        (add_le_add (slab1 hn) (slab2 hn))))) ((divide hn (a:=0.225) (m:=0.24) (b:=0.2945) (by norm_num) (by norm_num) (by norm_num) (by norm_num [c])).trans
      (add_le_add (slab3 hn) ((divide hn (a:=0.24) (m:=0.26) (b:=0.2945) (by norm_num) (by norm_num) (by norm_num) (by norm_num [c])).trans
        (add_le_add (slab4 hn) (slab5 hn))))))).trans (by norm_num)

end Curvature


theorem triangle (hn : threshold ≤ N) (he : Even N) :
    bill N (target N) + crossFee N ≤ 0.396231376119424 * H N := by
  have hp := P13.hpos (above hn)
  linarith only [charge hn he,hp,mul_le_mul_of_nonneg_left (volume_bound hn) hp.le]

theorem zero_rank (hn : threshold ≤ N) (he : Even N) :
    bill N (A88N01.zero N) - Panel87.credit N + rankReturn N +
      carry N + crossFee N < 0.395678056870260282 * H N := by
  change bill N (target N) - _ + _ + _ + _ < _
  linarith only [credit hn he,triangle hn he]

theorem left (hn : threshold ≤ N) (he : Even N) :
    Close87.left N + B89N15.retained N + B89N04.changeBack N +
      0.089 * (residualRows N).card + crossFee N ≤ 0.836923534864910861 * H N := by
  linarith only [half hn he,triangle hn he]

open B89N10 (rows value)
/-- The sharp switch refunds every nonprime with no small prime
factor, with its own price. No parity constraint is imposed. -/
def collisions (N : ℕ) := (rows N).filter fun a =>
  ¬ (N-value a).Prime ∧ ∀ q ∈ B89N05.cutPrimes N, ¬ q ∣ N-value a

theorem collision_price (hn : threshold ≤ N) :
    (∑ a ∈ collisions N, price N a.1) ≤ crossFee N := by
  have hh : (∑ a ∈ rows N, price N a.1 * refundAt N (A88N10.prod a.1,a.2)) ≤ crossFee N := by
    rw [B89N10.rows,sum_sigma,crossFee]
    refine sum_le_sum fun i hi => ?_
    simp only
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) (box_nn hi)
  refine le_trans ?_ hh
  rw [collisions,sum_filter]
  refine sum_le_sum fun a ha => ?_
  obtain ⟨hi,hq⟩ := mem_sigma.mp ha
  split
  · rename_i h
    have hm : (A88N10.prod a.1,a.2) ∈ A88N05.region {A88N10.prod a.1} (big N) N :=
      mem_filter.mpr ⟨mem_product.mpr ⟨mem_singleton_self _,(mem_filter.mp hq).1⟩,
        (mem_filter.mp hq).2⟩
    apply le_mul_of_one_le_right (box_nn hi)
    rw [refundAt,ite_eq_right (show ¬ (rem N (A88N10.prod a.1,a.2)).Prime from h.1)]
    refine le_trans ?_ (B89N05.Flex.dominates _ _ hn hm)
    change 1 ≤ siftInd (B89N05.cutPrimes N) (N-value a)
    rw [siftInd,ite_eq_left h.2]
  exact mul_nonneg (box_nn hi) (nonnegative hn hq)

theorem collision_floor (hn : threshold ≤ N) :
    0.039 * (collisions N).card ≤ crossFee N := by
  rw [mul_comm,← nsmul_eq_mul,← sum_const]
  exact (sum_le_sum fun _ h => (B89N10.row_facts hn (mem_filter.mp h).1).2.2).trans
    (collision_price hn)

/-- All of the following terms are simultaneous with rankReturn. -/
def fund (N : ℕ) := carry N + crossFee N +
  0.178 * B89N19.stagePairs N + 0.0115 * B89N19.cubes N (C86N19.outside N)

theorem fund_floor (hn : threshold ≤ N) :
    0.039 * (collisions N).card + 0.089 * (B89N05.composites N).card +
      0.356 * A78N17.plus00 N ≤ fund N := by
  have hs : 0 ≤ B89N19.stagePairs N := sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hc : 0 ≤ B89N19.cubes N (C86N19.outside N) := sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hdebit : 0 ≤ ∑ p ∈ A81N07.stage N \ Unified77.free N, C86N02.debit N p := A88N08.outside_nn hn
  unfold fund carry A88N19.exterior
  linarith only [hs,hc,collision_floor hn,B89N05.paid_composites hn,(B89N01.bonus_ge hn).2,
    hdebit,div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)]

theorem fund_nn (hn : threshold ≤ N) : 0 ≤ fund N := by
  linarith only [fund_floor hn,Nat.cast_nonneg (α:=ℝ) (collisions N).card,
    Nat.cast_nonneg (α:=ℝ) (B89N05.composites N).card,A78N17.plus_nonneg N]

theorem available (hn : threshold ≤ N) (he : Even N) :
    0.000559102453635318 * H N + rankReturn N + fund N <
      Panel87.credit N + crossFee N := by
  rw [Panel87.credit,A88N02.credit_identity hn,B89N19.exterior_eq,
    B89N19.partition hn,fund,carry]
  linarith only [B89N01.negative_floor hn he,B89N19.pair_floor hn he,B89N05.credit_floor hn he,
    div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)]

theorem zero_final (hn : threshold ≤ N) (he : Even N) :
    bill N (A88N01.zero N) - Panel87.credit N + rankReturn N + fund N <
      0.395672273665788682 * H N := by
  change bill N (target N) - _ + _ + _ < _
  linarith only [available hn he,triangle hn he]

theorem unconditional (hn : threshold ≤ N) (he : Even N) :
    bill N (A88N01.zero N) - Panel87.credit N + rankReturn N <
      0.395672273665788682 * H N := by
  linarith only [zero_final hn he,fund_nn hn]

theorem quarter (hn : threshold ≤ N) (he : Even N) :
    bill N (A88N01.zero N) - Panel87.credit N + rankReturn N < 0.25 * H N ∨
      fund N < 0.145672273665788682 * H N := by
  rcases lt_or_ge (fund N) (0.145672273665788682 * H N) with h|h
  · exact .inr h
  exact .inl (by linarith only [zero_final hn he,h])

/-- Keep the actual peak until the complete quartic bill is charged. -/
theorem survivor_strong (hn : threshold ≤ N) (he : Even N) :
    0.096099852488897784 * H N + Tight89.extra N <
      Bill88.net N (Reduce88.survivor N) + 0.178 * gap N := by
  have hs := B89N17.split_peak hn he
  unfold Close87.net at hs
  unfold Bill88.net Bill88.reserve
  linarith only [hs,B89N17.separate hn,Tight89.lower hn he,A88N04.quartic hn he,
    Reduce88.remove_prefix hn he]

theorem survivor_cash (hn : threshold ≤ N) (he : Even N) :
    0.096658954942533102 * H N + Tight89.extra N + A88N14.unusedError N +
      rankReturn N + fund N < bill N (target N) + crossFee N +
      bill N (Volume88.sideRows N) + 0.178 * gap N := by
  have h := survivor_strong hn he
  rw [Bill88.net,Volume88.split hn,Bill88.reserve] at h
  linarith only [h,available hn he]

/-- This branch keeps the rank mass before deducting any medium pairs. -/
def returns (N : ℕ) := B89N01.fullRank N + crossFee N + B89N04.changeBack N +
  0.089 * (residualRows N).card + A88N19.exterior N + 0.089 * B89N05.waste N +
  A88N14.unusedError N + Tight89.extra N

theorem budget (hn : threshold ≤ N) (he : Even N) :
    returns N < 0.527093414483607143 * H N + 0.178 * gap N := by
  have h := left hn he
  unfold B89N15.retained at h
  have hs : 0 ≤ ∑ p ∈ A81N07.stage N \ Unified77.free N, (Base60.b N p:ℝ) :=
    sum_nonneg fun _ _ => Nat.cast_nonneg _
  unfold returns
  linarith only [h,rank_recovery hn,hs,Tight89.lower hn he,B89N05.credit_floor hn he]

theorem alternative (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) ∨
      (returns N < 0.527093414483607143 * H N ∧
       0.096099852488897784 * H N + Tight89.extra N <
         Bill88.net N (Reduce88.survivor N)) := by
  rcases lt_or_ge 0 (gap N) with h|h
  · exact .inl (sub_pos.mp h)
  exact .inr ⟨by linarith only [budget hn he,h],by linarith only [survivor_strong hn he,h]⟩


/-- Keep the observed pair count intact until the direct lower bound.
The coefficients of this count agree on both sides. -/
theorem pair_price (hn : threshold ≤ N) (he : Even N) :
    bill N (A88N04.three N) + bill N (C86N04.four N) - Panel87.credit N +
      B89N15.retained N + B89N04.changeBack N + 0.089 * (residualRows N).card +
      0.178 * A86N11.countPairs N ≤ bill N (target N) + 0.436377499383086861 * H N := by
  have hc := Nat.cast_add (R:=ℝ) (residualRows N).card (C86N04.four N).card
  unfold residualRows at hc
  rw [card_sdiff_add_card_eq_card (B89N15.quartic_sub hn)] at hc
  have h := B89N15.complementary N
  rw [Volume88.split hn] at h
  unfold Panel87.credit B89N15.retained residualRows
  linarith only [hc,h,B89N15.projection hn,B89N15.idle_split hn,B89N15.low_bill hn he,
    B89N15.shifted_bill hn he,B89N04.four_identity N,B89N04.half_cost hn he,
    C86N08.singles_upper hn he,A86N11.incidence hn he,C86N03.cube_upper hn he]

def jointReturn (N : ℕ) := B89N01.fullRank N + crossFee N + B89N04.changeBack N +
  0.089 * (residualRows N).card + A88N19.exterior N + 0.089 * B89N05.waste N +
  A88N14.unusedError N + B89N14.rebate N

theorem joint (hn : threshold ≤ N) (he : Even N) :
    jointReturn N < 0.506994417652312980 * H N + 0.178 * gap N := by
  have hs := B89N17.split_peak hn he
  unfold Close87.net at hs
  have h := pair_price hn he
  unfold B89N15.retained at h
  have ht : 0 ≤ ∑ p ∈ A81N07.stage N \ Unified77.free N, (Base60.b N p:ℝ) :=
    sum_nonneg fun _ _ => Nat.cast_nonneg _
  unfold jointReturn
  linarith only [h,hs,ht,B89N17.separate hn,rank_recovery hn,B89N14.direct hn he,
    B89N05.credit_floor hn he,triangle hn he]

theorem residual (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) ∨
    (jointReturn N < 0.506994417652312980 * H N ∧
      0.096099852488897784 * H N + Tight89.extra N <
        Bill88.net N (Reduce88.survivor N)) := by
  rcases lt_or_ge 0 (gap N) with h|h
  · exact .inl (sub_pos.mp h)
  exact .inr ⟨by linarith only [joint hn he,h],by linarith only [survivor_strong hn he,h]⟩

end Article169.A90N01
