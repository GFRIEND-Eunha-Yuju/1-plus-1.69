import A93N05
import A93N14

/-! Survivor incidence at b170. Integrate the clipped payment on its actual
support and keep the difference between charged and observed costs. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 6500000
open scoped Classical
namespace Article169.A94N05
open Finset Real
open V04 (size)
open C86N05 (strip W)
open Cut87 (bill)
open A85N11 (adjusted)
open A88N10 (target W_nn)
open A88N15 (triples)
open Reduce88 (survivor)
open A92N10 (floorThree removed paid)
open A93N05 (debit93)
open A90N14 (prefixCredit)
open Close86 (gap)
open A92N10.Tail (high high_nn)
variable {N p : ℕ}

namespace Tail
open A88N10 (fee foot ys)

def slope (t : ℝ) := 30.151 - 74.8*t
def bound (t : ℝ) := t * (3.02263775000030151 - 49.5836*t)
def primitive (t : ℝ) := 3.02263775000030151*t^2/2 - 49.5836*t^3/3

private lemma reciprocal {x y : ℝ} (ha : 0.2665 ≤ x) (hb : x ≤ 0.2945)
    (hl : x ≤ y) (hu : y ≤ (1-x)/2) :
    1 ≤ slope (x-0.2665) * (x*y*(1-x-y)) := by
  have hx : 0 ≤ x := by linarith
  have hs : 0 ≤ slope (x-0.2665) := by unfold slope; linarith
  have hD : 0.033167390750 + 0.08852650*(x-0.2665) ≤ x*y*(1-x-y) := by
    linarith only [mul_nonneg hx (mul_nonneg (sub_nonneg.mpr hl)
      (show 0 ≤ 1-x-y-x by linarith)),mul_nonneg
      (mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb))
      (show 0 ≤ 2*x+0.122 by linarith)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hD hs)
  unfold slope
  linarith only [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb),ha,hb]

private lemma kernel {x y : ℝ} (ha : 0.16935 ≤ x) (hb : x ≤ 0.2945)
    (hl : foot x ≤ y) (hu : y ≤ A88N10.top x) :
    high (A88N10.fee x y) / (x*y*(1-x-y)) ≤
      slope (x-0.2665) * max (x-0.2665) 0 := by
  obtain ⟨_,_,hz,hx,hy⟩ := A88N10.bounds ha hb hl hu
  have hd : 0 < x*y*(1-x-y) := mul_pos (mul_pos hx hy) (by linarith)
  have hf : A88N10.fee x y ≤ x-0.1165 := min_le_left _ _
  rcases le_total x 0.2665 with h|h
  · rw [high,max_eq_right (by linarith : A88N10.fee x y-0.15 ≤ 0),
        max_eq_right (sub_nonpos.mpr h),zero_div,mul_zero]
  rw [div_le_iff₀ hd,max_eq_left (sub_nonneg.mpr h)]
  have hr := reciprocal h hb ((le_max_left _ _).trans hl) hu
  apply max_le <;> linarith only [hf,h,mul_le_mul_of_nonneg_right hr (sub_nonneg.mpr h)]

private lemma integral (hn : threshold ≤ N) :
    (∑ r ∈ strip N 0.2665 0.2945, W N r * bound (size N r - 0.2665)) ≤
      primitive 0.028 - primitive 0 + A88N10.eps * bound 0.028 := by
  have h := A88N10.rise hn (a:=0.2665) (b:=0.2945) (by norm_num) (by norm_num)
    (fun t => bound (t-0.2665)) (fun t => primitive (t-0.2665))
    (by norm_num [bound]) (by
      intro u v _ huv hb
      have h₁ : 0 ≤ 3.02263775000030151 - 49.5836*((v-0.2665)+(u-0.2665)) := by linarith
      have h₂ : 0 ≤ 3.02263775000030151/2 - 49.5836*((v-0.2665)+2*(u-0.2665))/3 := by linarith
      unfold bound primitive
      exact ⟨by linarith only [mul_nonneg (sub_nonneg.mpr huv) h₁],
        by linarith only [mul_nonneg (sq_nonneg (v-u)) h₂]⟩)
  rwa [show (0.2945:ℝ)-0.2665 = 0.028 by norm_num,sub_self] at h

private lemma row (hn : threshold ≤ N) {r : ℕ} (hr : r ∈ strip N 0.16935 0.2945) :
    (∑ s ∈ ys N r, W N r * (W N s * (high (A88N10.fee (size N r) (size N s)) /
      (size N r*size N s*(1-size N r-size N s))))) ≤
      if 0.2665 ≤ size N r then W N r * bound (size N r-0.2665) else 0 := by
  obtain ⟨_,ha,hb⟩ := mem_filter.mp hr
  let t := size N r-0.2665
  refine le_trans (b:= ∑ s ∈ ys N r, W N r * (W N s *
    (slope t * max t 0))) (sum_le_sum ?_) ?_
  · intro s hs
    obtain ⟨_,hl,hu⟩ := mem_filter.mp (mem_filter.mp hs).1
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (kernel ha hb hl hu) (W_nn _ _)) (W_nn _ _)
  rw [← mul_sum,← sum_mul]
  split
  next hx =>
    have hf : foot (size N r) = size N r := max_eq_left (by linarith)
    have hm := A88N10.mass hn (a:=foot (size N r)) (b:=A88N10.top (size N r))
      (by rw [hf]; linarith) (by rw [hf,A88N10.top]; linarith) (S:=ys N r) (filter_subset _ _)
    rw [hf,A88N10.top,A88N10.eps] at hm
    have ht : 0 ≤ t := sub_nonneg.mpr hx
    have hu : t ≤ 0.028 := by unfold t; linarith
    have hs : 0 ≤ slope t := by unfold slope; linarith
    rw [max_eq_left ht]
    refine mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right hm (mul_nonneg hs ht)).trans ?_) (W_nn _ _)
    change _ ≤ bound t
    have he : size N r = t+0.2665 := by unfold t; ring
    rw [he]
    unfold bound slope
    linarith only [sq_nonneg t,mul_nonneg (sq_nonneg t) (sub_nonneg.mpr hu)]
  next hx =>
    rw [max_eq_right (show t ≤ 0 from sub_nonpos.mpr (not_le.mp hx).le)]
    simp

theorem high_sum (hn : threshold ≤ N) (he : Even N) :
    (∑ p ∈ target N, high (adjusted N p)) ≤ 0.006577895791 * H N := by
  have hp := P13.hpos (above hn)
  have h := sum_le_sum (s:=A88N10.box N) (fun _ hi => A92N10.Tail.pointwise hn hi)
  rw [← mul_sum] at h
  conv_rhs at h => rw [A88N10.box,sum_sigma]
  have hr := sum_le_sum (s:=strip N 0.16935 0.2945) (fun _ hi => row hn hi)
  have hs : (strip N 0.16935 0.2945).filter (fun r => 0.2665 ≤ size N r) =
      strip N 0.2665 0.2945 := by
    ext r
    simp only [strip,mem_filter]
    exact ⟨fun h => ⟨h.1.1,h.2,h.1.2.2⟩,fun h => ⟨⟨h.1,by linarith [h.2.1],h.2.2⟩,h.2.1⟩⟩
  rw [← sum_filter,hs] at hr
  have hm := h.trans (mul_le_mul_of_nonneg_left (hr.trans (integral hn)) (by positivity))
  unfold primitive bound A88N10.eps at hm
  linarith only [hm,hp,A92N10.Tail.charge hn he,Product86.cutoff_small hn]

#print axioms high_sum
end Tail

namespace Side
open A88N10 (top)
open A88N15 (unit second key exceptional)
open A90N04.Ordered.Grid (full)
open C86N05 (partners mulPair region)
open private Article169.A90N04.Ordered.ordered from A90N04
open private Article169.A93N05.image_weight from A93N05
variable {x y : ℝ}

def ramp (y : ℝ) := max (min (y-0.2665) 0.028) 0
def kernel (x y : ℝ) := ramp y / (y*(1-x-y))

lemma kernel_nn (_ha : 0.105 ≤ x) (hb : x ≤ 0.1345) (hl : 0.2665 ≤ y)
    (hu : y ≤ top x) : 0 ≤ kernel x y := by
  unfold top at hu
  exact div_nonneg (le_max_right _ _) (mul_nonneg (by linarith) (by linarith))

lemma low (hn : threshold ≤ N) (_ha : 0.105 ≤ x) (hb : x ≤ 0.1345) :
    (∑ s ∈ strip N 0.2665 0.2945, W N s * kernel x (size N s)) ≤ 0.002458 := by
  have h := A88N10.rise hn (a:=0.2665) (b:=0.2945) (by norm_num) (by norm_num)
    (fun t => 6.27*(t-0.2665)) (fun t => 6.27*(t-0.2665)^2/2) (by norm_num)
    (by intro u v _ huv _; exact ⟨by linarith only [huv], by linarith only [sq_nonneg (v-u)]⟩)
  refine le_trans (sum_le_sum ?_) (h.trans (by norm_num [A88N10.eps]))
  intro s hs
  obtain ⟨_,hl,hu⟩ := mem_filter.mp hs
  apply mul_le_mul_of_nonneg_left _ (W_nn _ _)
  have hD : 1 ≤ 6.27 * (size N s * (1-x-size N s)) := by
    linarith only [hb,mul_nonneg (sub_nonneg.mpr hl)
      (show 0 ≤ 1-x-size N s-0.2665 by linarith)]
  rw [kernel,div_le_iff₀ (by linarith only [hD] : 0 < size N s*(1-x-size N s))]
  have hr : ramp (size N s) ≤ size N s-0.2665 :=
    max_le (min_le_left _ _) (sub_nonneg.mpr hl)
  linarith only [hr,mul_le_mul_of_nonneg_right hD (sub_nonneg.mpr hl)]

lemma cubic (ha : 0.105 ≤ x) (hb : x ≤ 0.1345) :
    0.028 * ((top x-0.2945) + 2*(top x-0.2945)^3 + 2/10^14) ≤
      (0.022395 - 0.029*(x-0.105)) * (top x)^2 := by
  unfold top
  linarith only [ha,sq_nonneg (x-0.105),mul_nonneg (sq_nonneg (x-0.105))
    (show 0 ≤ 0.1345-x by linarith)]

lemma upper (hn : threshold ≤ N) (ha : 0.105 ≤ x) (hb : x ≤ 0.1345) :
    (∑ s ∈ strip N 0.2945 (top x), W N s * kernel x (size N s)) ≤
      0.022395 - 0.029*(x-0.105) := by
  have ht : 0.2945 ≤ top x := by unfold top; linarith
  have h := A88N10.fall hn (by norm_num : (0.10:ℝ) ≤ 0.2945) ht
    (fun y => 1+6*(top x-y)^2) (fun y => y-2*(top x-y)^3)
    (by positivity) (by
      intro u v _ huv hv
      have h2 := pow_le_pow_left₀ (sub_nonneg.mpr hv) (sub_le_sub_left huv (top x)) 2
      exact ⟨by linarith only [h2],by linarith only [mul_nonneg (sq_nonneg (v-u)) (by linarith : 0 ≤ 3*top x-u-2*v)]⟩)
  apply le_of_mul_le_mul_right _ (show 0 < (top x)^2 from pow_pos (by linarith) _)
  rw [sum_mul]
  refine le_trans ?_ (cubic ha hb)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h.trans ?_) (by norm_num : (0:ℝ) ≤ 0.028))
  · rw [mul_sum]
    refine sum_le_sum fun s hs => ?_
    obtain ⟨_,hl,hu⟩ := mem_filter.mp hs
    rw [mul_assoc,mul_left_comm (0.028:ℝ)]
    apply mul_le_mul_of_nonneg_left _ (W_nn _ _)
    have hD : 1 ≤ 6*(size N s*(1-x-size N s)) := by
      unfold top at hu
      linarith only [hb,mul_nonneg (sub_nonneg.mpr hl)
        (show 0 ≤ 1-x-size N s-0.2945 by linarith)]
    have hp : 0 < size N s*(1-x-size N s) := by linarith only [hD]
    have hr : ramp (size N s) ≤ 0.028 := max_le (min_le_right _ _) (by norm_num)
    rw [kernel,div_mul_eq_mul_div,div_le_iff₀ hp]
    have he : (top x)^2 = size N s*(1-x-size N s)+(top x-size N s)^2 := by unfold top; ring
    linarith only [mul_le_mul_of_nonneg_right hr (sq_nonneg (top x)),
      mul_le_mul_of_nonneg_right hD (sq_nonneg (top x-size N s)),he]
  unfold A88N10.eps
  have ht' : top x - 0.2945 ≤ 0.153 := by unfold top; linarith
  linarith only [pow_le_pow_left₀ (sub_nonneg.mpr ht) ht' 2]

lemma row (hn : threshold ≤ N) (ha : 0.105 ≤ x) (hb : x ≤ 0.1345) :
    (∑ s ∈ strip N 0.2665 (top x), W N s * kernel x (size N s)) ≤
      0.027898 - 0.029*x := by
  refine (A88N10.cut_sum N _ (by norm_num : (0.2665:ℝ) ≤ 0.2945)
    (by unfold top; linarith : 0.2945 ≤ top x) ?_).trans ?_
  · intro s hs
    obtain ⟨_,hl,hu⟩ := mem_filter.mp hs
    exact mul_nonneg (W_nn _ _) (kernel_nn ha hb hl hu)
  linarith only [low hn ha hb,upper hn ha hb]
#print axioms row

lemma integral (hn : threshold ≤ N) :
    (∑ r ∈ strip N 0.105 0.1345, (r:ℝ)⁻¹*(0.027898-0.029*size N r)) ≤
      0.006052153 := by
  have h := A88N10.fall hn (a:=0.105) (b:=0.1345) (by norm_num) (by norm_num)
    (fun t => 0.027898/t-0.029) (fun t => 0.027898*log t-0.029*t) (by norm_num) (by
      intro u v ha huv _
      have hu : 0 < u := by linarith
      have hv : 0 < v := hu.trans_le huv
      have h := log_le_sub_one_of_pos (div_pos hu hv)
      rw [log_div hu.ne' hv.ne'] at h
      refine ⟨sub_le_sub (div_le_div_of_nonneg_left (by norm_num) hu huv) le_rfl,?_⟩
      rw [show (v-u)*(0.027898/v-0.029) =
        0.027898*(1-u/v)-0.029*(v-u) by field_simp]
      linarith only [h])
  have hl : log ((0.1345:ℝ)/0.105) ≤ 0.24760385 :=
    (log_le_iff_le_exp (by norm_num)).mpr
      (le_trans (by norm_num [sum_range_succ,Nat.factorial])
        (sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 0.24760385) 10))
  rw [log_div (by norm_num) (by norm_num)] at hl
  refine le_trans (le_of_eq (sum_congr rfl ?_)) (h.trans ?_)
  · intro r hr
    have hx : 0 < size N r := by linarith [(mem_filter.mp hr).2.1]
    unfold W
    field_simp
  unfold A88N10.eps
  linarith only [hl]

def quote (N m : ℕ) := if size N m + size N (m/m.minFac) ≤ 1 then high (unit N m) else 0

lemma quote_nn (N m : ℕ) : 0 ≤ quote N m := ite_nonneg (high_nn _) le_rfl

def expense (N m : ℕ) := ((partners N m).card:ℝ) * quote N m
def scale (N : ℕ) := 1.00002 * ((N:ℝ)/log N)
lemma scale_nn (N : ℕ) : 0 ≤ scale N := by
  have := log_natCast_nonneg N
  unfold scale
  positivity

lemma cell (hn : threshold ≤ N) {r s : ℕ} (hr : r ∈ strip N 0.105 0.1345)
    (hs : s ∈ A88N15.side N 0.27 0.5675 r) :
    expense N (r*s) ≤ if s ∈ strip N 0.2665 (top (size N r)) then
      scale N * (r:ℝ)⁻¹ * (W N s * kernel (size N r) (size N s)) else 0 := by
  obtain ⟨hr,hl,hu⟩ := mem_filter.mp hr
  obtain ⟨hs,hc,hn'⟩ := mem_filter.mp hs
  obtain ⟨hs,ha,hb⟩ := mem_filter.mp hs
  have pr := (mem_filter.mp hr).2
  have ps := (mem_filter.mp hs).2
  have hrs : r < s := by
    by_contra! h
    have hh := div_le_div_of_nonneg_right (log_le_log (Nat.cast_pos.mpr ps.pos)
      (Nat.cast_le.mpr h)) (log_natCast_nonneg N)
    change size N s ≤ size N r at hh
    linarith only [hh,hc,hu]
  have eq : size N (r*s) = size N r + size N s := by
    unfold size
    rw [Nat.cast_mul,log_mul (Nat.cast_pos.mpr pr.pos).ne' (Nat.cast_pos.mpr ps.pos).ne',add_div]
  have hv : high (unit N (r*s)) = ramp (size N s) := by
    rw [A88N15.unit_eq pr ps hrs,max_eq_right (by linarith : 0 ≤ size N s-0.1165)]
    unfold high ramp
    rcases le_total 0.178 (size N s-0.1165) with h|h
    · rw [min_eq_left h,min_eq_right (by linarith : 0.028 ≤ size N s-0.2665)]
      norm_num
    rw [min_eq_right h,min_eq_left (by linarith : size N s-0.2665 ≤ 0.028)]
    congr 1; ring
  have hz : 0 < 1-size N r-size N s := by linarith
  have hd : 0 < size N s := by linarith
  have hg : 0 ≤ scale N * (r:ℝ)⁻¹ * (W N s * kernel (size N r) (size N s)) :=
    mul_nonneg (mul_nonneg (scale_nn _) (by positivity))
      (mul_nonneg (W_nn _ _) (div_nonneg (le_max_right _ _) (mul_pos hd hz).le))
  rw [expense,quote,eq,second pr ps hrs,hv]
  by_cases hm : s ∈ strip N 0.2665 (top (size N r))
  · rw [ite_eq_left hm]
    split
    · have hm' : r*s ∈ A88N15.products N 0.105 0.1345 0.27 (size N r+size N s) :=
        A88N15.mem_products.mpr ⟨r,s,hr,hs,hl,hu,hc,by linarith,le_rfl,hn',rfl⟩
      have hp := A88N15.partner_count hn (by linarith) hm'
      refine (mul_le_mul_of_nonneg_right hp (show 0 ≤ ramp (size N s) from le_max_right _ _)).trans_eq ?_
      rw [Nat.cast_mul,← sub_sub]
      unfold scale W kernel
      field_simp
    rw [mul_zero]; exact hg
  rw [ite_eq_right hm]
  split
  next h =>
    have hh : size N s < 0.2665 := lt_of_not_ge fun ht =>
      hm (mem_filter.mpr ⟨hs,ht,by unfold top; linarith⟩)
    rw [ramp,max_eq_right (min_le_of_left_le (sub_nonpos.mpr hh.le)),mul_zero]
  rw [mul_zero]

theorem volume (hn : threshold ≤ N) :
    ∑ v ∈ region (full N) N, quote N v.1 ≤ 0.00605227404306 * ((N:ℝ)/log N) := by
  rw [Switch88.fibers]
  simp only [sum_const,nsmul_eq_mul]
  let B := A88N15.box N 0.105 0.1345 0.27 0.5675
  refine (Article169.A93N05.image_weight B (expense N)
    (fun m => mul_nonneg (Nat.cast_nonneg _) (quote_nn _ _))).trans ?_
  unfold B
  rw [A88N15.box,sum_sigma]
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left (integral hn) (scale_nn N)).trans_eq
    (by unfold scale; ring))
  rw [mul_sum]
  refine sum_le_sum fun r hr => ?_
  obtain ⟨_,hl,hu⟩ := mem_filter.mp hr
  have h := sum_le_sum (s:=A88N15.side N 0.27 0.5675 r) fun _ hs => cell hn hr hs
  rw [← sum_filter,← mul_sum] at h
  rw [← mul_assoc]
  refine h.trans (mul_le_mul_of_nonneg_left (le_trans ?_ (row hn hl hu))
    (mul_nonneg (scale_nn N) (by positivity)))
  refine sum_le_sum_of_subset_of_nonneg (fun _ hm => (mem_filter.mp hm).2) ?_
  intro s hs _
  obtain ⟨_,ha,hb⟩ := mem_filter.mp hs
  exact mul_nonneg (W_nn _ _) (kernel_nn hl hu ha hb)

open C86N05 (rem)
open Switch88 (loadAt)
open A88N15 (key_facts factors exceptional_card)

/-- Direct transfer of the clipped amount, including exceptional prime outputs. -/
theorem high_sum (hn : threshold ≤ N) (he : Even N) :
    (∑ p ∈ triples N, high (adjusted N p)) ≤ 0.048427982031 * H N := by
  let S := full N
  let T := triples N \ exceptional N
  have ht (p : ℕ) (hp : p ∈ T) : key N p ∈ region S N ∧ rem N (key N p) = p ∧
      p.Prime ∧ A86N09.z N < p ∧ high (adjusted N p) = quote N (key N p).1 := by
    obtain ⟨hp,hx⟩ := mem_sdiff.mp hp
    obtain ⟨ha,hg⟩ := Article169.A90N04.Ordered.ordered hn hp
    obtain ⟨h1,h2,h3,h4,h5⟩ := key_facts hn ha hx
    exact ⟨h1,h2,h3,h4,by rw [quote,ite_eq_left hg,h5]⟩
  have hsub : T.image (key N) ⊆ region S N := by
    intro v hv
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hv
    exact (ht p hp).1
  have hinj : Set.InjOn (key N) (↑T) := by
    intro p hp q hq eq
    exact (ht p hp).2.1.symm.trans ((congrArg (rem N) eq).trans (ht q hq).2.1)
  have hgood : ∑ p ∈ T, high (adjusted N p) ≤ ∑ v ∈ region S N, quote N v.1 * loadAt N v := by
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub (fun v _ _ =>
      mul_nonneg (quote_nn N _) (Product86.nonnegative hn _)))
    rw [sum_image hinj]
    refine sum_le_sum fun p hp => ?_
    obtain ⟨_,heq,hp',hz,hu⟩ := ht p hp
    rw [Switch88.loadAt,heq,C86N05.pay_prime hn hp' hz,mul_one,hu]
  have hbad : ∑ p ∈ triples N ∩ exceptional N, high (adjusted N p) ≤
      ((exceptional N).card:ℝ) := by
    apply le_trans (b:=∑ _p ∈ triples N ∩ exceptional N, (1:ℝ))
    · refine sum_le_sum fun p hp => ?_
      obtain ⟨_,_,r,s,t,_,_,_,_,_,_,_,_,_,_,hc⟩ := factors hn (mem_inter.mp hp).1
      unfold high
      exact max_le (by linarith only [hc,BG01.pay_nonneg N s,BG01.pay_nonneg N t]) zero_le_one
    simpa using (Nat.cast_le (α:=ℝ)).mpr (card_le_card
      (show triples N ∩ exceptional N ⊆ exceptional N from inter_subset_right))
  have hpay : ∀ m ∈ S, 0 ≤ quote N m ∧ quote N m ≤ 1 := by
    intro m hm
    refine ⟨quote_nn N m,?_⟩
    unfold quote
    split
    · unfold high
      exact max_le (by linarith only [show unit N m ≤ 0.178 from min_le_left _ _]) zero_le_one
    exact zero_le_one
  have h := Switch88.weighted hn he (Band88.admissible hn (Subset.refl S)) _ hpay
  have hv := mul_le_mul_of_nonneg_left (volume hn) (Band88.rate_nn N)
  rw [Band88.to_H] at hv
  have hs : (∑ p ∈ T, high (adjusted N p)) + ∑ p ∈ triples N ∩ exceptional N, high (adjusted N p) =
      ∑ p ∈ triples N, high (adjusted N p) := by
    rw [show T = triples N \ (triples N ∩ exceptional N) by ext a; simp [T]]
    exact sum_sdiff (show triples N ∩ exceptional N ⊆ triples N from inter_subset_left)
  change Switch88.rate N * (∑ v ∈ region S N, quote N v.1) ≤ _ at hv
  linarith only [hs,hgood,hbad,h,hv,exceptional_card hn,P13.hpos (above hn)]


#print axioms volume
#print axioms high_sum
end Side

/-- Amount by which rows priced below the cap fall short of 0.15. -/
def shortfall (N : ℕ) := ∑ p ∈ survivor N, max (0.15 - adjusted N p) 0

theorem shortfall_nn (N : ℕ) : 0 ≤ shortfall N := sum_nonneg fun _ _ => le_max_right _ _

theorem clipped (hn : threshold ≤ N) (he : Even N) :
    bill N (survivor N) + shortfall N ≤
      0.15 * (survivor N).card + 0.055005877822 * H N := by
  have hs : survivor N ⊆ target N ∪ triples N := by
    intro p hp
    have hr : p ∈ Panel87.remaining N := (mem_filter.mp (mem_sdiff.mp hp).1).1
    obtain ⟨hl,hu,h3,hb⟩ := Reduce88.shape hn hp
    rcases hb with h|h
    · exact mem_union_left _ (mem_filter.mpr ⟨hr,h.1⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr ⟨hl,by omega⟩,h.1,h3⟩)
  have h := sum_le_sum_of_subset_of_nonneg (f:=fun p => high (adjusted N p))
    hs (fun _ _ _ => high_nn _)
  have hu : (∑ p ∈ target N ∪ triples N, high (adjusted N p)) +
      (∑ p ∈ target N ∩ triples N, high (adjusted N p)) =
      (∑ p ∈ target N, high (adjusted N p)) + ∑ p ∈ triples N, high (adjusted N p) := sum_union_inter
  have hi : 0 ≤ ∑ p ∈ target N ∩ triples N, high (adjusted N p) :=
    sum_nonneg fun _ _ => high_nn _
  have hid : bill N (survivor N) + shortfall N =
      0.15 * (survivor N).card + ∑ p ∈ survivor N, high (adjusted N p) := by
    rw [bill,shortfall,mul_comm (0.15:ℝ),← nsmul_eq_mul,← sum_const,← sum_add_distrib,← sum_add_distrib]
    refine sum_congr rfl fun p _ => ?_
    unfold high
    rcases le_total (adjusted N p) 0.15 with hp|hp
    · rw [max_eq_left (sub_nonneg.mpr hp),max_eq_right (sub_nonpos.mpr hp)]; ring
    rw [max_eq_right (sub_nonpos.mpr hp),max_eq_left (sub_nonneg.mpr hp)]; ring
  linarith only [hid,h,hi,hu,Tail.high_sum hn he,Side.high_sum hn he]

#print axioms clipped

/-- Compare against the whole old right hand side, including the signed correction. -/
theorem correction (hn : threshold ≤ N) :
    28/69 * max (debit93 N - 0.109 * (removed N).card) 0 ≤
      0.004725267775566 * H N := by
  have h : debit93 N ≤ 0.1285 * (removed N).card := min_le_right _ _
  have d : debit93 N ≤ 0.076733675333435722 * H N - prefixCredit N := min_le_left _ _
  rw [mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 28/69),max_le_iff]
  constructor <;> linarith only [h,d,A90N14.prefix_nn hn,P13.hpos (above hn)]

theorem signed (hn : threshold ≤ N) (he : Even N) :
    bill N (survivor N) + shortfall N +
      28/69 * max (debit93 N - 0.109 * (removed N).card) 0 ≤
      0.15 * (survivor N).card + 0.059731145597566 * H N := by
  linarith only [clipped hn he,correction hn]

theorem direct (hn : threshold ≤ N) (he : Even N) :
    floorThree N - debit93 N + Bill88.reserve N + shortfall N -
      (0.15 * (survivor N).card + 0.055005877822 * H N) <
      0.178 * ((D b170 N:ℝ) - (3439258:ℝ)/10^12 * H N) := by
  change _ < 0.178 * gap N
  have h := A93N05.sharp hn he
  unfold Bill88.net at h
  linarith only [h,clipped hn he]

#print axioms signed
#print axioms direct

/- Retain the distance from the largest possible second factor in each
off-diagonal cell. The linear correction sums by finite differences. -/
namespace Prefix
open A88N15 (unit unit_nonneg volume area accumulate)
open A90N04.Ordered.Grid (X Z x z cell price)
open B90N10.Prefix (billW quote grid_cover no_cell)
open C86N05 (partners)
open A93N05 (factor)
open private Article169.A93N05.grid_sum Article169.A93N05.local_bound
  Article169.A93N05.weighted from A93N05
open private Article169.A90N04.Ordered.Grid.x_bounds
  Article169.A90N04.Ordered.Grid.z_bounds
  Article169.A90N04.Ordered.Grid.rounded
  Article169.A90N04.Ordered.Grid.partner_scaled from A90N04
open private Article169.A88N15.sum_acc from A88N15
variable {i j : ℕ}

def distance (i j : ℕ) : ℝ := if j < i+7 then 0 else 631 + (i:ℝ) - j

private theorem line (hi : i < 236) :
    (∑ j ∈ range 632, distance i j) = (↑((625-i)*(624+i):ℕ):ℝ)/2 := by
  let f (n : ℕ) : ℝ := (631.5+(i:ℝ))*↑(max n (i+7)) - (↑(max n (i+7)):ℝ)^2/2
  have he (j : ℕ) : distance i j = f (j+1) - f j := by
    unfold distance f
    split
    next h =>
      rw [max_eq_right (by omega : j+1 ≤ i+7),max_eq_right h.le,sub_self]
    next h =>
      rw [max_eq_left (by omega : i+7 ≤ j+1),max_eq_left (by omega : i+7 ≤ j)]
      push_cast
      ring
  simp only [he,sum_range_sub]
  unfold f
  rw [max_eq_left (by omega : i+7 ≤ 632),max_eq_right (Nat.zero_le _),
    Nat.cast_mul,Nat.cast_sub (by omega : i ≤ 625)]
  push_cast
  ring

private theorem total : ∑ i ∈ range 236, ∑ j ∈ range 632, distance i j = 43857060 := by
  have h : accumulate (fun i => (625-i)*(624+i)) 236 = 87714120 := by decide +kernel
  rw [sum_congr rfl (fun i hi => line (mem_range.mp hi)),← sum_div,
    Article169.A88N15.sum_acc,h]
  norm_num

private theorem scale_weight (hi : i < 236) (hj : j < 632) (hc : i+7 ≤ j) :
    1.00002 * (z (j+1)-x i-0.1165-0.00012499999999) +
        0.0000001215 * distance i j ≤ 0.999028 * ((billW i j:ℝ)/1000000) := by
  have hw : (Z (j+1)-X i-116500) * 1000020 ≤ 1000000 * billW i j := by
    unfold billW
    rw [min_eq_left (by unfold Z X; omega)]
    exact (Nat.lt_mul_div_succ _ (by decide : 0 < 1000000)).le
  have h := (Nat.cast_le (α:=ℝ)).mpr hw
  rw [Nat.cast_mul,Nat.cast_sub (by unfold Z X; omega : 116500 ≤ Z (j+1)-X i),
    Nat.cast_sub (by unfold Z X; omega : X i ≤ Z (j+1))] at h
  push_cast at h
  have he : z (j+1)-x i = 0.245 - 0.000125 * distance i j := by
    rw [distance,ite_eq_right (not_lt.mpr hc)]
    unfold z x Z X
    push_cast
    ring
  have hd : 0 ≤ distance i j := by
    rw [distance,ite_eq_right (not_lt.mpr hc)]
    have hu : (j:ℝ) ≤ 631 := by exact_mod_cast (show j ≤ 631 by omega)
    linarith [Nat.cast_nonneg (α:=ℝ) i]
  unfold z x at he ⊢
  linarith only [h,he,hd]

private theorem charge (hi : i < 236) (hj : j < 632) (hc : i+7 ≤ j) :
    x i * (z j-x i) * (1-z (j+1)) * (distance i j / 10^13) ≤
      0.0000001215 * distance i j * area (x i) (x (i+1)) (z j) (z (j+1)) := by
  obtain ⟨hl,hlu,hu⟩ := Article169.A90N04.Ordered.Grid.x_bounds hi
  obtain ⟨ha,hab,hb⟩ := Article169.A90N04.Ordered.Grid.z_bounds (show j < 2372 by omega)
  have hj' : (j:ℝ) ≤ 631 := by exact_mod_cast (show j ≤ 631 by omega)
  have hd : 0 ≤ distance i j := by
    rw [distance,ite_eq_right (not_lt.mpr hc)]
    linarith [Nat.cast_nonneg (α:=ℝ) i]
  have hz : z j ≤ 0.35 := by unfold z Z; push_cast; linarith
  have hx : x i*(z j-x i) ≤ 0.1345*(z j-0.1345) := by
    linarith only [mul_nonneg (show 0 ≤ 0.1345-x i by linarith)
      (show 0 ≤ z j-0.1345-x i by linarith)]
  have hD : x i*(z j-x i)*(1-z (j+1)) ≤ 0.0188400875 := by
    refine (mul_le_mul hx (sub_le_sub_left hab 1) (by linarith)
      (mul_nonneg (by norm_num) (by linarith))).trans ?_
    linarith only [mul_nonneg (sub_nonneg.mpr hz) (show 0 ≤ 0.7845-z j by linarith)]
  have h1 : x (i+1)-x i = 0.000125 := by unfold x X; push_cast; ring
  have h2 : z (j+1)-z j = 0.000125 := by unfold z Z; push_cast; ring
  rw [area,h1,h2]
  linarith only [hd,mul_le_mul_of_nonneg_right hD hd]

#print axioms total
#print axioms charge

private theorem cell_bound (hn : threshold ≤ N) (hi : i < 236) (hj : j < 632)
    (hc : i+7 ≤ j) :
    (∑ m ∈ cell N i j, unit N m * ((partners N m).card:ℝ)) +
        (distance i j / 10^13) * ((N:ℝ)/log N) ≤
      A93N05.factor i j * (price billW i j:ℝ) / 10^12 * ((N:ℝ)/log N) := by
  have hd : 0 ≤ (N:ℝ)/log N := div_nonneg (Nat.cast_nonneg _) (log_natCast_nonneg _)
  have hj' : j < 2372 := by omega
  obtain ⟨hl,hlu,hu⟩ := Article169.A90N04.Ordered.Grid.x_bounds hi
  obtain ⟨ha,hab,hb⟩ := Article169.A90N04.Ordered.Grid.z_bounds hj'
  have hM : x i * (z j-x i) * (∑ m ∈ cell N i j, unit N m * (m:ℝ)⁻¹) * 1.00002 +
      x i * (z j-x i) * (1-z (j+1)) * (distance i j / 10^13) ≤
      A93N05.factor i j * ((billW i j:ℝ)/1000000) * area (x i) (x (i+1)) (z j) (z (j+1)) := by
    rw [A93N05.factor,ite_eq_right (by omega : j ≠ i+6)]
    have har : 0 ≤ area (x i) (x (i+1)) (z j) (z (j+1)) := by
      unfold area
      exact mul_nonneg (by linarith) (by linarith)
    linarith only [Article169.A93N05.weighted hn hi hj (by omega),
      mul_le_mul_of_nonneg_right (scale_weight hi hj hc) har,charge hi hj hc]
  have hq := sum_le_sum (s:=cell N i j) (fun m hm =>
    show (1-z (j+1)) * (unit N m * ((partners N m).card:ℝ)) ≤
      (1.00002 * ((N:ℝ)/log N)) * (unit N m * (m:ℝ)⁻¹) from by
      linarith only [mul_le_mul_of_nonneg_left
        (Article169.A90N04.Ordered.Grid.partner_scaled hn hj' hm) (unit_nonneg N m)])
  rw [← mul_sum,← mul_sum] at hq
  have hr := Article169.A90N04.Ordered.Grid.rounded (w:=billW) hi hj'
    (by unfold X Z; omega)
  have hx : 0 < x i * (z j-x i) := mul_pos (by linarith) (by linarith)
  have hz : 0 < 1-z (j+1) := by linarith
  have hf : 0 ≤ A93N05.factor i j := by unfold A93N05.factor; split <;> norm_num
  apply le_of_mul_le_mul_left _ (mul_pos hx hz)
  linarith only [mul_le_mul_of_nonneg_left hq hx.le,
    mul_le_mul_of_nonneg_right hr (mul_nonneg hf hd),
    mul_le_mul_of_nonneg_right hM hd]

open Prefix88 (active)
open B89N07 (rate coeff)

theorem mass (hn : threshold ≤ N) (he : Even N) :
    volume N (active N 350000) ≤ 0.009585386185377295960 * ((N:ℝ)/log N) := by
  let f := fun m => unit N m * ((partners N m).card:ℝ)
  have h : ∀ i ∈ range 236, ∀ j ∈ range 632,
      (∑ m ∈ cell N i j, f m) + (distance i j / 10^13) * ((N:ℝ)/log N) ≤
        A93N05.factor i j * (quote i j:ℝ)/10^12 * ((N:ℝ)/log N) := by
    intro i hi j hj
    by_cases hc : j < i+6
    · rw [no_cell hn he hc,quote,ite_eq_left hc,sum_empty,distance,ite_eq_left (by omega : j < i+7)]
      simp
    rw [quote,ite_eq_right hc]
    by_cases hd : j < i+7
    · rw [distance,ite_eq_left hd,zero_div,zero_mul,add_zero]
      exact Article169.A93N05.local_bound hn (mem_range.mp hi) (mem_range.mp hj) hc
    exact cell_bound hn (mem_range.mp hi) (mem_range.mp hj) (not_lt.mp hd)
  rw [A88N15.volume_eq]
  refine (grid_cover (N:=N) (f:=f) (fun m => mul_nonneg (unit_nonneg N m) (Nat.cast_nonneg _))).trans ?_
  have ha := sum_le_sum fun i hi => sum_le_sum (h i hi)
  simp only [sum_add_distrib,← sum_mul,← sum_div] at ha
  rw [Article169.A93N05.grid_sum,total] at ha
  linarith only [ha]

theorem prepaid (hn : threshold ≤ N) (he : Even N) :
    bill N (Prefix88.cut N 350000) + B89N07.surplus N (active N 350000) ≤
      0.076698582596702902 * H N := by
  have hnn : 0 ≤ rate N := div_nonneg
    (mul_nonneg (by norm_num [coeff]) (by linarith only [Sector.cn N])) (log_natCast_nonneg N)
  have h := mul_le_mul_of_nonneg_left (mass hn he) hnn
  have hid (a : ℝ) : rate N * (a * ((N:ℝ)/log N)) = coeff * a * H N := by
    unfold rate H
    ring
  rw [hid] at h
  have ha : active N 350000 ⊆ A88N15.full N := filter_subset _ _
  unfold Prefix88.cut
  unfold coeff at h
  linarith only [h,B89N07.bill_surplus hn he (Band88.admissible hn ha),P13.hpos (above hn)]

theorem prefix_cut (hn : threshold ≤ N) (he : Even N) :
    bill N (A88N04.three N) + prefixCredit N ≤
      bill N (survivor N) + 0.076698582596702902 * H N := by
  have hs : Prefix88.cut N 350000 ⊆ B86N11.thin N :=
    Subset.trans (filter_subset _ _) (filter_subset _ _)
  have h : bill N (A88N04.three N) ≤ bill N (survivor N) + bill N (Prefix88.cut N 350000) :=
    Cut87.cut N _ _ hs
  unfold A90N14.prefixCredit
  linarith only [h,prepaid hn he]
#print axioms prefix_cut
end Prefix

/-- A nonnegative difference retained in both lower bounds. -/
def leftOver (N : ℕ) :=
  0.076698582596702902 * H N - prefixCredit N - bill N (removed N)

theorem leftOver_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ leftOver N := by
  have h := (A92N10.exact_split N).1
  unfold Bill88.net at h
  unfold leftOver
  linarith only [h,Prefix.prefix_cut hn he]

theorem sharp (hn : threshold ≤ N) (he : Even N) :
    floorThree N - 0.076698582596702902 * H N + prefixCredit N + leftOver N <
      Bill88.net N (survivor N) + 0.178 * gap N := by
  unfold leftOver
  linarith only [A92N10.lower_three hn he,(A92N10.exact_split N).1]

theorem improved (hn : threshold ≤ N) (he : Even N) :
    0.097675481764311759 * H N + A90N12.bonus N + prefixCredit N + leftOver N <
      Bill88.net N (survivor N) + 0.178 * gap N := by
  have h : 0.174374064361014661 * H N + A90N12.bonus N ≤ floorThree N := le_max_left _ _
  linarith only [h,sharp hn he]

theorem forced (hn : threshold ≤ N) (he : Even N)
    (hd : (D b170 N:ℝ) ≤ (3439258:ℝ)/10^12 * H N) :
    0.097675481764311759 * H N + A90N12.bonus N + prefixCredit N <
      Bill88.net N (survivor N) ∧
    0.042669603942311759 * H N + A90N12.bonus N + prefixCredit N +
      leftOver N + Bill88.reserve N + shortfall N < 0.15 * (survivor N).card := by
  have hg : gap N ≤ 0 := sub_nonpos.mpr hd
  have h := improved hn he
  refine ⟨by linarith only [h,hg,leftOver_nn hn he],?_⟩
  unfold Bill88.net at h
  linarith only [h,hg,clipped hn he]

/-- Weighted cancellation of the common pair count, retaining actual clipping. -/
theorem incidence (hn : threshold ≤ N) (he : Even N) :
    0.142339086406410105 * H N + A92N14.combined N + leftOver N +
      (187/268) * A93N14.tilt N <
    bill N (survivor N) + B89N19.shortfall N + 0.178 * gap N := by
  have hs := A93N14.steep hn he
  have h := improved hn he
  have heq : A93N14.unspent N = leftOver N + 0.000162125858405030 * H N := by
    unfold A93N14.unspent leftOver
    ring
  unfold Bill88.net at h hs
  unfold A92N14.combined
  linarith only [hs,h,heq,A92N14.reserve hn he,P13.hpos (above hn)]

theorem density (hn : threshold ≤ N) (he : Even N) :
    0.79965778880005676 * H N + (500/89) * (A92N14.combined N +
      leftOver N + (187/268) * A93N14.tilt N) +
      (0.0845/0.178) * (B89N19.exception N).card <
      ((survivor N ∪ B89N19.exception N).card:ℝ) + gap N := by
  have ht : survivor N ⊆ Panel87.remaining N := Subset.trans sdiff_subset (filter_subset _ _)
  rw [card_union_of_disjoint (B89N19.disjoint hn),Nat.cast_add]
  linarith only [incidence hn he,Reduce88.subset_price hn ht,
    B89N19.shortfall_le N,P13.hpos (above hn)]

theorem exclude_sparse (hn : threshold ≤ N) (he : Even N)
    (hc : ((survivor N ∪ B89N19.exception N).card:ℝ) ≤ 0.79965778880005676 * H N) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  apply sub_pos.mp (show 0 < gap N from ?_)
  linarith only [density hn he,hc,A92N14.combined_nn hn he,
    leftOver_nn hn he,A93N14.tilt_nn hn he,Nat.cast_nonneg (α:=ℝ) (B89N19.exception N).card]

#print axioms leftOver_nn
#print axioms sharp
#print axioms improved
#print axioms forced
#print axioms incidence
#print axioms density
#print axioms exclude_sparse
end Article169.A94N05
