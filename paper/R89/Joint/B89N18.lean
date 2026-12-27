import Close88
import A88N18
import Volume88

/-! Two cuts on the same zero-side support. The part above the first
cut uses the entire inner integral. Below the cut only the part above
the specified two-prime product is paid. The switch retains every
negative discrepancy on the selected products. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 7000000
open scoped Classical
namespace Article169.B89N18
open Finset Real Charge55
open V04 (size)
open A85N11 (adjusted)
open C86N05 (strip W)
open Cut87 (bill)
open A86N09 (z)
open A88N10 (target Idx box price prod baseline actual out events ys fee ker inner foot top
  W_nn box_nn bounds eps quad row)
open Reduce88 (survivor)
open A88N04 (three)
open Bill88 (reserve net)
open Close86 (gap)
variable {N p r s q : ℕ} {a b x y t : ℝ}

def removed (N : ℕ) (a b : ℝ) := (target N).filter fun p =>
  a ≤ size N (N-p).minFac ∨ ∀ q ∈ (N-p).primeFactors, size N q ≤ 0.9999999-b

def tiles (N : ℕ) (a b : ℝ) := (box N).filter fun i =>
  a ≤ size N i.1 ∨ b ≤ size N i.1 + size N i.2

def spare (N : ℕ) (a b : ℝ) := ∑ i ∈ tiles N a b,
  price N i * max 0 (baseline N (prod i) - actual N (prod i))

theorem spare_nn (N : ℕ) (a b : ℝ) : 0 ≤ spare N a b :=
  sum_nonneg fun _ hi => mul_nonneg (box_nn (mem_filter.mp hi).1) (le_max_left _ _)

private theorem identify (hn : threshold ≤ N) (hp : p ∈ removed N a b) (hz : z N < p) :
    ∃ i ∈ tiles N a b, adjusted N p ≤ price N i ∧ p ∈ out N i := by
  obtain ⟨ht,hm⟩ := mem_filter.mp hp
  obtain ⟨i,hi,hp',q,hq,heq⟩ := A88N10.cover hn ht hz
  refine ⟨i,mem_filter.mpr ⟨hi,?_⟩,hp',mem_image.mpr ⟨q,hq,heq⟩⟩
  obtain ⟨pr,ps,_⟩ := A88N10.data hi
  obtain ⟨hq,hprod⟩ := mem_filter.mp (mem_filter.mp hq).1
  have pq := (mem_filter.mp (mem_filter.mp hq).1).2
  have hh : N-p = i.1*i.2*q := by rw [← heq,Nat.sub_sub_self hprod]; rfl
  have hpos := Nat.mul_pos (Nat.mul_pos pr.pos ps.pos) pq.pos
  rcases hm with hm|hm
  · left
    have hd : i.1 ∣ N-p := by rw [hh]; exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
    exact hm.trans (div_le_div_of_nonneg_right (log_le_log
      (Nat.cast_pos.mpr (Nat.minFac_pos _)) (Nat.cast_le.mpr (Nat.minFac_le_of_dvd pr.one_lt hd)))
      (log_natCast_nonneg N))
  right
  have hm' := hm q (by rw [hh]; exact Nat.mem_primeFactors.mpr ⟨pq,dvd_mul_left _ _,hpos.ne'⟩)
  have hf := (mem_filter.mp (Panel87.shape hn (mem_filter.mp ht).1).1).1
  have hl := Band59.cut hn (Support77.clean hn hf)
  have hsize : size N (N-p) = size N i.1 + size N i.2 + size N q := by
    rw [hh,size,size,size,size,Nat.cast_mul,Nat.cast_mul,log_mul
      (mul_pos (Nat.cast_pos.mpr pr.pos) (Nat.cast_pos.mpr ps.pos)).ne'
      (Nat.cast_pos.mpr pq.pos).ne',
      log_mul (Nat.cast_pos.mpr pr.pos).ne' (Nat.cast_pos.mpr ps.pos).ne']
    ring
  linarith only [hsize,hl,hm']

def surplus (N : ℕ) (S : Finset Idx) := ∑ i ∈ S,
  price N i * max 0 (baseline N (prod i) - actual N (prod i))

private theorem weighed (hn : threshold ≤ N) (he : Even N) {T : Finset Idx} (ht : T ⊆ box N) :
    (∑ i ∈ T, price N i * actual N (prod i)) + surplus N T ≤
      (∑ i ∈ T, price N i * baseline N (prod i)) + H N / 10^241 := by
  let d (i : Idx) := actual N (prod i) - baseline N (prod i)
  let S := (T).filter fun i => 0 < d i
  have hs : S ⊆ box N := Subset.trans (filter_subset _ _) ht
  have h := A88N10.excess hn he (S:=S.image prod)
    (fun m hm => A88N10.ready hn m (image_mono prod hs hm))
  rw [sum_image ((A88N10.injective N).mono (show (↑S : Set Idx) ⊆ ↑(box N) from hs))] at h
  apply sub_le_iff_le_add'.mp
  rw [surplus,← sum_add_distrib,← sum_sub_distrib]
  refine le_trans ?_ h
  unfold S
  rw [sum_filter]
  refine sum_le_sum fun i hi => ?_
  obtain ⟨_,_,_,_,h1,h2,h3,h4⟩ := A88N10.data (ht hi)
  obtain ⟨_,hp,_⟩ := bounds h1 h2 h3 h4
  change price N i ≤ 1 at hp
  by_cases hx : 0 < d i
  · rw [ite_eq_left hx,max_eq_left (sub_nonpos.mpr (sub_pos.mp hx).le),mul_zero,add_zero,← mul_sub]
    exact mul_le_of_le_one_left hx.le hp
  rw [ite_eq_right hx,max_eq_right (sub_nonneg.mpr (sub_nonpos.mp (le_of_not_gt hx)))]
  ring_nf
  exact le_rfl

private theorem general (hn : threshold ≤ N) (he : Even N) {T : Finset Idx} {U : Finset ℕ}
    (ht : T ⊆ box N) (hu : U ⊆ target N) (hcov : ∀ p ∈ U, z N < p →
      ∃ i ∈ T, adjusted N p ≤ price N i ∧ p ∈ out N i) :
    bill N (U) + surplus N T ≤
      (∑ i ∈ T, price N i * baseline N (prod i)) + H N / 10^98 := by
  let f (i : Idx) (p : ℕ) := if p ∈ out N i then price N i else 0
  have hfn : ∀ i ∈ T, ∀ p, 0 ≤ f i p :=
    fun _ hi _ => ite_nonneg (box_nn (ht hi)) le_rfl
  have h : bill N (U) ≤
      ∑ p ∈ U, ((if p ∈ range (z N+1) then (1:ℝ) else 0) +
        ∑ i ∈ T, f i p) := by
    refine sum_le_sum fun p hp => ?_
    by_cases hz : z N < p
    · obtain ⟨i,hi,hp',hi'⟩ := hcov p hp hz
      refine le_add_of_nonneg_of_le (by split <;> norm_num) (le_trans ?_
        (single_le_sum (f:=fun i => f i p) (fun i hi => hfn i hi p) hi))
      simpa only [f,ite_eq_left hi'] using hp'
    rw [ite_eq_left (mem_range.mpr (by omega : p < z N+1))]
    refine le_add_of_le_of_nonneg ?_ (sum_nonneg (fun i hi => hfn i hi p))
    obtain ⟨hr,hb⟩ := mem_filter.mp (hu hp)
    have h0 := (C86N18.zero_band hn (A88N18.thin hn hr) hb).2
    have hn' : 0 ≤ Base57.cost N p := sum_nonneg fun _ _ => le_max_left _ _
    unfold Base57.score at h0
    linarith only [h0,hn']
  rw [sum_add_distrib,sum_boole,sum_comm] at h
  have h' : (((U).filter fun p => p ∈ range (z N+1)).card:ℝ) ≤ (z N:ℝ)+1 := by
    have ht := card_le_card (show ((U).filter fun p => p ∈ range (z N+1)) ⊆
        range (z N+1) from fun _ hp => (mem_filter.mp hp).2)
    rw [card_range] at ht
    exact_mod_cast ht
  have hh : (∑ i ∈ T, ∑ p ∈ U, f i p) ≤
      ∑ i ∈ T, price N i * actual N (prod i) := by
    refine sum_le_sum fun i hi => ?_
    unfold f
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ((card_le_card
      (show ((U).filter fun p => p ∈ out N i) ⊆ out N i from
        fun _ hp => (mem_filter.mp hp).2)).trans card_image_le)) (box_nn (ht hi))
  linarith only [h,h',hh,weighed hn he ht,Product86.cutoff_small hn,P13.hpos (above hn)]



theorem charge (hn : threshold ≤ N) (he : Even N) (a b : ℝ) :
    bill N (removed N a b) + spare N a b ≤
      (∑ i ∈ tiles N a b, price N i * baseline N (prod i)) + H N / 10^98 :=
  general hn he (T:=tiles N a b) (filter_subset _ _) (filter_subset _ _)
    (fun _ hp hz => identify hn hp hz)

#print axioms charge

section Diagonal
open A88N10 (c factor upperCurve floorD domain high_point fall lowerArea lowerLine mid)

private def partialArea (x y : ℝ) :=
  A88N10.factor x * ((y-c) + ((top x-c)^3-(top x-y)^3)/(3*floorD x))

private theorem upper_trunc (hn : threshold ≤ N) (ha : 0.16935 ≤ x) (hb : x ≤ c) (hl : c ≤ y) (hu : y ≤ top x) :
    (∑ s ∈ strip N c y, W N s * ker x (size N s)) ≤ partialArea x y + eps*100 := by
  have hc := (domain ha hb).2.2
  have hx : 0 < x := by linarith
  have ht : 0.35 ≤ top x := by unfold top; unfold c at hb; linarith
  have ht' : 0 < top x := by linarith
  have hd : 0.1 ≤ floorD x := by unfold floorD c; unfold c at hb; linarith
  have hd' : 0 < floorD x := by linarith
  have hf : 0 ≤ A88N10.factor x := div_nonneg (by linarith) (by positivity)
  have hnn : 0 ≤ upperCurve x y := mul_nonneg hf (by positivity)
  have hmax : upperCurve x c ≤ 100 := by
    have h1 : A88N10.factor x ≤ 10 := by
      rw [A88N10.factor,div_le_iff₀ (by positivity)]
      linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) ht 2) hx.le,hx]
    have h2 : (top x-c)^2 / floorD x ≤ 1 := by
      rw [div_le_iff₀ hd']
      have hh : top x-c ≤ 0.2 := by unfold top c; linarith
      linarith only [hd,pow_le_pow_left₀ (sub_nonneg.mpr hc) hh 2]
    exact (mul_le_mul h1 (add_le_add le_rfl h2) (by positivity) (by norm_num)).trans (by norm_num)
  have hu0 := hu
  let F (y : ℝ) := A88N10.factor x * (y - (top x-y)^3 / (3*floorD x))
  have h := fall hn (by norm_num [c] : 0.10 ≤ c) hl (upperCurve x) F hnn (by
    intro u v hu huv hv
    have hv := hv.trans hu0
    have h2 := pow_le_pow_left₀ (sub_nonneg.mpr hv) (sub_le_sub_left huv (top x)) 2
    refine ⟨mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (div_le_div_of_nonneg_right h2 hd'.le)) hf,?_⟩
    unfold F upperCurve
    rw [← mul_sub,mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ hf
    field_simp
    linarith only [mul_nonneg (sq_nonneg (v-u)) (by linarith : 0 ≤ 3*top x-u-2*v)])
  refine (sum_le_sum fun s hs => mul_le_mul_of_nonneg_left
    (high_point ha hb (mem_filter.mp hs).2.1 ((mem_filter.mp hs).2.2.trans hu)) (W_nn _ _)).trans
      (h.trans (add_le_add ?_ (mul_le_mul_of_nonneg_left hmax (by norm_num [eps]))))
  exact le_of_eq (by unfold F partialArea; ring)

private def major (x : ℝ) := 0.00024 + 9.93111*(0.2941-x) -
  57.51485*(0.2941-x)^2 - 33.94236*(0.2941-x)^3

private def primitive (x : ℝ) := -(0.00024*(0.2941-x) + 9.93111*(0.2941-x)^2/2 -
  57.51485*(0.2941-x)^3/3 - 33.94236*(0.2941-x)^4/4)

private def correction (x : ℝ) :=
  4*(x-0.1165)*(1-x-x)*mid x *
    ((top x-(0.5882-x))*(1-x-c)+(top x-(0.5882-x))^3/(3*c))

set_option maxHeartbeats 16000000 in
private theorem polynomial (hl : 0.24 ≤ x) (hh : x ≤ 0.2937) :
    lowerArea x x + partialArea x (0.5882-x) + eps*200 ≤ major x := by
  have h0 : 0 ≤ A88N10.den x x * major x - (A88N10.num x x - correction x) := by
    have h1 := sub_nonneg.mpr hl
    have h2 := sub_nonneg.mpr hh
    unfold A88N10.num A88N10.den correction mid top c eps major
    norm_num [div_eq_mul_inv]
    linarith only [pow_nonneg h1 9,mul_nonneg (pow_nonneg h1 8) h2,
      mul_nonneg (pow_nonneg h1 7) (sq_nonneg (0.2937-x)),
      mul_nonneg (pow_nonneg h1 6) (pow_nonneg h2 3),
      mul_nonneg (pow_nonneg h1 5) (pow_nonneg h2 4),
      mul_nonneg (pow_nonneg h1 4) (pow_nonneg h2 5),
      mul_nonneg (pow_nonneg h1 3) (pow_nonneg h2 6),
      mul_nonneg (sq_nonneg (x-0.24)) (pow_nonneg h2 7),
      mul_nonneg h1 (pow_nonneg h2 8),pow_nonneg h2 9]
  have hx : 0 < x := by linarith
  have hx' : 0 < 1-x := by linarith
  have hxc : 0 < 1-x-c := by unfold c; linarith
  have hxx : 0 < 1-x-x := by linarith
  have hm : 0 < mid x := by unfold mid c; linarith
  have hc : 0 < c := by norm_num [c]
  apply le_of_mul_le_mul_left _ (show 0 < A88N10.den x x by unfold A88N10.den; positivity)
  refine le_trans (le_of_eq ?_) (sub_nonneg.mp h0)
  have h1 : A88N10.den x x * lowerArea x x =
      (c-x)*(1-x)*(0.589*(1-x-mid x)*mid x - (0.411-x)*(1-x-x)*(1-x-c)) := by
    unfold A88N10.den lowerArea lowerLine
    rw [show 1-x-x-c+mid x = 1-x-mid x by unfold mid; ring]
    field_simp
    ring
  have h2 : A88N10.den x x * partialArea x (0.5882-x) =
      4*(x-0.1165)*(1-x-x)*mid x*((top x-c)*(1-x-c)+(top x-c)^3/(3*c)) - correction x := by
    unfold A88N10.den partialArea A88N10.factor floorD top correction
    unfold top
    field_simp
    ring
  rw [mul_add,mul_add,h1,h2]
  unfold A88N10.num
  ring

private theorem integral (hn : threshold ≤ N) :
    (∑ r ∈ strip N 0.24 0.2941, W N r * major (size N r)) ≤
      primitive 0.2941 - primitive 0.24 + eps*major 0.24 := by
  refine A88N10.fall hn (by norm_num) (by norm_num) major primitive (by norm_num [major]) ?_
  intro i j hi hij hj
  let X := 0.2941-i
  let Y := 0.2941-j
  have h1 : X ≤ 0.0541 := by unfold X; linarith
  have h2 : Y ≤ 0.0541 := by unfold Y; linarith
  have h3 : 0 ≤ X := by unfold X; linarith
  have h4 : 0 ≤ Y := by unfold Y; linarith
  have h5 := pow_le_pow_left₀ h3 h1 2
  have h6 := pow_le_pow_left₀ h4 h2 2
  have h7 := mul_le_mul h1 h2 h4 (by norm_num)
  have ha : 0 ≤ 9.93111 - 57.51485*(X+Y)-33.94236*(X^2+X*Y+Y^2) := by
    linarith only [h1,h2,h5,h6,h7]
  have hb : 0 ≤ 9.93111/2 - 57.51485*(X+2*Y)/3-33.94236*(X^2+2*X*Y+3*Y^2)/4 := by
    linarith only [h1,h2,h5,h6,h7]
  unfold X Y at ha hb
  unfold major primitive
  exact ⟨by linarith only [mul_nonneg (sub_nonneg.mpr hij) ha],
    by linarith only [mul_nonneg (sq_nonneg (j-i)) hb]⟩

private theorem narrowRow (hn : threshold ≤ N) (hx : 0.24 ≤ x) (hh : x ≤ 0.2941) :
    (∑ s ∈ strip N x (0.5882-x), W N s * ker x (size N s)) ≤ major x := by
  have ha : 0.16935 ≤ x := by linarith
  have hb : x ≤ c := by unfold c; linarith
  have hf : x = foot x := (max_eq_left (by linarith : 0.45-x ≤ x)).symm
  have htop : 0.5882-x ≤ top x := by unfold top; linarith
  rcases le_total x 0.2937 with h|h
  · have hc : c ≤ 0.5882-x := by unfold c; linarith
    refine (A88N10.cut_sum N (fun s => W N s * ker x (size N s)) hb hc ?_).trans ?_
    · intro s hs
      obtain ⟨hp,hl,hu⟩ := mem_filter.mp hs
      exact A88N10.inner_nn N ha hb (mem_filter.mpr ⟨hp,hf.ge.trans hl,hu.trans htop⟩)
    linarith only [A88N10.low_integral hn ha hb hf,upper_trunc hn ha hb hc htop,polynomial hx h]
  have hmax : ∀ s ∈ strip N x (0.5882-x), ker x (size N s) ≤ 5.04 := by
    intro s hs
    obtain ⟨_,hs,hu⟩ := mem_filter.mp hs
    have hD : 0.2937 * 0.2937 * 0.4118 ≤ x * size N s * (1-x-size N s) :=
      mul_le_mul (mul_le_mul h (h.trans hs) (by norm_num) (by linarith))
        (by linarith) (by norm_num) (mul_nonneg (by linarith) (by linarith))
    rw [ker,div_le_iff₀ (by linarith only [hD])]
    exact (min_le_left _ _).trans (by linarith only [hh,hD])
  have hmass := C86N05.strip_mass hn (by linarith : 0.10 ≤ x)
    (by linarith : x ≤ 0.5882-x)
  refine (sum_le_sum (fun s hs => mul_le_mul_of_nonneg_left (hmax s hs) (W_nn _ _))).trans ?_
  rw [← sum_mul]
  have hl : 0.2941-x ≤ 0.0004 := by linarith
  unfold major
  linarith only [hmass,hl,pow_le_pow_left₀ (sub_nonneg.mpr hh) hl 2,
    pow_le_pow_left₀ (sub_nonneg.mpr hh) hl 3]

def diagonal (N : ℕ) := (target N).filter fun p =>
  0.24 ≤ size N (N-p).minFac ∧ ∃ q ∈ (N-p).primeFactors, size N (N-p) - size N q ≤ 0.5882

def cross (N r : ℕ) := (strip N (size N r) (0.5882-size N r)).filter
  fun s => r ≤ s ∧ r*s ≤ N
def mesh (N : ℕ) := (strip N 0.24 0.2941).sigma (cross N)

private theorem mesh_sub (N : ℕ) : mesh N ⊆ box N := by
  intro i hi
  obtain ⟨hr,hs⟩ := mem_sigma.mp hi
  obtain ⟨pr,hl,hu⟩ := mem_filter.mp hr
  obtain ⟨hs,hord,hN⟩ := mem_filter.mp hs
  obtain ⟨ps,hs,ht⟩ := mem_filter.mp hs
  refine mem_sigma.mpr ⟨mem_filter.mpr ⟨pr,by linarith,by linarith⟩,
    mem_filter.mpr ⟨mem_filter.mpr ⟨ps,max_le hs (by linarith),?_⟩,hord,hN⟩⟩
  unfold top
  linarith

private theorem diagCover (hn : threshold ≤ N) (hp : p ∈ diagonal N) (hz : z N < p) :
    ∃ i ∈ mesh N, adjusted N p ≤ price N i ∧ p ∈ out N i := by
  obtain ⟨ht,hm,w,hw,hw'⟩ := mem_filter.mp hp
  obtain ⟨i,hi,hp',q,hq,heq⟩ := A88N10.cover hn ht hz
  refine ⟨i,?_,hp',mem_image.mpr ⟨q,hq,heq⟩⟩
  obtain ⟨pr,ps,hrs,hN,_,hh,hl,hu⟩ := A88N10.data hi
  obtain ⟨hq,hprod⟩ := mem_filter.mp (mem_filter.mp hq).1
  have pq := (mem_filter.mp (mem_filter.mp hq).1).2
  have he : N-p = i.1*i.2*q := by rw [← heq,Nat.sub_sub_self hprod]; rfl
  have hd : i.1 ∣ N-p := by rw [he]; exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have hr : 0.24 ≤ size N i.1 := hm.trans (div_le_div_of_nonneg_right (log_le_log
    (Nat.cast_pos.mpr (Nat.minFac_pos _)) (Nat.cast_le.mpr (Nat.minFac_le_of_dvd pr.one_lt hd)))
    (log_natCast_nonneg N))
  have hcut : 0.9999999 < size N (N-p) := by
    have hf := (mem_filter.mp (Panel87.shape hn (mem_filter.mp ht).1).1).1
    linarith only [Band59.cut hn (Support77.clean hn hf)]
  have hwq : w = q := by
    obtain ⟨pw,hwd,_⟩ := Nat.mem_primeFactors.mp hw
    rw [he] at hwd
    rcases pw.dvd_mul.mp hwd with h|h
    · rcases pw.dvd_mul.mp h with h|h
      · rw [(Nat.prime_dvd_prime_iff_eq pw pr).mp h] at hw'
        linarith only [hw',hh,hcut]
      rw [(Nat.prime_dvd_prime_iff_eq pw ps).mp h] at hw'
      unfold top at hu
      linarith only [hw',hr,hu,hcut]
    exact (Nat.prime_dvd_prime_iff_eq pw pq).mp h
  rw [hwq] at hw'
  have hsize : size N (N-p) = size N i.1 + size N i.2 + size N q := by
    rw [he,size,size,size,size,Nat.cast_mul,Nat.cast_mul,log_mul
      (mul_pos (Nat.cast_pos.mpr pr.pos) (Nat.cast_pos.mpr ps.pos)).ne'
      (Nat.cast_pos.mpr pq.pos).ne',
      log_mul (Nat.cast_pos.mpr pr.pos).ne' (Nat.cast_pos.mpr ps.pos).ne']
    ring
  have hrs' := (le_max_left _ _).trans hl
  obtain ⟨hr',hs'⟩ := mem_sigma.mp hi
  refine mem_sigma.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp hr').1,hr,
    by linarith only [hrs',hsize,hw']⟩,mem_filter.mpr ⟨mem_filter.mpr
    ⟨(mem_filter.mp (mem_filter.mp hs').1).1,hrs',by linarith only [hsize,hw']⟩,hrs,hN⟩⟩

private theorem diagonal_volume (hn : threshold ≤ N) :
    (∑ i ∈ mesh N, W N i.1 * (W N i.2 * ker (size N i.1) (size N i.2))) ≤
    primitive 0.2941 - primitive 0.24 + eps*major 0.24 := by
  rw [mesh,sum_sigma]
  refine le_trans ?_ (integral hn)
  refine sum_le_sum fun r hr => ?_
  obtain ⟨_,hx,hh⟩ := mem_filter.mp hr
  change (∑ s ∈ cross N r, W N r * (W N s * ker (size N r) (size N s))) ≤ _
  rw [← mul_sum]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ (narrowRow hn hx hh)) (W_nn _ _)
  refine sum_le_sum_of_subset_of_nonneg (filter_subset _ _) ?_
  intro s hs _
  obtain ⟨ps,h1,h2⟩ := mem_filter.mp hs
  exact A88N10.inner_nn N (by linarith : 0.16935 ≤ size N r) (by unfold c; linarith)
    (mem_filter.mpr ⟨ps,max_le h1 (by linarith),by unfold top; linarith⟩)

theorem diagonal_price (hn : threshold ≤ N) (he : Even N) :
    bill N (diagonal N) + surplus N (mesh N) ≤ 0.0915235 * H N := by
  have hp := (P13.hpos (above hn)).le
  have h := sum_le_sum (s:=mesh N) (fun _ hi => A88N10.pointwise hn (mesh_sub N hi))
  rw [← mul_sum] at h
  have ht := h.trans (mul_le_mul_of_nonneg_left (diagonal_volume hn) (by positivity))
  have h1 := general hn he (mesh_sub N) (U:=diagonal N) (filter_subset _ _)
    (fun _ hp hz => diagCover hn hp hz)
  have h2 : (8.001618 * 1.00002) * (primitive 0.2941 - primitive 0.24 + eps*major 0.24) +
      1/10^98 ≤ 0.0915235 := by norm_num [primitive,major,eps]
  linarith only [ht,h1,mul_le_mul_of_nonneg_right h2 hp]
#print axioms diagonal_price

theorem diagonal_window (hn : threshold ≤ N) :
    diagonal N = (A88N18.window N 0.3482 0.5882).filter
      (fun p => 0.24 ≤ size N (N-p).minFac) := by
  ext p
  constructor
  · intro hp
    obtain ⟨ht,hm,w,hw,hw'⟩ := mem_filter.mp hp
    obtain ⟨hr,hb⟩ := mem_filter.mp ht
    have ht' := A88N18.thin hn hr
    have hcore : p ∈ C86N10.core N 0.24 := by
      refine mem_filter.mpr ⟨ht',hb,fun t h => hm.trans ?_⟩
      obtain ⟨pr,hd,_⟩ := Nat.mem_primeFactors.mp h
      exact div_le_div_of_nonneg_right (log_le_log
        (Nat.cast_pos.mpr (Nat.minFac_pos _))
        (Nat.cast_le.mpr (Nat.minFac_le_of_dvd pr.one_lt hd))) (log_natCast_nonneg N)
    obtain ⟨r,s,q,pr,ps,pq,hx,hrs,hsq,hl,_,heq,_,hrr,hss,hne⟩ := C86N10.triple hn hcore
    have hsize : size N (N-p) = size N r + size N s + size N q := by
      rw [← heq,size,size,size,size,Nat.cast_mul,Nat.cast_mul,log_mul
        (mul_pos (Nat.cast_pos.mpr pr.pos) (Nat.cast_pos.mpr ps.pos)).ne'
        (Nat.cast_pos.mpr pq.pos).ne',
        log_mul (Nat.cast_pos.mpr pr.pos).ne' (Nat.cast_pos.mpr ps.pos).ne']
      ring
    have hle : size N w ≤ size N q := by
      obtain ⟨pw,hw,_⟩ := Nat.mem_primeFactors.mp hw
      rw [← heq] at hw
      rcases pw.dvd_mul.mp hw with h|h
      · rcases pw.dvd_mul.mp h with h|h
        · rw [(Nat.prime_dvd_prime_iff_eq pw pr).mp h]
          exact hrs.trans hsq
        rw [(Nat.prime_dvd_prime_iff_eq pw ps).mp h]
        exact hsq
      rw [(Nat.prime_dvd_prime_iff_eq pw pq).mp h]
    have hsum : size N r+size N s ≤ 0.5882 := by linarith only [hle,hsize,hw']
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hr,hb,r,s,q,hrr,hss,hne,pq,heq,
      by linarith only [hx],by linarith only [hsum,hrs],hrs,by linarith only [hx,hsum],
      by linarith only [hx,hrs],hsum,by linarith only [hl,hsum]⟩,hm⟩
  intro hp
  obtain ⟨hw,hm⟩ := mem_filter.mp hp
  obtain ⟨hr,hb,r,s,q,hrr,hss,_,pq,heq,_,_,_,_,_,hsum,_⟩ := mem_filter.mp hw
  have pr := Nat.prime_of_mem_primeFactors hrr
  have ps := Nat.prime_of_mem_primeFactors hss
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨hr,hb⟩,hm,q,?_,?_⟩
  · rw [← heq]
    exact Nat.mem_primeFactors.mpr ⟨pq,dvd_mul_left _ _,
      (Nat.mul_pos (Nat.mul_pos pr.pos ps.pos) pq.pos).ne'⟩
  rw [← heq,size,size,Nat.cast_mul,Nat.cast_mul,log_mul
    (mul_pos (Nat.cast_pos.mpr pr.pos) (Nat.cast_pos.mpr ps.pos)).ne'
    (Nat.cast_pos.mpr pq.pos).ne',
    log_mul (Nat.cast_pos.mpr pr.pos).ne' (Nat.cast_pos.mpr ps.pos).ne',add_div,add_div]
  unfold size at hsum
  linarith only [hsum]

def interior (N : ℕ) := survivor N \ diagonal N
def credit (N : ℕ) := reserve N - 0.0003075 * H N + surplus N (mesh N)

theorem credit_floor (hn : threshold ≤ N) (he : Even N) :
    0.356 * A78N17.plus00 N + Balance87.credit N ≤ credit N := by
  have h : 0 ≤ surplus N (mesh N) :=
    sum_nonneg fun i hi => mul_nonneg (box_nn (mesh_sub N hi)) (le_max_left _ _)
  unfold credit
  linarith only [Bill88.floor hn he,h]

theorem diagonal_margin (hn : threshold ≤ N) (he : Even N) :
    0.000075247986103125 * H N + credit N <
      bill N (interior N) + 0.178 * gap N := by
  have hsub : diagonal N ⊆ survivor N := by
    intro p hp
    obtain ⟨hr,hb⟩ := mem_filter.mp (mem_filter.mp hp).1
    have h3 := ((Panel87.shape hn hr).2.2.resolve_right (by omega)).2.1
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨hr,h3⟩,fun h =>
      zero_ne_one (hb.symm.trans (mem_filter.mp (mem_filter.mp h).1).2.1)⟩
  have h : bill N (interior N) + bill N (diagonal N) = bill N (survivor N) := sum_sdiff hsub
  have h1 := Bill88.residual hn he
  unfold Bill88.net at h1
  unfold credit
  linarith only [h,h1,diagonal_price hn he]

#print axioms diagonal_window
#print axioms credit_floor
#print axioms diagonal_margin
end Diagonal
/-! For x≥a we need the full inner integral. It is decreasing from
0.23 onwards under the quadratic certificate of A88N10. -/
def fullRate (x : ℝ) := quad 0.225 0.4824038 0.4421142 47.1083692 x
def prim (x : ℝ) := 0.4824038*(x-0.225) + 0.4421142*(x-0.225)^2/2 -
  47.1083692*(x-0.225)^3/3
def highArea (a : ℝ) := prim 0.2945 - prim a + eps * fullRate a

theorem high (hn : threshold ≤ N) (ha : 0.23 ≤ a) (hb : a ≤ 0.2945) :
    (∑ r ∈ strip N a 0.2945, W N r * inner N (size N r)) ≤ highArea a := by
  refine le_trans ?_ (A88N10.fall hn (by linarith : 0.10 ≤ a) hb fullRate prim
    (by norm_num [fullRate,quad]) ?_)
  · refine sum_le_sum fun r hr => ?_
    obtain ⟨_,hl,hh⟩ := mem_filter.mp hr
    have h1 : 0.225 ≤ size N r := by linarith
    exact mul_le_mul_of_nonneg_left
      ((A88N10.row_bound hn (by linarith) hh).trans (A88N10.certificate2 _ h1 hh)) (W_nn _ _)
  intro u v hu huv hv
  unfold fullRate quad prim
  constructor
  · linarith only [mul_nonneg (sub_nonneg.mpr huv)
      (show 0 ≤ 47.1083692*(v+u-0.45)-0.4421142 by linarith)]
  linarith only [mul_nonneg (sq_nonneg (v-u))
    (show 0 ≤ 47.1083692*(u+2*v-0.675)/3-0.4421142/2 by linarith)]

/-! For x<a only the short interval b-x ≤ y ≤ (1-x)/2 is used.
The reciprocal factor y(1-x-y) is bounded below at its left endpoint. -/
def base (b : ℝ) := 2*b-1
def line (b u v x : ℝ) := u+v*(x-base b)
def taper (b u v x : ℝ) := ((x-base b)/2 + eps)*line b u v x
def lowPrim (b u v x : ℝ) := u*(x-base b)^2/4 + v*(x-base b)^3/6 +
    eps*(u*(x-base b) + v*(x-base b)^2/2)
def lowArea (a b u v : ℝ) := lowPrim b u v a + eps*taper b u v a

variable {u v : ℝ}

private theorem low_interval (hn : threshold ≤ N) {l : ℝ} (hb : 0.16935 ≤ base b)
    (hlo : base b ≤ l) (hle : l ≤ a)
    (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (∑ r ∈ strip N l a, W N r * taper b u v (size N r)) ≤ lowArea a b u v - lowPrim b u v l := by
  have he : 0 ≤ eps := by norm_num [eps]
  refine (A88N10.rise hn (by linarith : 0.10 ≤ l) hle (taper b u v) (lowPrim b u v)
    (by have hx := sub_nonneg.mpr hlo; unfold taper line; positivity) ?_).trans_eq ?_
  · intro i j hi hij _
    have h0 := sub_nonneg.mpr (hlo.trans hi)
    have hd := sub_nonneg.mpr hij
    constructor
    · unfold taper line
      exact mul_le_mul (by linarith) (by linarith only [mul_nonneg hv hd])
        (by positivity) (by linarith)
    unfold taper line lowPrim
    linarith only [mul_nonneg (sq_nonneg (j-i)) hu,
      mul_nonneg (sq_nonneg (j-i)) (mul_nonneg hv (show 0 ≤ j+2*i-3*base b by linarith)),
      mul_nonneg (sq_nonneg (j-i)) (mul_nonneg he hv)]
  unfold lowArea
  ring

private theorem low (hn : threshold ≤ N) (hb : 0.16935 ≤ base b) (hle : base b ≤ a)
    (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (∑ r ∈ strip N (base b) a, W N r * taper b u v (size N r)) ≤ lowArea a b u v := by
  simpa [lowPrim] using low_interval hn hb le_rfl hle hu hv

def Majorant (a b u v : ℝ) : Prop :=
  ∀ x : ℝ, base b ≤ x → x ≤ a →
    x-0.1165 ≤ line b u v x * (x*(b-x)*(1-b))

private theorem narrow (hn : threshold ≤ N) (hr : r ∈ strip N 0.16935 0.2945)
    (hx : base b ≤ size N r) (ha : size N r ≤ a) (hb : 0.16935 ≤ base b)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hm : Majorant a b u v) :
    (∑ s ∈ ys N r with b ≤ size N r + size N s, W N s * ker (size N r) (size N s)) ≤
      taper b u v (size N r) := by
  obtain ⟨_,hl,hh⟩ := mem_filter.mp hr
  have hs : (ys N r).filter (fun s => b ≤ size N r + size N s) ⊆
      strip N (b-size N r) (top (size N r)) := by
    intro s hs
    obtain ⟨hs,h⟩ := mem_filter.mp hs
    obtain ⟨hs,_,h'⟩ := mem_filter.mp (mem_filter.mp hs).1
    exact mem_filter.mpr ⟨hs,by linarith,h'⟩
  have hl' : 0.10 ≤ b-size N r := by unfold base at hb; linarith
  have hh' : b-size N r ≤ top (size N r) := by unfold base at hx; unfold top; linarith
  have hline : 0 ≤ line b u v (size N r) := add_nonneg hu (mul_nonneg hv (sub_nonneg.mpr hx))
  have hmass := A88N10.mass hn hl' hh' hs
  rw [show top (size N r)-(b-size N r) = (size N r-base b)/2 by unfold top base; ring] at hmass
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hmass hline)
  rw [sum_mul]
  refine sum_le_sum fun s hs => mul_le_mul_of_nonneg_left ?_ (W_nn _ _)
  obtain ⟨hs,hbs⟩ := mem_filter.mp hs
  obtain ⟨_,hy,hy'⟩ := mem_filter.mp (mem_filter.mp hs).1
  obtain ⟨_,_,hz,hr0,hs0⟩ := bounds hl hh hy hy'
  have hD : (b-size N r)*(1-b) ≤ size N s*(1-size N r-size N s) := by
    unfold top at hy'
    linarith only [mul_nonneg (show 0 ≤ size N r+size N s-b by linarith)
      (show 0 ≤ 1-b-size N s by linarith)]
  rw [ker,div_le_iff₀ (mul_pos (mul_pos hr0 hs0) (by linarith))]
  refine (min_le_left _ _).trans ((hm _ hx ha).trans ?_)
  rw [mul_assoc (size N r),mul_assoc (size N r)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hD hr0.le) hline

def slice (N : ℕ) (a b : ℝ) (r : ℕ) :=
  ∑ s ∈ ys N r, if a ≤ size N r ∨ b ≤ size N r + size N s then
    W N r * (W N s * ker (size N r) (size N s)) else 0

private theorem slice_bound (hn : threshold ≤ N) (hr : r ∈ strip N 0.16935 0.2945)
    (hb : 0.16935 ≤ base b) (hu : 0 ≤ u) (hv : 0 ≤ v) (hm : Majorant a b u v) :
    slice N a b r ≤ (if a ≤ size N r then W N r * inner N (size N r) else 0) +
      (if base b ≤ size N r ∧ size N r ≤ a then W N r * taper b u v (size N r) else 0) := by
  by_cases ha : a ≤ size N r
  · have hz : 0 ≤ (if base b ≤ size N r ∧ size N r ≤ a then
        W N r * taper b u v (size N r) else 0) := by
      split
      · rename_i h
        have hx := sub_nonneg.mpr h.1
        exact mul_nonneg (W_nn _ _) (by unfold taper line eps; positivity)
      exact le_rfl
    refine le_add_of_le_of_nonneg ?_ hz
    simp only [slice,ha,true_or,ite_true,← mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (W_nn _ _)
    obtain ⟨_,hl,hh⟩ := mem_filter.mp hr
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ hs _ =>
      A88N10.inner_nn N hl hh hs
  simp only [slice,ha,false_or,ite_false,zero_add,← sum_filter,← mul_sum]
  by_cases hl : base b ≤ size N r
  · rw [ite_eq_left (show base b ≤ size N r ∧ size N r ≤ a from ⟨hl,(lt_of_not_ge ha).le⟩)]
    exact mul_le_mul_of_nonneg_left (narrow hn hr hl (lt_of_not_ge ha).le hb hu hv hm) (W_nn _ _)
  have he : (ys N r).filter (fun s => b ≤ size N r + size N s) = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun s hs => ?_
    obtain ⟨hs,hb'⟩ := mem_filter.mp hs
    have hy := (mem_filter.mp (mem_filter.mp hs).1).2.2
    unfold top at hy
    unfold base at hl
    linarith only [hy,hl,hb']
  simp [hl,he]

private theorem volume (hn : threshold ≤ N) (ha : 0.23 ≤ a) (ha' : a ≤ 0.2945)
    (hb : 0.16935 ≤ base b) (hle : base b ≤ a)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hm : Majorant a b u v) :
    (∑ i ∈ tiles N a b, W N i.1 * (W N i.2 * ker (size N i.1) (size N i.2))) ≤
      highArea a + lowArea a b u v := by
  rw [tiles,sum_filter,A88N10.box,sum_sigma]
  change (∑ r ∈ strip N 0.16935 0.2945, slice N a b r) ≤ _
  refine (sum_le_sum (fun r hr => slice_bound hn hr hb hu hv hm)).trans ?_
  rw [sum_add_distrib,← sum_filter,← sum_filter]
  have h1 : (strip N 0.16935 0.2945).filter (fun r => a ≤ size N r) =
      strip N a 0.2945 := by
    ext r
    simp only [strip,mem_filter]
    constructor
    · exact fun h => ⟨h.1.1,h.2,h.1.2.2⟩
    exact fun h => ⟨⟨h.1,by linarith only [h.2.1,ha],h.2.2⟩,h.2.1⟩
  have h2 : (strip N 0.16935 0.2945).filter (fun r => base b ≤ size N r ∧ size N r ≤ a) =
      strip N (base b) a := by
    ext r
    simp only [strip,mem_filter]
    constructor
    · exact fun h => ⟨h.1.1,h.2⟩
    exact fun h => ⟨⟨h.1,hb.trans h.2.1,h.2.2.trans ha'⟩,h.2⟩
  rw [h1,h2]
  exact add_le_add (high hn ha ha') (low hn hb hle hu hv)

def rate (a b u v : ℝ) :=
  (8.001618 * 1.00002) * (highArea a + lowArea a b u v) + 1/10^98

theorem switch_bound (hn : threshold ≤ N) (he : Even N)
    (ha : 0.23 ≤ a) (ha' : a ≤ 0.2945) (hb : 0.16935 ≤ base b) (hle : base b ≤ a)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hm : Majorant a b u v) :
    bill N (removed N a b) + spare N a b ≤ rate a b u v * H N := by
  have hp := (P13.hpos (above hn)).le
  have h := sum_le_sum (s:=tiles N a b) (fun _ hi => A88N10.pointwise hn (mem_filter.mp hi).1)
  rw [← mul_sum] at h
  have ht := h.trans (mul_le_mul_of_nonneg_left (volume hn ha ha' hb hle hu hv hm) (by positivity))
  unfold rate
  linarith only [charge hn he a b,ht]

theorem sub_survivor (hn : threshold ≤ N) (a b : ℝ) : removed N a b ⊆ survivor N := by
  intro p hp
  obtain ⟨hr,hb⟩ := mem_filter.mp (mem_filter.mp hp).1
  have h3 := ((Panel87.shape hn hr).2.2.resolve_right (by omega)).2.1
  exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨hr,h3⟩,fun h =>
    zero_ne_one (hb.symm.trans (mem_filter.mp (mem_filter.mp h).1).2.1)⟩

def rest (N : ℕ) (a b : ℝ) := survivor N \ removed N a b

theorem shape (hn : threshold ≤ N) (hp : p ∈ rest N a b) :
    p ∈ A85N11.live N ∧ A81N07.u N p = 0 ∧ (N-p).primeFactorsList.length = 3 ∧
    ((Base60.b N p = 0 ∧ 0.16935 ≤ size N (N-p).minFac ∧ size N (N-p).minFac < a ∧
       (∃ q ∈ (N-p).primeFactors, 0.9999999-b < size N q) ∧
       ∀ q ∈ (N-p).primeFactors, size N q < 0.55) ∨
     (Base60.b N p = 1 ∧ 0.35 ≤ size N (A88N15.firstTwo (N-p)))) := by
  obtain ⟨hp,ho⟩ := mem_sdiff.mp hp
  obtain ⟨hl,hu,h3,h⟩ := Reduce88.shape hn hp
  refine ⟨hl,hu,h3,?_⟩
  rcases h with ⟨hb,hmin,_,hmax⟩|h
  · have ht : p ∈ target N := mem_filter.mpr ⟨(mem_filter.mp (mem_sdiff.mp hp).1).1,hb⟩
    have h : ¬ (a ≤ size N (N-p).minFac ∨
        ∀ q ∈ (N-p).primeFactors, size N q ≤ 0.9999999-b) := fun h => ho (mem_filter.mpr ⟨ht,h⟩)
    push Not at h
    exact .inl ⟨hb,hmin,h.1,h.2,hmax⟩
  exact .inr h

theorem margin (hn : threshold ≤ N) (he : Even N)
    (ha : 0.23 ≤ a) (ha' : a ≤ 0.2945) (hb : 0.16935 ≤ base b) (hle : base b ≤ a)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hm : Majorant a b u v) :
    (0.091291247986103125 - rate a b u v)*H N + spare N a b <
      net N (rest N a b) + 0.178 * gap N := by
  have h : bill N (rest N a b) + bill N (removed N a b) = bill N (survivor N) :=
    sum_sdiff (sub_survivor hn a b)
  have hr := Bill88.residual hn he
  unfold Bill88.net at hr ⊢
  linarith only [hr,h,switch_bound hn he ha ha' hb hle hu hv hm]

#print axioms switch_bound
#print axioms shape
#print axioms margin

private theorem price_bound (hn : threshold ≤ N) (he : Even N)
    (ha : 0.23 ≤ a) (ha' : a ≤ 0.2945) (hb : 0.16935 ≤ base b) (hle : base b ≤ a)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hm : Majorant a b u v) (ht : rate a b u v ≤ t) :
    bill N (removed N a b) + spare N a b ≤ t * H N :=
  (switch_bound hn he ha ha' hb hle hu hv hm).trans
    (mul_le_mul_of_nonneg_right ht (P13.hpos (above hn)).le)

theorem panel_cut (hn : threshold ≤ N) (he : Even N) :
    bill N (removed N 0.23 0.5882) + spare N 0.23 0.5882 ≤ 0.232053188 * H N := by
  refine price_bound (u:=2.048872) (v:=24.190132) hn he
    (by norm_num) (by norm_num) (by norm_num [base]) (by norm_num [base])
    (by norm_num) (by norm_num) ?_
    (by norm_num [rate,highArea,lowArea,lowPrim,prim,fullRate,quad,taper,line,base,eps])
  intro x hl hr
  unfold base at hl
  have hx := sub_nonneg.mpr hl
  have hy := sub_nonneg.mpr hr
  unfold line base
  linarith only [pow_nonneg hx 3,mul_nonneg (sq_nonneg (x-(2*0.5882-1))) hy,mul_nonneg hx (sq_nonneg (0.23-x)),pow_nonneg hy 3]

theorem triple_cut (hn : threshold ≤ N) (he : Even N) :
    bill N (removed N 0.253 0.5882) + spare N 0.253 0.5882 ≤ 0.166622139 * H N := by
  refine price_bound (u:=2.072457) (v:=23.970613) hn he
    (by norm_num) (by norm_num) (by norm_num [base]) (by norm_num [base])
    (by norm_num) (by norm_num) ?_
    (by norm_num [rate,highArea,lowArea,lowPrim,prim,fullRate,quad,taper,line,base,eps])
  intro x hl hr
  unfold base at hl
  have hx := sub_nonneg.mpr hl
  have hy := sub_nonneg.mpr hr
  unfold line base
  linarith only [pow_nonneg hx 3,mul_nonneg (sq_nonneg (x-(2*0.5882-1))) hy,mul_nonneg hx (sq_nonneg (0.253-x)),pow_nonneg hy 3]

theorem minimum_cut (hn : threshold ≤ N) (he : Even N) :
    bill N (removed N 0.264 0.625) + spare N 0.264 0.625 ≤ 0.090433713 * H N := by
  refine price_bound (u:=3.797334) (v:=23.557907) hn he
    (by norm_num) (by norm_num) (by norm_num [base]) (by norm_num [base])
    (by norm_num) (by norm_num) ?_
    (by norm_num [rate,highArea,lowArea,lowPrim,prim,fullRate,quad,taper,line,base,eps])
  intro x hl hr
  unfold base at hl
  have hx := sub_nonneg.mpr hl
  have hy := sub_nonneg.mpr hr
  unfold line base
  linarith only [pow_nonneg hx 3,mul_nonneg (sq_nonneg (x-(2*0.625-1))) hy,mul_nonneg hx (sq_nonneg (0.264-x)),pow_nonneg hy 3]

theorem mixed_cut (hn : threshold ≤ N) (he : Even N) :
    bill N (removed N 0.27 0.61) + spare N 0.27 0.61 ≤ 0.088254017 * H N := by
  refine price_bound (u:=3.093062) (v:=23.888185) hn he
    (by norm_num) (by norm_num) (by norm_num [base]) (by norm_num [base])
    (by norm_num) (by norm_num) ?_
    (by norm_num [rate,highArea,lowArea,lowPrim,prim,fullRate,quad,taper,line,base,eps])
  intro x hl hr
  unfold base at hl
  have hx := sub_nonneg.mpr hl
  have hy := sub_nonneg.mpr hr
  unfold line base
  linarith only [pow_nonneg hx 3,mul_nonneg (sq_nonneg (x-(2*0.61-1))) hy,mul_nonneg hx (sq_nonneg (0.27-x)),pow_nonneg hy 3]

theorem outer_cut (hn : threshold ≤ N) (he : Even N) :
    bill N (removed N 0.2945 0.595) + spare N 0.2945 0.595 ≤ 0.089681048 * H N := by
  refine price_bound (u:=2.383152) (v:=24.719378) hn he
    (by norm_num) (by norm_num) (by norm_num [base]) (by norm_num [base])
    (by norm_num) (by norm_num) ?_
    (by norm_num [rate,highArea,lowArea,lowPrim,prim,fullRate,quad,taper,line,base,eps])
  intro x hl hr
  unfold base at hl
  have hx := sub_nonneg.mpr hl
  have hy := sub_nonneg.mpr hr
  unfold line base
  linarith only [pow_nonneg hx 3,mul_nonneg (sq_nonneg (x-(2*0.595-1))) hy,mul_nonneg hx (sq_nonneg (0.2945-x)),pow_nonneg hy 3]

private theorem sub_three (hn : threshold ≤ N) (a b : ℝ) : removed N a b ⊆ three N :=
  Subset.trans (sub_survivor hn a b) sdiff_subset

theorem panel (hn : threshold ≤ N) (he : Even N) :
    0.000778423770805341 * H N + spare N 0.23 0.5882 <
      net N (Panel87.remaining N \ removed N 0.23 0.5882) + 0.178 * gap N := by
  have h : bill N (Panel87.remaining N \ removed N 0.23 0.5882) +
      bill N (removed N 0.23 0.5882) = bill N (Panel87.remaining N) :=
    sum_sdiff ((sub_three hn _ _).trans (filter_subset _ _))
  have hp := Bill88.panel hn he
  unfold Close87.net at hp
  unfold Bill88.net Bill88.reserve
  linarith only [h,hp,panel_cut hn he]

theorem triples (hn : threshold ≤ N) (he : Even N) :
    0.001957977770805341 * H N + spare N 0.253 0.5882 <
      net N (three N \ removed N 0.253 0.5882) + 0.178 * gap N := by
  have h : bill N (three N \ removed N 0.253 0.5882) +
      bill N (removed N 0.253 0.5882) = bill N (three N) := sum_sdiff (sub_three hn _ _)
  have hp := Bill88.triples hn he
  unfold Bill88.net at hp ⊢
  linarith only [h,hp,triple_cut hn he]

private theorem subtract (hn : threshold ≤ N) (he : Even N)
    (h : bill N (removed N a b) + spare N a b ≤ t * H N) :
    (0.091291247986103125-t) * H N + spare N a b <
      net N (rest N a b) + 0.178 * gap N := by
  have heq : bill N (rest N a b) + bill N (removed N a b) = bill N (survivor N) :=
    sum_sdiff (sub_survivor hn a b)
  have hp := Bill88.residual hn he
  unfold Bill88.net at hp ⊢
  linarith only [hp,heq,h]

theorem minimum (hn : threshold ≤ N) (he : Even N) :
    0.000857534986103125 * H N + spare N 0.264 0.625 <
      net N (rest N 0.264 0.625) + 0.178 * gap N := by
  linarith only [subtract hn he (minimum_cut hn he)]

theorem mixed (hn : threshold ≤ N) (he : Even N) :
    0.003037230986103125 * H N + spare N 0.27 0.61 <
      net N (rest N 0.27 0.61) + 0.178 * gap N := by
  linarith only [subtract hn he (mixed_cut hn he)]

theorem outer (hn : threshold ≤ N) (he : Even N) :
    0.001610199986103125 * H N + spare N 0.2945 0.595 <
      net N (rest N 0.2945 0.595) + 0.178 * gap N := by
  linarith only [subtract hn he (outer_cut hn he)]

#print axioms panel
#print axioms triples
#print axioms minimum
#print axioms mixed
#print axioms outer

/-! The other half of the same window, with the same lower limit
on the least prime. The two margin inequalities are alternatives. -/
def upper (N : ℕ) := (target N).filter fun p => 0.24 ≤ size N (N-p).minFac
def back (N : ℕ) := upper N \ diagonal N
def backMesh (N : ℕ) := (strip N 0.24 0.2945).sigma fun r =>
  (ys N r).filter fun s => 0.5882 ≤ size N r + size N s

private theorem backSub (N : ℕ) : backMesh N ⊆ box N := by
  intro i hi
  obtain ⟨hr,hs⟩ := mem_sigma.mp hi
  obtain ⟨hr,hl,hh⟩ := mem_filter.mp hr
  exact mem_sigma.mpr ⟨mem_filter.mpr ⟨hr,by linarith,hh⟩,(mem_filter.mp hs).1⟩

private theorem backCover (hn : threshold ≤ N) (hp : p ∈ back N) (hz : z N < p) :
    ∃ i ∈ backMesh N, adjusted N p ≤ price N i ∧ p ∈ out N i := by
  obtain ⟨hp,ho⟩ := mem_sdiff.mp hp
  obtain ⟨ht,hm⟩ := mem_filter.mp hp
  obtain ⟨i,hi,hp',q,hq,heq⟩ := A88N10.cover hn ht hz
  refine ⟨i,?_,hp',mem_image.mpr ⟨q,hq,heq⟩⟩
  obtain ⟨pr,ps,_,_,_,hh,_⟩ := A88N10.data hi
  obtain ⟨hq,hprod⟩ := mem_filter.mp (mem_filter.mp hq).1
  have pq := (mem_filter.mp (mem_filter.mp hq).1).2
  have he : N-p = i.1*i.2*q := by rw [← heq,Nat.sub_sub_self hprod]; rfl
  have hd : i.1 ∣ N-p := by rw [he]; exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have hr : 0.24 ≤ size N i.1 := hm.trans (div_le_div_of_nonneg_right (log_le_log
    (Nat.cast_pos.mpr (Nat.minFac_pos _)) (Nat.cast_le.mpr (Nat.minFac_le_of_dvd pr.one_lt hd)))
    (log_natCast_nonneg N))
  obtain ⟨hr',hs'⟩ := mem_sigma.mp hi
  refine mem_sigma.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp hr').1,hr,hh⟩,mem_filter.mpr ⟨hs',?_⟩⟩
  refine le_of_not_gt fun h => ho (mem_filter.mpr ⟨ht,hm,q,?_,?_⟩)
  · rw [he]
    exact Nat.mem_primeFactors.mpr ⟨pq,dvd_mul_left _ _,
      (Nat.mul_pos (Nat.mul_pos pr.pos ps.pos) pq.pos).ne'⟩
  rw [he,size,size,Nat.cast_mul,Nat.cast_mul,log_mul
    (mul_pos (Nat.cast_pos.mpr pr.pos) (Nat.cast_pos.mpr ps.pos)).ne'
    (Nat.cast_pos.mpr pq.pos).ne',
    log_mul (Nat.cast_pos.mpr pr.pos).ne' (Nat.cast_pos.mpr ps.pos).ne',add_div,add_div]
  unfold size at h
  linarith only [h]

private theorem backVolume (hn : threshold ≤ N) :
    (∑ i ∈ backMesh N, W N i.1 * (W N i.2 * ker (size N i.1) (size N i.2))) ≤
      lowArea 0.2945 0.5882 2.080771 24.696302 - lowPrim 0.5882 2.080771 24.696302 0.24 := by
  have h0 : 0.16935 ≤ base 0.5882 := by norm_num [base]
  have h1 : base 0.5882 ≤ 0.24 := by norm_num [base]
  have hm : Majorant 0.2945 0.5882 2.080771 24.696302 := by
    intro x hx hy
    unfold base at hx
    unfold line base
    have hx' := sub_nonneg.mpr hx
    have hy' := sub_nonneg.mpr hy
    linarith only [pow_nonneg hx' 3,mul_nonneg (pow_nonneg hx' 2) hy',
      mul_nonneg hx' (pow_nonneg hy' 2),pow_nonneg hy' 3]
  rw [backMesh,sum_sigma]
  refine le_trans ?_ (low_interval hn h0 h1 (by norm_num) (by norm_num) (by norm_num))
  refine sum_le_sum fun r hr => ?_
  obtain ⟨pr,hl,hh⟩ := mem_filter.mp hr
  change (∑ s ∈ ys N r with 0.5882 ≤ size N r + size N s,
    W N r * (W N s * ker (size N r) (size N s))) ≤ _
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (narrow hn (mem_filter.mpr ⟨pr,by linarith,hh⟩)
    (h1.trans hl) hh h0 (by norm_num) (by norm_num) hm) (W_nn _ _)

theorem back_price (hn : threshold ≤ N) (he : Even N) :
    bill N (back N) + surplus N (backMesh N) ≤ 0.0869986 * H N := by
  have hp := (P13.hpos (above hn)).le
  have h := sum_le_sum (s:=backMesh N) (fun _ hi => A88N10.pointwise hn (backSub N hi))
  rw [← mul_sum] at h
  have ht := h.trans (mul_le_mul_of_nonneg_left (backVolume hn) (by positivity))
  have h1 := general hn he (backSub N) (U:=back N)
    (fun _ hp => (mem_filter.mp (mem_sdiff.mp hp).1).1) (fun _ hp hz => backCover hn hp hz)
  have h2 : (8.001618 * 1.00002) * (lowArea 0.2945 0.5882 2.080771 24.696302 -
      lowPrim 0.5882 2.080771 24.696302 0.24) + 1/10^98 ≤ 0.0869986 := by
    norm_num [lowArea,lowPrim,eps,taper,line,base]
  linarith only [ht,h1,mul_le_mul_of_nonneg_right h2 hp]

theorem back_margin (hn : threshold ≤ N) (he : Even N) :
    0.004292647986103125 * H N + surplus N (backMesh N) <
      net N (survivor N \ back N) + 0.178 * gap N := by
  have hs : back N ⊆ survivor N := by
    intro p hp
    exact sub_survivor hn 0.24 0.5882 (mem_filter.mpr
      ⟨(mem_filter.mp (mem_sdiff.mp hp).1).1,.inl (mem_filter.mp (mem_sdiff.mp hp).1).2⟩)
  have h : bill N (survivor N \ back N) + bill N (back N) = bill N (survivor N) := sum_sdiff hs
  have h1 := Bill88.residual hn he
  unfold Bill88.net at h1 ⊢
  linarith only [h,h1,back_price hn he]

theorem split (N : ℕ) :
    bill N (upper N) = bill N (back N) + bill N (diagonal N) := by
  have hs : diagonal N ⊆ upper N := by
    intro p hp
    obtain ⟨ht,hr,_⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨ht,hr⟩
  exact (sum_sdiff hs).symm

#print axioms back_price
#print axioms back_margin
#print axioms split
end Article169.B89N18
