import A95N10
import A95N14
import High95

/-! Reverse the two-prime slice using its smaller prime as the fixed factor.
The interval is closed at both ends, including the rounded lower sieve cut. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000
open scoped Classical
namespace Article169.B95N02
open Real Finset Transfer95
open Square94 (part)
open A88N05 (region)
open C86N05 (strip W)
open V04 (size)
open A86N05 (kernel primitive)
open GoldbachBelowTwo.Sieve GoldbachBelowTwo.Sieve.Linear
  GoldbachBelowTwo.Lower170 GoldbachBelowTwo.Lower170.Wire
open private Article169.A94N20.fall Article169.A94N20.eps from A94N20
variable {N m : ℕ} {l u : ℝ}

/-- Extend the decreasing-kernel estimate of Wide94 to the rounded cutoff. -/
private theorem decreasing {a b : ℝ} (ha : 0.16 ≤ a) (hab : a ≤ b) (hb : b ≤ 0.5) :
    kernel b ≤ kernel a := by
  have h1 : 0 < a := by linarith only [ha]
  have h2 : 0 < 1-a := by linarith only [hab,hb]
  apply one_div_le_one_div_of_le (show 0 < a*(1-a) by positivity)
  linarith only [mul_nonneg (sub_nonneg.mpr hab)
    (show 0 ≤ 1-b-a by linarith only [hab,hb])]

private theorem deriv {t : ℝ} (ha : 0.16 ≤ t) (hb : t ≤ 0.5) :
    HasDerivAt primitive (kernel t) t := by
  have h1 : 0 < t := by linarith only [ha]
  have h2 : 0 < 1-t := by linarith only [hb]
  have hd := ((hasDerivAt_id' t).log h1.ne').sub
    (((hasDerivAt_id' t).const_sub (1:ℝ)).log h2.ne')
  convert hd using 1
  · rfl
  unfold kernel
  field_simp
  ring

private theorem tangent {a b : ℝ} (ha : 0.16 ≤ a) (hab : a ≤ b) (hb : b ≤ 0.5) :
    kernel b * (b-a) ≤ primitive b - primitive a ∧
    primitive b - primitive a ≤ kernel a * (b-a) := by
  rcases hab.eq_or_lt with rfl|h
  · simp
  obtain ⟨x,hx,hd⟩ := exists_hasDerivAt_eq_slope primitive kernel h
    (fun t ht ↦ (deriv (ha.trans ht.1) (ht.2.trans hb)).continuousAt.continuousWithinAt)
    (fun t ht ↦ deriv (ha.trans ht.1.le) (ht.2.le.trans hb))
  exact ⟨(le_div_iff₀ (sub_pos.mpr h)).mp
    ((decreasing (ha.trans hx.1.le) hx.2.le hb).trans hd.le),
    (div_le_iff₀ (sub_pos.mpr h)).mp
      (hd.symm.le.trans (decreasing ha hx.1.le (hx.2.le.trans hb)))⟩

theorem integral (hn : threshold ≤ N) (hl : a ≤ l) (hu : l ≤ u) (ht : u ≤ 0.5) :
    (∑ p ∈ strip N l u, W N p * kernel (size N p)) ≤
      primitive u - primitive l + Article169.A94N20.eps * kernel l := by
  have ha : 0.16 ≤ l := (by norm_num [a] : 0.16 ≤ a).trans hl
  refine Article169.A94N20.fall hn ((by norm_num : (0.087:ℝ) ≤ 0.16).trans ha) hu
    kernel primitive (by unfold kernel; have : 0 < u := by linarith
                         have : 0 < 1-u := by linarith
                         positivity) ?_
  intro x y hx hxy hy
  refine ⟨decreasing (ha.trans hx) hxy (hy.trans ht),?_⟩
  rw [mul_comm]
  exact (tangent (ha.trans hx) hxy (hy.trans ht)).1

theorem ready (hn : threshold ≤ N) (hl : a ≤ l) (ht : u ≤ 0.5) :
    Ready N (strip N l u) := by
  have hL := A95N10.logpos hn
  have hN : (0:ℝ) < N := Nat.cast_pos.mpr (Nat.zero_lt_of_lt (above hn))
  have h {p : ℕ} (hp : p ∈ strip N l u) :
      p ∈ Ioc (Product85.w N) N ∧
      (∀ q, A90N09.Joint.weight N q ≠ 0 → p.Coprime q) ∧
      a * log N ≤ log ((N:ℝ)/p) := by
    obtain ⟨hp,ha,hb⟩ := mem_filter.mp hp
    obtain ⟨hr,pp⟩ := mem_filter.mp hp
    obtain ⟨hw,hc⟩ := A90N09.Joint.Flex.eligible hn pp ((le_div_iff₀ hL).mp (hl.trans ha))
    refine ⟨mem_Ioc.mpr ⟨hw,(mem_range.mp hr).le⟩,hc,?_⟩
    rw [log_div hN.ne' (Nat.cast_pos.mpr pp.pos : (0:ℝ) < p).ne']
    unfold a
    linarith only [(div_le_iff₀ hL).mp (hb.trans ht),hL]
  exact ⟨fun _ hp => (h hp).1,fun _ hp => (h hp).2.1,fun _ hp => (h hp).2.2⟩

def box (N : ℕ) (l u : ℝ) := region (strip N l u) (Transfer95.P N) N
def selected (N : ℕ) (l u : ℝ) := (box N l u).filter fun x => test N x = 1
def slice (N : ℕ) (l u : ℝ) := (part N 2).filter fun m =>
  l ≤ size N m.minFac ∧ size N m.minFac ≤ u
def low (N : ℕ) (u : ℝ) := (part N 2).filter fun m => (m.minFac:ℝ) ≤ (N:ℝ)^u

theorem cell_bound (hn : threshold ≤ N) (hl : a ≤ l) (ht : u ≤ 0.5)
    {p : ℕ} (hp : p ∈ strip N l u) :
    cells N p ≤ 1.00000000000000000000000000000000001 * ((N:ℝ)/log N) *
      (W N p * kernel (size N p)) := by
  have hr := (row hn (ready hn hl ht) hp).2.2
  have hL := A95N10.logpos hn
  have hp' := (mem_filter.mp (mem_filter.mp hp).1).2
  have hn' := Nat.cast_pos (α:=ℝ) |>.mpr (Nat.zero_lt_of_lt (above hn))
  have hp0 := Nat.cast_pos (α:=ℝ) |>.mpr hp'.pos
  have hz := (mem_filter.mp hp).2.2.trans ht
  have hv : 0 < 1 - size N p := by linarith only [hz]
  have hs : 0 < size N p := (by norm_num [a] : 0 < a).trans_le
    (hl.trans (mem_filter.mp hp).2.1)
  have e : f N p = 1 - size N p := by
    rw [f,log_div hn'.ne' hp0.ne',sub_div,div_self hL.ne',size]
  rw [e] at hr
  apply (mul_le_mul_iff_right₀ hv).mp
  refine hr.trans_eq ?_
  unfold W kernel
  field_simp

theorem min_data (hn : threshold ≤ N) (hm : m ∈ part N 2) :
    m.minFac ∈ Transfer95.P N ∧ m.minFac < N ∧
      ∃ q ∈ Transfer95.P N, m.minFac < q ∧ m = m.minFac*q := by
  obtain ⟨h1,hmN,r,q,pr,pq,hr,eq⟩ := A95N14.factors hn hm
  have hp := Nat.minFac_prime h1.ne'
  have hd := Nat.minFac_dvd m
  have hs : m.minFac = r := by
    have hl := Nat.minFac_le_of_dvd pr.two_le (show r ∣ m by rw [eq]; exact dvd_mul_right _ _)
    have hd2 : m.minFac ∣ r*q := hd.trans (dvd_of_eq eq)
    rcases hp.dvd_mul.mp hd2 with h|h
    · exact (Nat.prime_dvd_prime_iff_eq hp pr).mp h
    · have := (Nat.prime_dvd_prime_iff_eq hp pq).mp h
      omega
  have hh := (Switch95.data (k:=1) hn hm).2.2.2.2
  refine ⟨hh _ (Nat.mem_primeFactors.mpr ⟨hp,hd,by omega⟩),
    (Nat.le_of_dvd (by omega) hd).trans_lt hmN,q,?_,hs ▸ hr,?_⟩
  · apply hh
    exact Nat.mem_primeFactors.mpr ⟨pq,by rw [eq]; exact dvd_mul_left _ _,by omega⟩
  · rw [hs,eq]

theorem low_eq (hn : threshold ≤ N) (u : ℝ) : low N u = slice N a u := by
  have hL := A95N10.logpos hn
  have hn' := Nat.cast_pos (α:=ℝ) |>.mpr (Nat.zero_lt_of_lt (above hn))
  ext m
  simp only [low,slice,mem_filter]
  apply and_congr_right
  intro hm
  obtain ⟨_,hp,hl⟩ := mem_filter.mp (min_data hn hm).1
  rw [← log_le_log_iff (Nat.cast_pos.mpr hp.pos) (rpow_pos_of_pos hn' _),
    log_rpow hn',size,le_div_iff₀ hL,div_le_iff₀ hL,and_iff_right hl]

theorem cover (hn : threshold ≤ N) :
    slice N l u ⊆ (selected N l u).image A95N14.product := by
  intro m hm
  obtain ⟨hm,hl,hu⟩ := mem_filter.mp hm
  obtain ⟨hp,hmn,q,hq,_,e⟩ := min_data hn hm
  have hr : m.minFac ∈ strip N l u :=
    mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr hmn,(mem_filter.mp hp).2.1⟩,hl,hu⟩
  have hb : (m.minFac,q) ∈ box N l u :=
    mem_filter.mpr ⟨mem_product.mpr ⟨hr,hq⟩,e.symm.trans_le (A95N14.factors hn hm).2.1.le⟩
  refine mem_image.mpr ⟨(m.minFac,q),mem_filter.mpr ⟨hb,?_⟩,e.symm⟩
  simp only [test,B90N03.test,siftInd,C86N05.rem,← e]
  exact ite_eq_left (A95N14.screen hn hm).2.2

def refund (N : ℕ) (l u : ℝ) : ℝ :=
  ((selected N l u).card:ℝ) - (slice N l u).card

theorem refund_nn (hn : threshold ≤ N) : 0 ≤ refund N l u :=
  sub_nonneg.mpr (Nat.cast_le.mpr ((card_le_card (cover hn)).trans card_image_le))

theorem box_bound (hn : threshold ≤ N) (hl : a ≤ l) (hu : l ≤ u) (ht : u ≤ 0.5) :
    ((box N l u).card:ℝ) ≤ 1.00000000000000000000000000000000001 * ((N:ℝ)/log N) *
      (primitive u - primitive l + Article169.A94N20.eps * kernel l) := by
  have hv : (∑ p ∈ strip N l u, cells N p) = ((box N l u).card:ℝ) := by
    simpa [cells,box] using Clip94.fibers N (strip N l u) (Transfer95.P N)
      (fun _ ↦ True) (fun _ ↦ 1)
  have h := sum_le_sum fun p hp => cell_bound hn hl ht (p:=p) hp
  rw [hv,← mul_sum] at h
  have hL := A95N10.logpos hn
  exact h.trans (mul_le_mul_of_nonneg_left (integral hn hl hu ht) (by positivity))

def price (l u : ℝ) : ℝ :=
  coeff * 1.00000000000000000000000000000000001 *
    (primitive u - primitive l + Article169.A94N20.eps * kernel l) + 1/10^241

theorem sieve (hn : threshold ≤ N) (he : Even N) (hl : a ≤ l) (hu : l ≤ u)
    (ht : u ≤ 0.5) : ((selected N l u).card:ℝ) ≤ price l u * H N := by
  have hc : 0 ≤ CN N := by linarith only [Sector.cn N]
  have hL := A95N10.logpos hn
  have hp : 0 ≤ rate N := by unfold rate coeff; positivity
  have h : ((selected N l u).card:ℝ) ≤ ∑ x ∈ box N l u, test N x := by
    rw [selected,← sum_boole]
    refine sum_le_sum fun x _ => ?_
    split
    · exact le_of_eq (Eq.symm (by assumption))
    · exact Transfer95.nn N x
  refine (h.trans (Transfer95.transfer hn he (ready hn hl ht))).trans
    ((add_le_add (mul_le_mul_of_nonneg_left (box_bound hn hl hu ht) hp) le_rfl).trans_eq ?_)
  unfold rate Transfer95.E price H
  ring

/-- A direct bound with the extra screened rows retained for further deductions. -/
theorem bound (hn : threshold ≤ N) (he : Even N) (hu : a ≤ u) (ht : u ≤ 0.5) :
    ((low N u).card:ℝ) + refund N a u ≤ price a u * H N := by
  rw [low_eq hn,refund,add_sub_cancel]
  exact sieve hn he le_rfl hu ht

private theorem log_eq (hl : 0 < l) (hu : 0 < u) (hl' : l < 1) (hu' : u < 1) :
    primitive u - primitive l = log ((u*(1-l))/(l*(1-u))) := by
  unfold primitive
  have hp := sub_pos.mpr hu'
  have hq := sub_pos.mpr hl'
  rw [log_div (by positivity : u*(1-l) ≠ 0) (by positivity),
    log_mul hu.ne' hq.ne',log_mul hl.ne' hp.ne']
  ring

theorem price18 :
    0.74472338452809563 < price a 0.18 ∧ price a 0.18 < 0.744723384528095631 := by
  have h := Real.sum_range_sub_log_div_le (x:=((0.18-a)/(0.18+a-2*0.18*a)))
    (by norm_num [a]) 9
  unfold price
  rw [log_eq (by norm_num [a]) (by norm_num) (by norm_num [a]) (by norm_num)]
  norm_num [sum_range_succ,a,coeff,kernel,Article169.A94N20.eps] at h ⊢
  constructor <;> linarith only [(abs_le.mp h).1,(abs_le.mp h).2]

theorem low18 (hn : threshold ≤ N) (he : Even N) :
    ((low N 0.18).card:ℝ) + refund N a 0.18 < 0.744723384528095631 * H N := by
  exact (bound hn he (by norm_num [a]) (by norm_num)).trans_lt
    (mul_lt_mul_of_pos_right price18.2 (P13.hpos (above hn)))

theorem cap18 (hn : threshold ≤ N) (he : Even N) :
    ((low N 0.18).card:ℝ) < 0.744723384528095631 * H N :=
  (le_add_of_nonneg_right (refund_nn hn)).trans_lt (low18 hn he)

theorem rounding (hn : threshold ≤ N) (he : Even N) :
    ((low N (1/6)).card:ℝ) < 0.000000000000000001 * H N := by
  have hp : price a (1/6) < 0.000000000000000001 := by
    unfold price
    rw [log_eq (by norm_num [a]) (by norm_num) (by norm_num [a]) (by norm_num)]
    have h := log_le_sub_one_of_pos (by norm_num [a] :
      0 < ((1/6)*(1-a))/(a*(1-1/6)))
    norm_num [a,coeff,kernel,Article169.A94N20.eps] at h ⊢
    linarith only [h]
  exact (le_add_of_nonneg_right (refund_nn hn)).trans_lt
    ((bound hn he (by norm_num [a]) (by norm_num)).trans_lt
      (mul_lt_mul_of_pos_right hp (P13.hpos (above hn))))

open Annulus94 (small support tall)
open Composite94 (wide)
open Cover94 (primeBox primeShell)
open A94N19 (screened tight)
def above18 (N : ℕ) := (small N).filter fun (p : ℕ) => (N:ℝ)^(0.18:ℝ) < (p:ℝ)
def keep (N : ℕ) := region (above18 N) (tall N) N
def dropBox (N : ℕ) := Extent94.box N \ keep N
def kept (N : ℕ) := (keep N).filter (screened N)
def dropped (N : ℕ) := (dropBox N).filter (screened N)
def saved (N : ℕ) := ∑ x ∈ keep N, A94N19.back N x

theorem keep_sub (N : ℕ) : keep N ⊆ Extent94.box N :=
  filter_subset_filter _ (product_subset_product (filter_subset _ _) (Subset.refl _))

theorem drop_sub (hn : threshold ≤ N) : dropBox N ⊆ box N a 0.18 := by
  have hN := Nat.cast_pos (α:=ℝ) |>.mpr (Nat.zero_lt_of_lt (above hn))
  have hL := A95N10.logpos hn
  rintro ⟨p,q⟩ h
  obtain ⟨h,hk⟩ := mem_sdiff.mp h
  obtain ⟨hpq,hs⟩ := mem_filter.mp h
  obtain ⟨hp,hq⟩ := mem_product.mp hpq
  obtain ⟨pr,hl,_⟩ := Wide94.facts hn hp
  obtain ⟨hq',pq,hb⟩ := mem_filter.mp hq
  have hu : (p:ℝ) ≤ (N:ℝ)^(0.18:ℝ) := le_of_not_gt fun h =>
    hk (mem_filter.mpr ⟨mem_product.mpr ⟨mem_filter.mpr ⟨hp,h⟩,hq⟩,hs⟩)
  have ht := log_le_log (Nat.cast_pos.mpr pr.pos) hu
  have hb' := log_lt_log (rpow_pos_of_pos hN _) hb
  rw [log_rpow hN] at ht hb'
  have hpN : p < N :=
    lt_of_lt_of_le (by simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left pq.one_lt pr.pos : p < p*q) hs
  refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_filter.mpr
    ⟨mem_filter.mpr ⟨mem_range.mpr hpN,pr⟩,(by norm_num [a] : a ≤ 1/6).trans hl.le,
      (div_le_iff₀ hL).mpr ht⟩,mem_filter.mpr ⟨hq',pq,?_⟩⟩,hs⟩
  unfold a
  linarith only [hL,hb']

theorem scale (hn : threshold ≤ N) :
    1.1596118308183662606 * H N < CN N / log N * (keep N).card := by
  have hL := A95N10.logpos hn
  have hc : 0 < CN N := by linarith only [Sector.cn N]
  have hp := div_pos hc hL
  have h := (Nat.cast_le (α:=ℝ) |>.mpr (card_le_card (drop_sub hn))).trans
    (box_bound hn (by rfl) (by norm_num [a]) (by norm_num))
  have hd := mul_le_mul_of_nonneg_left h hp.le
  rw [show CN N / log N * (1.00000000000000000000000000000000001 * ((N:ℝ)/log N) *
      (primitive 0.18 - primitive a + Article169.A94N20.eps * kernel a)) =
      (1.00000000000000000000000000000000001 *
      (primitive 0.18 - primitive a + Article169.A94N20.eps * kernel a)) * H N by unfold H; ring] at hd
  have hx := price18.2
  unfold price coeff at hx
  have he : (dropBox N).card + (keep N).card = (Extent94.box N).card :=
    card_sdiff_add_card_eq_card (keep_sub N)
  have hz := Deviation94.scale hn
  rw [← he,Nat.cast_add,mul_add] at hz
  linarith only [hd,hz,mul_lt_mul_of_pos_right hx (P13.hpos (above hn)),P13.hpos (above hn)]

theorem lower (hn : threshold ≤ N) (he : Even N) :
    6.430253368605654968 * H N + saved N <
      ((kept N).card:ℝ) + (primeBox N).card := by
  have hs : above18 N ⊆ support N := (filter_subset _ _).trans (filter_subset _ _)
  have ht := (Cover94.tall_sub hn).trans (Annulus94.outer_sub hn)
  have hc : B90N03.Lower.Compatible (above18 N) (tall N) N :=
    fun _ h ↦ ⟨fun _ hm ↦ (Annulus94.eligible hn (hs hm)).2 _ h,
      fun _ hm ↦ (Annulus94.eligible hn (ht hm)).2 _ h⟩
  have h := A94N11.switched (above18 N) (tall N) hn he (A88N05.band_above hn (by norm_num))
    (Annulus94.range_sub hn hs) hc
  have hu := sum_le_sum (s:=keep N) fun x hx ↦ A94N19.pointwise hn hx
  rw [sum_sub_distrib,sum_add_distrib,sum_boole] at hu
  unfold A94N11.rate at h
  rw [mul_div_assoc] at h
  have b := (sum_le_sum_of_subset_of_nonneg (f:=A94N19.live N) (keep_sub N)
    (fun x _ _ => by unfold A94N19.live; split <;> norm_num)).trans (Composite94.wide_live hn)
  have s := scale hn
  unfold saved kept
  unfold keep at hu b s ⊢
  linarith only [h,hu,b,s,A92N20.four_small hn,P13.hpos (above hn)]

/-- Except for the rounded cut and tiny products, the reverse pair is
itself one of the removed wide rows. -/
theorem reverse (hn : threshold ≤ N) :
    low N 0.18 ⊆ (dropped N).image A95N14.product ∪ low N (1/6) ∪ A95N14.low N := by
  intro m hm
  obtain ⟨hm,hu⟩ := mem_filter.mp hm
  obtain ⟨hp,hr,q,hq,_,e⟩ := min_data hn hm
  have hN : (1:ℝ) < N := by exact_mod_cast above hn
  have h0 := zero_lt_one.trans hN
  by_cases ha : (m.minFac:ℝ) ≤ (N:ℝ)^((1:ℝ)/6)
  · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hm,ha⟩))
  by_cases hb : (q:ℝ) ≤ (N:ℝ)^(0.58824:ℝ)
  · refine mem_union_right _ (mem_Icc.mpr ⟨(A95N14.factors hn hm).1.le,Nat.le_floor ?_⟩)
    rw [e,Nat.cast_mul]
    refine (mul_le_mul hu hb (Nat.cast_nonneg _) (by positivity)).trans ?_
    rw [← rpow_add h0]
    exact rpow_le_rpow_of_exponent_le hN.le (by norm_num)
  have hrp := (mem_filter.mp hp).2.1
  have hs : m.minFac ∈ small N := by
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp hp).1,hrp,lt_of_not_ge ha⟩,?_⟩
    have hz := log_le_log (Nat.cast_pos.mpr hrp.pos) hu
    rw [log_rpow h0] at hz
    exact ((div_le_iff₀ (log_pos hN)).mpr hz).trans (by norm_num)
  have ht : q ∈ tall N := mem_filter.mpr
    ⟨(mem_filter.mp hq).1,(mem_filter.mp hq).2.1,lt_of_not_ge hb⟩
  have hx : (m.minFac,q) ∈ Extent94.box N :=
    mem_filter.mpr ⟨mem_product.mpr ⟨hs,ht⟩,e.symm.trans_le (A95N14.factors hn hm).2.1.le⟩
  have hk : (m.minFac,q) ∉ keep N := by
    intro h
    exact (not_lt.mpr hu) (mem_filter.mp (mem_product.mp (mem_filter.mp h).1).1).2
  refine mem_union_left _ (mem_union_left _ (mem_image.mpr
    ⟨(m.minFac,q),mem_filter.mpr ⟨mem_sdiff.mpr ⟨hx,hk⟩,?_⟩,e.symm⟩))
  simp only [screened,C86N05.rem,← e]
  exact A95N14.screen hn hm

theorem account (hn : threshold ≤ N) (he : Even N) :
    6.430253368605654966 * H N + saved N + (low N 0.18).card <
      ((wide N).card:ℝ) + (primeBox N).card := by
  have h : (low N 0.18).card ≤ (dropped N).card + (low N (1/6)).card + (A95N14.low N).card :=
    (card_le_card (reverse hn)).trans ((card_union_le _ _).trans
      (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add card_image_le le_rfl)) le_rfl))
  have hd : Disjoint (kept N) (dropped N) := disjoint_left.mpr fun _ hx hy =>
    (mem_sdiff.mp (mem_filter.mp hy).1).2 (mem_filter.mp hx).1
  have hs : kept N ∪ dropped N ⊆ wide N := union_subset
    (filter_subset_filter _ (keep_sub N)) (filter_subset_filter _ sdiff_subset)
  have hu := card_le_card hs
  rw [card_union_of_disjoint hd] at hu
  have hr := Nat.cast_le (α:=ℝ) |>.mpr h
  have hh := Nat.cast_le (α:=ℝ) |>.mpr hu
  push_cast at hr hh
  linarith only [hr,hh,lower hn he,rounding hn he,A95N14.low_bound hn,P13.hpos (above hn)]

/-- Replace the old lower bound by its exact surplus, retaining back payments
only on the rows outside the slice. -/
def surplus (N : ℕ) : ℝ := ((wide N).card:ℝ) + (primeBox N).card -
    6.94645628288836445234780 * H N - saved N

theorem net18 (hn : threshold ≤ N) (he : Even N) :
    ((low N 0.18).card:ℝ) - surplus N < 0.516202914282709487 * H N := by
  unfold surplus
  linarith only [account hn he,P13.hpos (above hn)]

open Distinct94 (W_sub T_sub outputs accepted composites orientations separate)
open C86N05 (rem)
theorem aggregate (hn : threshold ≤ N) (he : Even N) :
    13.8935542255852777722999 * H N + 2 * (surplus N + saved N) + A94N19.gain N <
      2 * ((outputs N).card:ℝ) := by
  have dw : Disjoint (wide N) (primeBox N) := by
    refine disjoint_left.mpr fun x h k ↦ ?_
    exact (mem_filter.mp h).2.2.1 (mem_filter.mp k).2
  have dt : Disjoint (tight N) (primeShell N) := by
    refine disjoint_left.mpr fun x h k ↦ ?_
    exact (mem_filter.mp h).2.2.1 (mem_filter.mp (mem_sdiff.mp k).1).2
  have h := Nat.cast_le (α:=ℝ) |>.mpr (orientations N)
  rw [show (Distinct94.T N).card = _ from card_union_of_disjoint dt] at h
  push_cast at h
  unfold outputs
  rw [image_union,card_union_of_disjoint (separate hn),
    card_image_of_injOn ((Composite94.residue_injective hn).mono (W_sub N)),
    show (Distinct94.W N).card = _ from card_union_of_disjoint dw]
  push_cast
  unfold surplus
  linarith only [h,Composite94.narrow_bound hn he,P13.hpos (above hn)]

def restCredit (N : ℕ) : ℝ :=
  saved N + A94N19.gain N / 2 + (A93N10.hits N).card + A95N10.refund N

def rest2 (N : ℕ) := part N 2 \ low N 0.18

theorem restCredit_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ restCredit N := by
  have hs : 0 ≤ saved N := sum_nonneg fun _ _ => le_max_left _ _
  have hg := A94N19.gain_nn hn he
  have hr := A95N10.refund_nn hn
  unfold restCredit
  positivity

theorem restored (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N + 0.5185767457606211852498 * H N +
      surplus N + restCredit N < (D b170 N:ℝ) + (part N 2).card := by
  have hs : accepted N ⊆ outputs N := filter_subset _ _
  have h := congrArg (Nat.cast (R:=ℝ)) (card_sdiff_add_card_eq_card hs)
  rw [Nat.cast_add] at h
  have hc : (composites N).card ≤ (Square94.rest N).card + (Square94.repeated N).card := by
    refine (card_le_card ?_).trans (card_union_le _ _)
    intro m hm
    by_cases hsf : Squarefree m
    · exact mem_union_left _ (mem_filter.mpr ⟨hm,hsf⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨(mem_filter.mp hm).1,hsf⟩)
  have ht := Nat.cast_le (α:=ℝ) |>.mpr hc
  rw [Nat.cast_add,Square94.pieces hn,
    show Icc 2 6 = ({2,3,4,5,6} : Finset ℕ) by decide] at ht
  simp only [sum_insert (by decide : 2 ∉ ({3,4,5,6} : Finset ℕ)),
    sum_insert (by decide : 3 ∉ ({4,5,6} : Finset ℕ)),
    sum_insert (by decide : 4 ∉ ({5,6} : Finset ℕ)),
    sum_insert (by decide : 5 ∉ ({6} : Finset ℕ)),sum_singleton] at ht
  unfold restCredit
  linarith only [ht,h,aggregate hn he,Distinct94.tail hn,Distinct94.split hn,
    Square94.tiny hn,A95N10.upper hn he,High95.four hn he,High95.five hn he,
    High95.six hn he,P13.hpos (above hn)]

theorem margin (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N + 0.0023738314779116982498 * H N + restCredit N <
      (D b170 N:ℝ) + (rest2 N).card := by
  have h : (rest2 N).card + (low N 0.18).card = (part N 2).card :=
    card_sdiff_add_card_eq_card (show low N 0.18 ⊆ part N 2 from filter_subset _ _)
  have e := congrArg (Nat.cast (R:=ℝ)) h
  rw [Nat.cast_add] at e
  linarith only [e,restored hn he,net18 hn he]

/-- The unadjusted half-unit estimate at a shorter endpoint. -/
theorem half (hn : threshold ≤ N) (he : Even N) :
    ((low N 0.1755289688413379).card:ℝ) < 0.5 * H N := by
  have hp : price a 0.1755289688413379 < 0.5 := by
    have h := Real.sum_range_sub_log_div_le
      (x:=((0.1755289688413379-a)/(0.1755289688413379+a-2*0.1755289688413379*a)))
      (by norm_num [a]) 7
    unfold price
    rw [log_eq (by norm_num [a]) (by norm_num) (by norm_num [a]) (by norm_num)]
    norm_num [sum_range_succ,a,coeff,kernel,Article169.A94N20.eps] at h ⊢
    linarith only [(abs_le.mp h).1,(abs_le.mp h).2]
  exact (le_add_of_nonneg_right (refund_nn hn)).trans_lt
    ((bound hn he (by norm_num [a]) (by norm_num)).trans_lt
      (mul_lt_mul_of_pos_right hp (P13.hpos (above hn))))

theorem surplus_pos (hn : threshold ≤ N) (he : Even N) : 0 < surplus N := by
  have h : saved N ≤ Composite94.saved N :=
    sum_le_sum_of_subset_of_nonneg (keep_sub N) (fun _ _ _ => le_max_left _ _)
  unfold surplus
  linarith only [h,Composite94.wide_bound hn he]

theorem rest2_eq (N : ℕ) :
    rest2 N = (part N 2).filter fun m => (N:ℝ)^(0.18:ℝ) < (m.minFac:ℝ) := by
  ext m
  simp only [rest2,mem_sdiff,low,mem_filter,not_and,not_le]
  exact ⟨fun h => ⟨h.1,h.2 h.1⟩,fun h => ⟨h.1,fun _ => h.2⟩⟩

theorem obstruction (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) ∨
    0.0023738314779116982498 * H N + restCredit N <
      (((part N 2).filter fun m => (N:ℝ)^(0.18:ℝ) < (m.minFac:ℝ)).card:ℝ) := by
  rw [← rest2_eq]
  by_cases h : (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ)
  · exact Or.inl h
  right
  linarith only [h,margin hn he]

#print axioms sieve
#print axioms bound
#print axioms price18
#print axioms cap18
#print axioms half
#print axioms account
#print axioms surplus_pos
#print axioms net18
#print axioms restored
#print axioms restCredit_nn
#print axioms margin
#print axioms obstruction
end Article169.B95N02
