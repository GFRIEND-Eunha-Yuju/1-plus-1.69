import Tight89
import B89N16

/-! Refined switched triple charges on the original R88 support.
Each polynomial majorant is a rational identity checked by the Lean kernel.
The descending panels use the right endpoint in the inner Stieltjes estimate. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
open scoped Classical
namespace Article169.A90N16
open Finset Real
open V04 (size)
open C86N05 (strip W)
open Cut87 (bill)
open Volume88 (sideRows)
variable {N p r s : ℕ} {a b x y : ℝ}


open A88N10 (c top eps rise fall cut_sum W_nn quad integral quad_integral)
variable {l d u v : ℝ}

/-- The price changes slope at y=c. The same kernel covers the blank
triangle (d=.411-x) and the two side prices (d=.1165 or .2055). -/
def kernel (x d y : ℝ) := min (c-d) (y-d) / (x*y*(1-x-y))
def rowSum (N : ℕ) (x d l : ℝ) :=
  ∑ s ∈ strip N l (top x), W N s * kernel x d (size N s)
def rel (z : ℝ) := log z - log c
def area (x d l : ℝ) :=
  (1-x-d) * rel (1-x-l) - (1-x-c) * rel (1-x-c) + d * rel l + eps*200

lemma logHi {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    log b - log a ≤ (b-a)/a := by
  rw [← log_div hb.ne' ha.ne', sub_div, div_self ha.ne']
  exact log_le_sub_one_of_pos (div_pos hb ha)

lemma logLo {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    2 * (b-a)/(b+a) ≤ log b - log a := by
  have hb := ha.trans_le hab
  have hp : 0 < b+a := by positivity
  have ht := Real.sum_range_le_log_div (div_nonneg (sub_nonneg.mpr hab) hp.le)
    ((div_lt_one hp).mpr (by linarith)) 1
  have he : (1+(b-a)/(b+a))/(1-(b-a)/(b+a)) = b/a := by
    have h : 0 < 1-(b-a)/(b+a) := sub_pos.mpr ((div_lt_one hp).mpr (by linarith))
    rw [div_eq_div_iff h.ne' ha.ne']
    field_simp
    ring
  rw [he,log_div hb.ne' ha.ne'] at ht
  norm_num at ht
  rw [mul_div_assoc]
  linarith only [ht]

lemma high_step (_hx : x ≤ c) (hu : c ≤ u) (huv : u ≤ v) (hv : v ≤ top x) :
    (v-u)*((1-x)/(v*(1-x-v))) ≤ (log v-log (1-x-v)) - (log u-log (1-x-u)) := by
  unfold top at hv
  have hu0 : 0 < u := by unfold c at hu; linarith
  have hv0 := hu0.trans_le huv
  have hb : 0 < 1-x-v := by linarith
  have ha : 0 < 1-x-u := by linarith
  have hp : 0 < 1-x := by linarith
  have hh := logLo (mul_pos hu0 hb) (b:=v*(1-x-u))
    (by linarith only [mul_nonneg hp.le (sub_nonneg.mpr huv)])
  rw [log_mul hv0.ne' ha.ne',log_mul hu0.ne' hb.ne'] at hh
  refine le_trans ?_ (hh.trans_eq (by ring))
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  have h := mul_nonneg (sq_nonneg (v-u)) (mul_nonneg hp.le
    (show 0 ≤ 1-x-2*v by linarith))
  linarith only [h]

def lo (x d y : ℝ) := (1-x-d)/(1-x-y) - d/y
def hi (x d y : ℝ) := (c-d)*((1-x)/(y*(1-x-y)))

lemma low_sum (hn : threshold ≤ N) (hx : x ≤ c) (hd : 0 ≤ d)
    (hdl : d ≤ l) (hl : 0.2 ≤ l) (hlc : l ≤ c) :
    (∑ s ∈ strip N l c, W N s * lo x d (size N s)) ≤
      (1-x-d)*(log (1-x-l)-log (1-x-c)) - d*(log c-log l) + eps*100 := by
  have hl0 : 0 < l := by linarith
  have hc : 0 < c := by norm_num [c]
  have hxc : 0 < 1-x-c := by unfold c at *; linarith
  have hxl : 0 < 1-x-l := by linarith
  have hxd : 0 < 1-x-d := by linarith
  have h0 : 0 ≤ lo x d l := by
    rw [lo,sub_nonneg,div_le_div_iff₀ hl0 hxl]
    linarith only [mul_nonneg (sub_nonneg.mpr hdl) (show 0 ≤ 1-x by linarith)]
  have hm : lo x d c ≤ 100 := by
    refine (sub_le_self _ (div_nonneg hd hc.le)).trans ?_
    rw [div_le_iff₀ hxc]
    unfold c at *
    linarith
  have hh := rise hn (show 0.10 ≤ l by linarith) hlc (lo x d)
    (fun y => -(1-x-d)*log (1-x-y) - d*log y) h0 (by
      intro i j h1 h2 h3
      have hi0 := hl0.trans_le h1
      have hj0 := hi0.trans_le h2
      have hj : 0 < 1-x-j := by linarith
      have hi' : 0 < 1-x-i := by linarith
      unfold lo
      constructor
      · exact sub_le_sub (div_le_div_of_nonneg_left hxd.le hj (by linarith))
          (div_le_div_of_nonneg_left hd hi0 h2)
      have hl' := logHi hi0 hj0
      have hr' := logHi hi' hj
      rw [show 1-x-j-(1-x-i) = -(j-i) by ring,neg_div] at hr'
      simp only [div_eq_mul_inv] at hl' hr' ⊢
      linarith only [mul_le_mul_of_nonneg_left hl' hd,mul_le_mul_of_nonneg_left hr' hxd.le])
  linarith only [hh,mul_le_mul_of_nonneg_left hm (show 0 ≤ eps by norm_num [eps])]

lemma high_sum (hn : threshold ≤ N) (hx : x ≤ c) (_hx0 : 0.10 ≤ x)
    (hd : 0 ≤ d) (hdc : d ≤ c) :
    (∑ s ∈ strip N c (top x), W N s * hi x d (size N s)) ≤
      (c-d)*(log (1-x-c)-log c) + eps*100 := by
  have hc : 0 < c := by norm_num [c]
  have hct : c ≤ top x := by unfold top c; unfold c at hx; linarith
  have ht := hc.trans_le hct
  have he : 1-x-top x = top x := by unfold top; ring
  have hcd := sub_nonneg.mpr hdc
  have hxp : 0 < 1-x := by linarith
  have hm : hi x d c ≤ 100 := by
    have hp : 0 < 1-x-c := by linarith
    rw [hi,← mul_div_assoc,div_le_iff₀ (mul_pos hc hp)]
    unfold c at *
    linarith only [hx,mul_nonneg hd hxp.le]
  have hh := fall hn (by norm_num [c] : 0.10 ≤ c) hct (hi x d)
    (fun y => (c-d)*(log y-log (1-x-y))) (by rw [hi,he]; positivity) (by
      intro i j h1 h2 h3
      have hi0 := hc.trans_le h1
      have hj0 := hi0.trans_le h2
      have hj : 0 < 1-x-j := by linarith
      unfold hi
      constructor
      · refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hxp.le
          (mul_pos hi0 (show 0 < 1-x-i by linarith)) ?_) hcd
        linarith only [mul_nonneg (sub_nonneg.mpr h2) (show 0 ≤ 1-x-i-j by linarith)]
      linarith only [mul_le_mul_of_nonneg_left (high_step hx h1 h2 h3) hcd])
  rw [he] at hh
  linarith only [hh,mul_le_mul_of_nonneg_left hm (show 0 ≤ eps by norm_num [eps])]

theorem row_area (hn : threshold ≤ N) (hx0 : 0.10 ≤ x) (hx : x ≤ c)
    (hd : 0 ≤ d) (hdl : d ≤ l) (hl : 0.2 ≤ l) (hlc : l ≤ c) :
    x*(1-x)*rowSum N x d l ≤ area x d l := by
  have hct : c ≤ top x := by unfold top c; unfold c at hx; linarith
  have h0 : 0 < x := by linarith
  have h1 : 0 < 1-x := by unfold c at hx; linarith
  have ht : ∀ y, l ≤ y → y ≤ top x → 0 < y ∧ 0 < 1-x-y := by
    unfold top; intros; constructor <;> linarith
  rw [rowSum,mul_sum]
  refine (cut_sum N _ hlc hct (fun s hs => ?_)).trans ?_
  · obtain ⟨_,h2,h3⟩ := mem_filter.mp hs
    obtain ⟨hy,hz⟩ := ht _ h2 h3
    have hp := le_min (sub_nonneg.mpr (hdl.trans hlc)) (sub_nonneg.mpr (hdl.trans h2))
    exact mul_nonneg (mul_pos h0 h1).le (mul_nonneg (W_nn _ _)
      (div_nonneg hp (by positivity)))
  refine le_trans ?_ ((add_le_add (low_sum hn hx hd hdl hl hlc)
    (high_sum hn hx hx0 hd (hdl.trans hlc))).trans_eq (by unfold area rel; ring))
  apply add_le_add
  · refine le_of_eq (sum_congr rfl fun s hs => ?_)
    obtain ⟨_,h2,h3⟩ := mem_filter.mp hs
    obtain ⟨hy,hz⟩ := ht _ h2 (h3.trans hct)
    rw [kernel,min_eq_right (by linarith only [h3]),lo]
    field_simp
    ring
  refine le_of_eq (sum_congr rfl fun s hs => ?_)
  obtain ⟨_,h2,h3⟩ := mem_filter.mp hs
  obtain ⟨hy,hz⟩ := ht _ (hlc.trans h2) h3
  rw [kernel,min_eq_left (by linarith only [h2]),hi]
  field_simp

/-- Seven terms, with a uniform two-sided remainder on each log interval. -/
def poly (z h : ℝ) :=
  let t := 1-z/h
  0 - (t + t^2/2 + t^3/3 + t^4/4 + t^5/5 + t^6/6 + t^7/7)

def LogBand (a b k q : ℝ) : Prop := ∀ z : ℝ, a ≤ z → z ≤ b →
    poly z k + q - 0.0000004 ≤ rel z ∧ rel z ≤ poly z k + q + 0.0000004

lemma log_band {k q : ℝ} (hk : 0 < k) (hl : 0.85*k ≤ a) (hu : b ≤ 1.15*k)
    (h : |rel k - q| ≤ 1/10^10) : LogBand a b k q := by
  intro z hz hz'
  have hp : 0 < z := by linarith
  have he : |1-z/k| ≤ 0.15 := by
    have h0 : 0.85 ≤ z/k := (le_div_iff₀ hk).mpr (by linarith)
    have h1 : z/k ≤ 1.15 := (div_le_iff₀ hk).mpr (by linarith)
    rw [abs_le]; constructor <;> linarith
  have hr := Real.abs_log_sub_add_sum_range_le
    (lt_of_le_of_lt he (show (0.15:ℝ) < 1 by norm_num)) 7
  have hh : |1-z/k|^8 / (1-|1-z/k|) ≤ 0.00000039 := by
    rw [div_le_iff₀ (show 0 < 1-|1-z/k| by linarith)]
    linarith only [pow_le_pow_left₀ (abs_nonneg _) he 8,he]
  have ht := abs_le.mp (hr.trans hh)
  rw [sub_sub_cancel,log_div hp.ne' hk.ne'] at ht
  norm_num [sum_range_succ] at ht
  unfold poly rel
  dsimp
  unfold rel at h
  constructor <;> linarith only [ht.1,ht.2,(abs_le.mp h).1,(abs_le.mp h).2]

lemma center_bound {k q : ℝ} (hk : 0 < k)
    (hh : |(k-c)/(k+c)| < 1)
    (hb : let t := (k-c)/(k+c)
          let s := ∑ i ∈ range 13, t^(2*i+1)/(2*(i:ℝ)+1)
          |2*s-q| + 2*(|t|^27/(1-t^2)) ≤ 1/10^10) :
    |rel k - q| ≤ 1/10^10 := by
  have hc : 0 < c := by norm_num [c]
  have h := Real.sum_range_sub_log_div_le hh 13
  have he : (1+(k-c)/(k+c))/(1-(k-c)/(k+c)) = k/c := by
    have hp : 0 < k+c := by positivity
    have hu : 0 < 1-(k-c)/(k+c) := sub_pos.mpr ((div_lt_one hp).mpr (by linarith))
    rw [div_eq_div_iff hu.ne' hc.ne']
    field_simp
    ring
  rw [he,log_div hk.ne' hc.ne'] at h
  unfold rel
  dsimp only at hb
  rw [abs_le]
  generalize (∑ i ∈ range 13, ((k-c)/(k+c))^(2*i+1)/(2*(i:ℝ)+1)) = S at hb h
  constructor <;> linarith only [hb,(abs_le.mp h).1,(abs_le.mp h).2,
    le_abs_self (2*S-q),neg_le_abs (2*S-q)]

/-- Common polynomial estimate after the y integration. -/
def major (x d l k₁ q₁ k₂ q₂ k₃ q₃ : ℝ) :=
  (1-x-d)*(poly (1-x-l) k₁ + q₁ + 0.0000004) -
  (1-x-c)*(poly (1-x-c) k₂ + q₂ - 0.0000004) +
  d*(poly l k₃ + q₃ + 0.0000004) + eps*200

lemma apply_logs {k₁ q₁ k₂ q₂ k₃ q₃ : ℝ} (hx : x ≤ c) (hd : 0 ≤ d) (hdc : d ≤ c)
    (h₁ : rel (1-x-l) ≤ poly (1-x-l) k₁ + q₁ + 0.0000004)
    (h₂ : poly (1-x-c) k₂ + q₂ - 0.0000004 ≤ rel (1-x-c))
    (h₃ : rel l ≤ poly l k₃ + q₃ + 0.0000004) :
    area x d l ≤ major x d l k₁ q₁ k₂ q₂ k₃ q₃ := by
  have hc : 0 ≤ 1-x-c := by unfold c at *; linarith
  exact add_le_add (add_le_add (sub_le_sub (mul_le_mul_of_nonneg_left h₁ (by linarith))
    (mul_le_mul_of_nonneg_left h₂ hc)) (mul_le_mul_of_nonneg_left h₃ hd)) le_rfl

def cost (a b u v w : ℝ) := integral a b u v w + eps * (max (-v) 0 * (b-a))

lemma down_quad (hn : threshold ≤ N) (ha : 0.10 ≤ a) (hab : a ≤ b)
    {u v w : ℝ} (hu : 0 ≤ quad a u v w b) (hv : v ≤ 0) (hw : v ≤ 2*w*(b-a)) :
    (∑ r ∈ strip N a b, W N r * quad a u v w (size N r)) ≤ cost a b u v w := by
  have h := fall hn ha hab (quad a u v w)
    (fun t => u*(t-a) + v*(t-a)^2/2 - w*(t-a)^3/3) hu (by
      intro i j hi hij hj
      have h1 : 0 ≤ -v+w*(i+j-2*a) := by
        rcases le_total 0 w with h0|h0
        · linarith only [hv,mul_nonneg h0 (show 0 ≤ i+j-2*a by linarith)]
        linarith only [hw,mul_nonpos_of_nonpos_of_nonneg h0 (show 0 ≤ 2*b-i-j by linarith)]
      have h2 : 0 ≤ -v/2+w*(i+2*j-3*a)/3 := by
        rcases le_total 0 w with h0|h0
        · linarith only [hv,mul_nonneg h0 (show 0 ≤ i+2*j-3*a by linarith)]
        linarith only [hw,mul_nonpos_of_nonpos_of_nonneg h0 (show 0 ≤ 3*b-i-2*j by linarith)]
      unfold quad
      constructor
      · linarith only [mul_nonneg (sub_nonneg.mpr hij) h1]
      linarith only [mul_nonneg (sq_nonneg (j-i)) h2])
  refine h.trans_eq ?_
  rw [cost,max_eq_left (neg_nonneg.mpr hv)]
  unfold integral quad
  ring

def slice (N : ℕ) (D L : ℝ → ℝ) (a b : ℝ) :=
  ∑ r ∈ strip N a b, W N r * rowSum N (size N r) (D (size N r)) (L (size N r))

def valid (x d l : ℝ) : Prop :=
  0.10 ≤ x ∧ x ≤ c ∧ 0 ≤ d ∧ d ≤ l ∧ 0.2 ≤ l ∧ l ≤ c

variable {D L : ℝ → ℝ}

lemma cut_slice {k : ℝ} (N : ℕ) (hak : a ≤ k) (hkb : k ≤ b)
    (h : ∀ x, a ≤ x → x ≤ b → valid x (D x) (L x)) :
    slice N D L a b ≤ slice N D L a k + slice N D L k b := by
  refine cut_sum N _ hak hkb ?_
  intro r hr
  obtain ⟨_,ha,hb⟩ := mem_filter.mp hr
  obtain ⟨h0,_,_,hd,hl,hc⟩ := h _ ha hb
  refine mul_nonneg (W_nn _ _) (sum_nonneg fun s hs => mul_nonneg (W_nn _ _) ?_)
  obtain ⟨_,hy,ht⟩ := mem_filter.mp hs
  unfold top at ht
  exact div_nonneg (le_min (sub_nonneg.mpr (hd.trans hc)) (sub_nonneg.mpr (hd.trans hy)))
    (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith))

lemma panel (hn : threshold ≤ N) (ha : 0.10 ≤ a) (hab : a ≤ b)
    {u v w : ℝ} (hp : (w*(b-a)^2 ≤ u ∧ 0 ≤ v ∧ 0 ≤ w) ∨
      (0 ≤ quad a u v w b ∧ v ≤ 0 ∧ v ≤ 2*w*(b-a)))
    (hv : ∀ x, a ≤ x → x ≤ b → valid x (D x) (L x))
    (h : ∀ x, a ≤ x → x ≤ b → area x (D x) (L x) ≤ x*(1-x)*quad a u v w x) :
    slice N D L a b ≤ cost a b u v w := by
  have hq : (∑ r ∈ strip N a b, W N r * quad a u v w (size N r)) ≤ cost a b u v w := by
    rcases hp with ⟨hu,hv,hw⟩|⟨hu,hv,hw⟩
    · rw [cost,max_eq_right (neg_nonpos.mpr hv),zero_mul,mul_zero,add_zero]
      exact quad_integral hn ha hab hu hv hw
    exact down_quad hn ha hab hu hv hw
  refine le_trans ?_ hq
  refine sum_le_sum fun r hr => ?_
  obtain ⟨_,hl,hr⟩ := mem_filter.mp hr
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := hv _ hl hr
  have hx : 0 < size N r * (1-size N r) := mul_pos (by linarith) (by unfold c at h2; linarith)
  exact mul_le_mul_of_nonneg_left (le_of_mul_le_mul_left
    ((row_area hn h1 h2 h3 h4 h5 h6).trans (h _ hl hr)) hx) (W_nn _ _)

lemma band_z : LogBand 0.411 0.55 0.48 0.48850710081 := by
  apply log_band (by norm_num) (by norm_num) (by norm_num)
  apply center_bound (by norm_num) (by norm_num [c])
  norm_num [c,sum_range_succ]

lemma band_l : LogBand 0.225 0.2945 0.26 (-0.124597372076) := by
  apply log_band (by norm_num) (by norm_num) (by norm_num)
  apply center_bound (by norm_num) (by norm_num [c])
  norm_num [c,sum_range_succ]

lemma band_s : LogBand 0.57 0.65 0.6 0.711650652125 := by
  apply log_band (by norm_num) (by norm_num) (by norm_num)
  apply center_bound (by norm_num) (by norm_num [c])
  norm_num [c,sum_range_succ]

lemma band_t : LogBand 0.2155 0.245 0.23 (-0.247199694168) := by
  apply log_band (by norm_num) (by norm_num) (by norm_num)
  apply center_bound (by norm_num) (by norm_num [c])
  norm_num [c,sum_range_succ]

def blankD (x : ℝ) := 0.411-x
def blankL (x : ℝ) := max x (0.45-x)
def sideL (x : ℝ) := 0.35-x
lemma valid_blank {x : ℝ} (ha : 0.16935 ≤ x) (hb : x ≤ 0.2945) :
    valid x (blankD x) (blankL x) := by
  unfold valid blankD blankL c
  rcases le_total x (0.45-x) with h|h
  · rw [max_eq_right h]; refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> linarith
  rw [max_eq_left h]
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> linarith

lemma valid_side {x d : ℝ} (ha : 0.105 ≤ x) (hb : x ≤ 0.1345)
    (h0 : 0 ≤ d) (h1 : d ≤ 0.2055) : valid x d (sideL x) := by
  unfold valid sideL c
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> linarith

lemma major_blank0 (x : ℝ) (ha : 0.16935 ≤ x) (hb : x ≤ 0.186) :
    area x (blankD x) (blankL x) ≤ x*(1-x)*quad 0.16935 0.249166717 4.4060454 8.9499938 x := by
  unfold blankD blankL
  rw [max_eq_right (by linarith : x ≤ 0.45-x)]
  have h : area x (0.411-x) (0.45-x) ≤ major x (0.411-x) (0.45-x) 0.48 0.48850710081 0.48 0.48850710081 0.26 (-0.124597372076) := by
    apply apply_logs (by unfold c; linarith) (by linarith) (by unfold c; linarith)
    · exact (band_z _ (by linarith) (by linarith)).2
    · exact (band_z _ (by unfold c; linarith) (by unfold c; linarith)).1
    exact (band_l _ (by linarith) (by linarith)).2
  refine h.trans (sub_nonneg.mp ?_)
  have eq : x*(1-x)*quad 0.16935 0.249166717 4.4060454 8.9499938 x -
      major x (0.411-x) (0.45-x) 0.48 0.48850710081 0.48 0.48850710081 0.26 (-0.124597372076) =
      (1607330448900497159448874251962151202392578125/2379710333969124142866605966882783232)*(x-0.16935)^0*(0.186-x)^8 +
      (93681926379729761473539351641609840087890625/148731895873070258929162872930173952)*(x-0.16935)^1*(0.186-x)^7 +
      (351944595068823090363592748209533203125/21247413696152894132737553275739136)*(x-0.16935)^2*(0.186-x)^6 +
      (78975376981917987045911696468818862228515625/5311853424038223533184388318934784)*(x-0.16935)^3*(0.186-x)^5 +
      (522238428920572260585577422597122012369140625/10623706848076447066368776637869568)*(x-0.16935)^4*(0.186-x)^4 +
      (84631386867184578326832655627560335369140625/1327963356009555883296097079733696)*(x-0.16935)^5*(0.186-x)^3 +
      (52104051729215051587295221008485242814453125/1327963356009555883296097079733696)*(x-0.16935)^6*(0.186-x)^2 +
      (3508635267586044873782934179135046787109375/331990839002388970824024269933424)*(x-0.16935)^7*(0.186-x)^1 +
      (6757733420410340755143382675962028955078125/9295743492066891183072679558135872)*(x-0.16935)^8*(0.186-x)^0 := by
    unfold major poly eps c quad
    ring
  rw [eq]
  have h1 := sub_nonneg.mpr ha
  have h2 := sub_nonneg.mpr hb
  positivity

lemma piece_blank0 (hn : threshold ≤ N) : slice N blankD blankL 0.16935 0.186 ≤ 0.0047455829735 := by
  exact (panel hn (by norm_num) (by norm_num) (by norm_num [quad])
    (fun _ ha hb => valid_blank (by linarith) (by linarith)) major_blank0).trans
    (by norm_num [cost,integral,eps,max_def])

lemma major_blank1 (x : ℝ) (ha : 0.186 ≤ x) (hb : x ≤ 0.205) :
    area x (blankD x) (blankL x) ≤ x*(1-x)*quad 0.186 0.3200490347 4.10756572 5.078252 x := by
  unfold blankD blankL
  rw [max_eq_right (by linarith : x ≤ 0.45-x)]
  have h : area x (0.411-x) (0.45-x) ≤ major x (0.411-x) (0.45-x) 0.48 0.48850710081 0.48 0.48850710081 0.26 (-0.124597372076) := by
    apply apply_logs (by unfold c; linarith) (by linarith) (by unfold c; linarith)
    · exact (band_z _ (by linarith) (by linarith)).2
    · exact (band_z _ (by unfold c; linarith) (by unfold c; linarith)).1
    exact (band_l _ (by linarith) (by linarith)).2
  refine h.trans (sub_nonneg.mp ?_)
  have eq : x*(1-x)*quad 0.186 0.3200490347 4.10756572 5.078252 x -
      major x (0.411-x) (0.45-x) 0.48 0.48850710081 0.48 0.48850710081 0.26 (-0.124597372076) =
      (19008749430061815314671658436117578125/68428812189334534276767547392)*(x-0.186)^0*(0.205-x)^8 +
      (249784573470981825951758912949296875/950400169296312976066215936)*(x-0.186)^1*(0.205-x)^7 +
      (7470414981141812972728659359375/814628716539696836628185088)*(x-0.186)^2*(0.205-x)^6 +
      (7439663415413549624065122381437171875/1221943074809545254942277632)*(x-0.186)^3*(0.205-x)^5 +
      (98677818955514615938855138626628890625/4887772299238181019769110528)*(x-0.186)^4*(0.205-x)^4 +
      (32047045000104982548845698361374671875/1221943074809545254942277632)*(x-0.186)^5*(0.205-x)^3 +
      (39521065212683796661782086443703078125/2443886149619090509884555264)*(x-0.186)^6*(0.205-x)^2 +
      (12429591228225435447467510907585390625/2851200507888938928198647808)*(x-0.186)^7*(0.205-x)^1 +
      (6820520571293234407952781361455859375/22809604063111511425589182464)*(x-0.186)^8*(0.205-x)^0 := by
    unfold major poly eps c quad
    ring
  rw [eq]
  have h1 := sub_nonneg.mpr ha
  have h2 := sub_nonneg.mpr hb
  positivity

lemma piece_blank1 (hn : threshold ≤ N) : slice N blankD blankL 0.186 0.205 ≤ 0.006810736695 := by
  exact (panel hn (by norm_num) (by norm_num) (by norm_num [quad])
    (fun _ ha hb => valid_blank (by linarith) (by linarith)) major_blank1).trans
    (by norm_num [cost,integral,eps,max_def])

lemma major_blank2 (x : ℝ) (ha : 0.205 ≤ x) (hb : x ≤ 0.225) :
    area x (blankD x) (blankL x) ≤ x*(1-x)*quad 0.205 0.3962567243 3.91543379 1.8564672 x := by
  unfold blankD blankL
  rw [max_eq_right (by linarith : x ≤ 0.45-x)]
  have h : area x (0.411-x) (0.45-x) ≤ major x (0.411-x) (0.45-x) 0.48 0.48850710081 0.48 0.48850710081 0.26 (-0.124597372076) := by
    apply apply_logs (by unfold c; linarith) (by linarith) (by unfold c; linarith)
    · exact (band_z _ (by linarith) (by linarith)).2
    · exact (band_z _ (by unfold c; linarith) (by unfold c; linarith)).1
    exact (band_l _ (by linarith) (by linarith)).2
  refine h.trans (sub_nonneg.mp ?_)
  have eq : x*(1-x)*quad 0.205 0.3962567243 3.91543379 1.8564672 x -
      major x (0.411-x) (0.45-x) 0.48 0.48850710081 0.48 0.48850710081 0.26 (-0.124597372076) =
      (15885923024286571479277668265615/88017467728730410450944)*(x-0.205)^0*(0.225-x)^8 +
      (1935717819124021248671187022615/11002183466091301306368)*(x-0.205)^1*(0.225-x)^7 +
      (152792342687876788474359325/9430442970935401119744)*(x-0.205)^2*(0.225-x)^6 +
      (18439755225453648608237335498805/4715221485467700559872)*(x-0.205)^3*(0.225-x)^5 +
      (245954461656997067848319276673985/18860885941870802239488)*(x-0.205)^4*(0.225-x)^4 +
      (80167373977869762582395864736805/4715221485467700559872)*(x-0.205)^5*(0.225-x)^3 +
      (33039023333266330042861771531775/3143480990311800373248)*(x-0.205)^6*(0.225-x)^2 +
      (55029242440357553314525735345/19404203643900002304)*(x-0.205)^7*(0.225-x)^1 +
      (50991460493461796882864939348845/264052403186191231352832)*(x-0.205)^8*(0.225-x)^0 := by
    unfold major poly eps c quad
    ring
  rw [eq]
  have h1 := sub_nonneg.mpr ha
  have h2 := sub_nonneg.mpr hb
  positivity

lemma piece_blank2 (hn : threshold ≤ N) : slice N blankD blankL 0.205 0.225 ≤ 0.0087032706649 := by
  exact (panel hn (by norm_num) (by norm_num) (by norm_num [quad])
    (fun _ ha hb => valid_blank (by linarith) (by linarith)) major_blank2).trans
    (by norm_num [cost,integral,eps,max_def])

lemma major_blank3 (x : ℝ) (ha : 0.225 ≤ x) (hb : x ≤ 0.244) :
    area x (blankD x) (blankL x) ≤ x*(1-x)*quad 0.225 0.4738892308 1.01329301 58.9681349 x := by
  unfold blankD blankL
  rw [max_eq_left (by linarith : 0.45-x ≤ x)]
  have h : area x (0.411-x) x ≤ major x (0.411-x) x 0.48 0.48850710081 0.48 0.48850710081 0.26 (-0.124597372076) := by
    apply apply_logs (by unfold c; linarith) (by linarith) (by unfold c; linarith)
    · exact (band_z _ (by linarith) (by linarith)).2
    · exact (band_z _ (by unfold c; linarith) (by unfold c; linarith)).1
    exact (band_l _ (by linarith) (by linarith)).2
  refine h.trans (sub_nonneg.mp ?_)
  have eq : x*(1-x)*quad 0.225 0.4738892308 1.01329301 58.9681349 x -
      major x (0.411-x) x 0.48 0.48850710081 0.48 0.48850710081 0.26 (-0.124597372076) =
      (66582055585732413962817539333142578125/68428812189334534276767547392)*(x-0.225)^0*(0.244-x)^8 +
      (6882140008203691468411067937865234375/8553601523666816784595943424)*(x-0.225)^1*(0.244-x)^7 +
      (45650907943817635566990583203125/2443886149619090509884555264)*(x-0.225)^2*(0.244-x)^6 +
      (26895647812012838644778263847497109375/1221943074809545254942277632)*(x-0.225)^3*(0.244-x)^5 +
      (347599932927361322452521681663647340625/4887772299238181019769110528)*(x-0.225)^4*(0.244-x)^4 +
      (110802895699569923396756966839887184375/1221943074809545254942277632)*(x-0.225)^5*(0.244-x)^3 +
      (134644519243555560208943817136749053125/2443886149619090509884555264)*(x-0.225)^6*(0.244-x)^2 +
      (125910955027524928271771202779328259375/8553601523666816784595943424)*(x-0.225)^7*(0.244-x)^1 +
      (70434386696194527842275653854059878125/68428812189334534276767547392)*(x-0.225)^8*(0.244-x)^0 := by
    unfold major poly eps c quad
    ring
  rw [eq]
  have h1 := sub_nonneg.mpr ha
  have h2 := sub_nonneg.mpr hb
  positivity

lemma piece_blank3 (hn : threshold ≤ N) : slice N blankD blankL 0.225 0.244 ≤ 0.0090519739611 := by
  exact (panel hn (by norm_num) (by norm_num) (by norm_num [quad])
    (fun _ ha hb => valid_blank (by linarith) (by linarith)) major_blank3).trans
    (by norm_num [cost,integral,eps,max_def])

lemma major_blank4 (x : ℝ) (ha : 0.244 ≤ x) (hb : x ≤ 0.265) :
    area x (blankD x) (blankL x) ≤ x*(1-x)*quad 0.244 0.4718299554 (-1.22037698) 50.4555819 x := by
  unfold blankD blankL
  rw [max_eq_left (by linarith : 0.45-x ≤ x)]
  have h : area x (0.411-x) x ≤ major x (0.411-x) x 0.48 0.48850710081 0.48 0.48850710081 0.26 (-0.124597372076) := by
    apply apply_logs (by unfold c; linarith) (by linarith) (by unfold c; linarith)
    · exact (band_z _ (by linarith) (by linarith)).2
    · exact (band_z _ (by unfold c; linarith) (by unfold c; linarith)).1
    exact (band_l _ (by linarith) (by linarith)).2
  refine h.trans (sub_nonneg.mp ?_)
  have eq : x*(1-x)*quad 0.244 0.4718299554 (-1.22037698) 50.4555819 x -
      major x (0.411-x) x 0.48 0.48850710081 0.48 0.48850710081 0.26 (-0.124597372076) =
      (52339849038438968913107586602655078125/152392836145711963511803871232)*(x-0.244)^0*(0.265-x)^8 +
      (4781043763918186312141490556382109375/19049104518213995438975483904)*(x-0.244)^1*(0.265-x)^7 +
      (4669008507549153464257514965625/418661637762944954702757888)*(x-0.244)^2*(0.265-x)^6 +
      (21766904091224702507906225872393934375/2721300645459142205567926272)*(x-0.244)^3*(0.265-x)^5 +
      (275989998587522031891847092866246340625/10885202581836568822271705088)*(x-0.244)^4*(0.265-x)^4 +
      (86756412774932766369779893510309559375/2721300645459142205567926272)*(x-0.244)^5*(0.265-x)^3 +
      (104260248939490036107837281509341303125/5442601290918284411135852544)*(x-0.244)^6*(0.265-x)^2 +
      (96899968200550326358664003419640984375/19049104518213995438975483904)*(x-0.244)^7*(0.265-x)^1 +
      (55265615892613632331153786324972578125/152392836145711963511803871232)*(x-0.244)^8*(0.265-x)^0 := by
    unfold major poly eps c quad
    ring
  rw [eq]
  have h1 := sub_nonneg.mpr ha
  have h2 := sub_nonneg.mpr hb
  positivity

lemma piece_blank4 (hn : threshold ≤ N) : slice N blankD blankL 0.244 0.265 ≤ 0.009483579558 := by
  exact (panel hn (by norm_num) (by norm_num) (by norm_num [quad])
    (fun _ ha hb => valid_blank (by linarith) (by linarith)) major_blank4).trans
    (by norm_num [cost,integral,eps,max_def])

lemma major_blank5 (x : ℝ) (ha : 0.265 ≤ x) (hb : x ≤ 0.2945) :
    area x (blankD x) (blankL x) ≤ x*(1-x)*quad 0.265 0.4239337141 (-3.33363422) 45.9410152 x := by
  unfold blankD blankL
  rw [max_eq_left (by linarith : 0.45-x ≤ x)]
  have h : area x (0.411-x) x ≤ major x (0.411-x) x 0.48 0.48850710081 0.48 0.48850710081 0.26 (-0.124597372076) := by
    apply apply_logs (by unfold c; linarith) (by linarith) (by unfold c; linarith)
    · exact (band_z _ (by linarith) (by linarith)).2
    · exact (band_z _ (by unfold c; linarith) (by unfold c; linarith)).1
    exact (band_l _ (by linarith) (by linarith)).2
  refine h.trans (sub_nonneg.mp ?_)
  have eq : x*(1-x)*quad 0.265 0.4239337141 (-3.33363422) 45.9410152 x -
      major x (0.411-x) x 0.48 0.48850710081 0.48 0.48850710081 0.26 (-0.124597372076) =
      (41600303843870224314932428326892578125/2310927504915062380491894177792)*(x-0.265)^0*(0.2945-x)^8 +
      (11427484289122995505932669921875/48144323019063799593581128704)*(x-0.265)^1*(0.2945-x)^7 +
      (306931468416314443377830286092890625/20633281293884485540106198016)*(x-0.265)^2*(0.2945-x)^6 +
      (320921820968452857055226195674328125/573146702607902376114061056)*(x-0.265)^3*(0.2945-x)^5 +
      (563801810113729212201921056774096875/382097801738601584076040704)*(x-0.265)^4*(0.2945-x)^4 +
      (2851716966097691319142138000028125/1768971304345377704055744)*(x-0.265)^5*(0.2945-x)^3 +
      (504756979103180617242278791928125/589657101448459234685248)*(x-0.265)^6*(0.2945-x)^2 +
      (374371984290529171715276636590625/1768971304345377704055744)*(x-0.265)^7*(0.2945-x)^1 +
      (118890912867328882509982454065625/6191399565208821964195104)*(x-0.265)^8*(0.2945-x)^0 := by
    unfold major poly eps c quad
    ring
  rw [eq]
  have h1 := sub_nonneg.mpr ha
  have h2 := sub_nonneg.mpr hb
  positivity

lemma piece_blank5 (hn : threshold ≤ N) : slice N blankD blankL 0.265 0.2945 ≤ 0.0106623586527 := by
  exact (panel hn (by norm_num) (by norm_num) (by norm_num [quad])
    (fun _ ha hb => valid_blank (by linarith) (by linarith)) major_blank5).trans
    (by norm_num [cost,integral,eps,max_def])

theorem blank_cap (hn : threshold ≤ N) :
    slice N blankD blankL 0.16935 0.2945 ≤ 0.0494575025052 := by
  have h0 := cut_slice (D:=blankD) (L:=blankL) N (a:=0.16935) (k:=0.186) (b:=0.2945)
    (by norm_num) (by norm_num) (fun _ ha hb => valid_blank (by linarith) (by linarith))
  have h1 := cut_slice (D:=blankD) (L:=blankL) N (a:=0.186) (k:=0.205) (b:=0.2945)
    (by norm_num) (by norm_num) (fun _ ha hb => valid_blank (by linarith) (by linarith))
  have h2 := cut_slice (D:=blankD) (L:=blankL) N (a:=0.205) (k:=0.225) (b:=0.2945)
    (by norm_num) (by norm_num) (fun _ ha hb => valid_blank (by linarith) (by linarith))
  have h3 := cut_slice (D:=blankD) (L:=blankL) N (a:=0.225) (k:=0.244) (b:=0.2945)
    (by norm_num) (by norm_num) (fun _ ha hb => valid_blank (by linarith) (by linarith))
  have h4 := cut_slice (D:=blankD) (L:=blankL) N (a:=0.244) (k:=0.265) (b:=0.2945)
    (by norm_num) (by norm_num) (fun _ ha hb => valid_blank (by linarith) (by linarith))
  linarith only [h0,h1,h2,h3,h4,
    piece_blank0 hn,piece_blank1 hn,piece_blank2 hn,piece_blank3 hn,piece_blank4 hn,piece_blank5 hn]

lemma major_gross0 (x : ℝ) (ha : 0.105 ≤ x) (hb : x ≤ 0.114) :
    area x ((fun _ => 0.1165) x) (sideL x) ≤ x*(1-x)*quad 0.105 1.777627444 (-10.17416891) (-74.9451568) x := by
  unfold sideL
  have h : area x 0.1165 (0.35-x) ≤ major x 0.1165 (0.35-x) 0.6 0.711650652125 0.6 0.711650652125 0.23 (-0.247199694168) := by
    apply apply_logs (by unfold c; linarith) (by linarith) (by unfold c; linarith)
    · exact (band_s _ (by linarith) (by linarith)).2
    · exact (band_s _ (by unfold c; linarith) (by unfold c; linarith)).1
    exact (band_t _ (by linarith) (by linarith)).2
  refine h.trans (sub_nonneg.mp ?_)
  have eq : x*(1-x)*quad 0.105 1.777627444 (-10.17416891) (-74.9451568) x -
      major x 0.1165 (0.35-x) 0.6 0.711650652125 0.6 0.711650652125 0.23 (-0.247199694168) =
      (46800106829688264868649174128671875/574409634949501049518848)*(x-0.105)^0*(0.114-x)^8 +
      (90768091989490959450213533566484375/71801204368687631189856)*(x-0.105)^1*(0.114-x)^7 +
      (97323820133821503587728786683359375/20514629819625037482816)*(x-0.105)^2*(0.114-x)^6 +
      (79058333516352599346753886505796875/10257314909812518741408)*(x-0.105)^3*(0.114-x)^5 +
      (242397621666138822474457897368634375/41029259639250074965632)*(x-0.105)^4*(0.114-x)^4 +
      (18012515893044251521874817495509375/10257314909812518741408)*(x-0.105)^5*(0.114-x)^3 +
      (64115210640329507903887934375/20514629819625037482816)*(x-0.105)^6*(0.114-x)^2 +
      (6702983260207220565081287521221875/71801204368687631189856)*(x-0.105)^7*(0.114-x)^1 +
      (50300599798208610993293105229021875/574409634949501049518848)*(x-0.105)^8*(0.114-x)^0 := by
    unfold major poly eps c quad
    ring
  rw [eq]
  have h1 := sub_nonneg.mpr ha
  have h2 := sub_nonneg.mpr hb
  positivity

lemma piece_gross0 (hn : threshold ≤ N) : slice N (fun _ => 0.1165) sideL 0.105 0.114 ≤ 0.0156048048283 := by
  exact (panel hn (by norm_num) (by norm_num) (by norm_num [quad])
    (fun _ ha hb => valid_side (by linarith) (by linarith) (by norm_num) (by norm_num)) major_gross0).trans
    (by norm_num [cost,integral,eps,max_def])

lemma major_gross1 (x : ℝ) (ha : 0.114 ≤ x) (hb : x ≤ 0.124) :
    area x ((fun _ => 0.1165) x) (sideL x) ≤ x*(1-x)*quad 0.114 1.6921302028 (-8.82604881) (-57.193017) x := by
  unfold sideL
  have h : area x 0.1165 (0.35-x) ≤ major x 0.1165 (0.35-x) 0.6 0.711650652125 0.6 0.711650652125 0.23 (-0.247199694168) := by
    apply apply_logs (by unfold c; linarith) (by linarith) (by unfold c; linarith)
    · exact (band_s _ (by linarith) (by linarith)).2
    · exact (band_s _ (by unfold c; linarith) (by unfold c; linarith)).1
    exact (band_t _ (by linarith) (by linarith)).2
  refine h.trans (sub_nonneg.mp ?_)
  have eq : x*(1-x)*quad 0.114 1.6921302028 (-8.82604881) (-57.193017) x -
      major x 0.1165 (0.35-x) 0.6 0.711650652125 0.6 0.711650652125 0.23 (-0.247199694168) =
      (639039461284758841611974995807/17080147236658544640)*(x-0.114)^0*(0.124-x)^8 +
      (1239797366171217027848924291807/2135018404582318080)*(x-0.114)^1*(0.124-x)^7 +
      (1329400276544873575976683339247/610005258452090880)*(x-0.114)^2*(0.124-x)^6 +
      (1079899622799602805165072979727/305002629226045440)*(x-0.114)^3*(0.124-x)^5 +
      (220730075983939701095952192149/81334034460278784)*(x-0.114)^4*(0.124-x)^4 +
      (246020146110848191399015214207/305002629226045440)*(x-0.114)^5*(0.124-x)^3 +
      (1178674646327289534899407/610005258452090880)*(x-0.114)^6*(0.124-x)^2 +
      (91620172794051664155425760047/2135018404582318080)*(x-0.114)^7*(0.124-x)^1 +
      (687251206735915511850893245727/17080147236658544640)*(x-0.114)^8*(0.124-x)^0 := by
    unfold major poly eps c quad
    ring
  rw [eq]
  have h1 := sub_nonneg.mpr ha
  have h2 := sub_nonneg.mpr hb
  positivity

lemma piece_gross1 (hn : threshold ≤ N) : slice N (fun _ => 0.1165) sideL 0.114 0.124 ≤ 0.0164990639266 := by
  exact (panel hn (by norm_num) (by norm_num) (by norm_num [quad])
    (fun _ ha hb => valid_side (by linarith) (by linarith) (by norm_num) (by norm_num)) major_gross1).trans
    (by norm_num [cost,integral,eps,max_def])

lemma major_gross2 (x : ℝ) (ha : 0.124 ≤ x) (hb : x ≤ 0.1345) :
    area x ((fun _ => 0.1165) x) (sideL x) ≤ x*(1-x)*quad 0.124 1.6095832838 (-7.6854927) (-43.2726316) x := by
  unfold sideL
  have h : area x 0.1165 (0.35-x) ≤ major x 0.1165 (0.35-x) 0.6 0.711650652125 0.6 0.711650652125 0.23 (-0.247199694168) := by
    apply apply_logs (by unfold c; linarith) (by linarith) (by unfold c; linarith)
    · exact (band_s _ (by linarith) (by linarith)).2
    · exact (band_s _ (by unfold c; linarith) (by unfold c; linarith)).1
    exact (band_t _ (by linarith) (by linarith)).2
  refine h.trans (sub_nonneg.mp ?_)
  have eq : x*(1-x)*quad 0.124 1.6095832838 (-7.6854927) (-43.2726316) x -
      major x 0.1165 (0.35-x) 0.6 0.711650652125 0.6 0.711650652125 0.23 (-0.247199694168) =
      (45382303229246273114361543622421875/1971496602774990592949403)*(x-0.124)^0*(0.1345-x)^8 +
      (703048981651631759563145701176875000/1971496602774990592949403)*(x-0.124)^1*(0.1345-x)^7 +
      (376857370909535923271442418257400000/281642371824998656135629)*(x-0.124)^2*(0.1345-x)^6 +
      (612336784761481861528576621956500000/281642371824998656135629)*(x-0.124)^3*(0.1345-x)^5 +
      (469511081226022969025574764466100000/281642371824998656135629)*(x-0.124)^4*(0.1345-x)^4 +
      (139647133027238610847540701052400000/281642371824998656135629)*(x-0.124)^5*(0.1345-x)^3 +
      (299150681293538352785809600000/281642371824998656135629)*(x-0.124)^6*(0.1345-x)^2 +
      (51662426703240992666054907905600000/1971496602774990592949403)*(x-0.124)^7*(0.1345-x)^1 +
      (48635270653049440683713902991200000/1971496602774990592949403)*(x-0.124)^8*(0.1345-x)^0 := by
    unfold major poly eps c quad
    ring
  rw [eq]
  have h1 := sub_nonneg.mpr ha
  have h2 := sub_nonneg.mpr hb
  positivity

lemma piece_gross2 (hn : threshold ≤ N) : slice N (fun _ => 0.1165) sideL 0.124 0.1345 ≤ 0.0164936595216 := by
  exact (panel hn (by norm_num) (by norm_num) (by norm_num [quad])
    (fun _ ha hb => valid_side (by linarith) (by linarith) (by norm_num) (by norm_num)) major_gross2).trans
    (by norm_num [cost,integral,eps,max_def])

theorem gross_cap (hn : threshold ≤ N) :
    slice N (fun _ => 0.1165) sideL 0.105 0.1345 ≤ 0.0485975282765 := by
  have h0 := cut_slice (D:=(fun _ => 0.1165)) (L:=sideL) N (a:=0.105) (k:=0.114) (b:=0.1345)
    (by norm_num) (by norm_num) (fun _ ha hb => valid_side (by linarith) (by linarith) (by norm_num) (by norm_num))
  have h1 := cut_slice (D:=(fun _ => 0.1165)) (L:=sideL) N (a:=0.114) (k:=0.124) (b:=0.1345)
    (by norm_num) (by norm_num) (fun _ ha hb => valid_side (by linarith) (by linarith) (by norm_num) (by norm_num))
  linarith only [h0,h1,
    piece_gross0 hn,piece_gross1 hn,piece_gross2 hn]

lemma major_shift0 (x : ℝ) (ha : 0.105 ≤ x) (hb : x ≤ 0.114) :
    area x ((fun _ => 0.2055) x) (sideL x) ≤ x*(1-x)*quad 0.105 0.8535481016 (-6.28747425) (-29.8575721) x := by
  unfold sideL
  have h : area x 0.2055 (0.35-x) ≤ major x 0.2055 (0.35-x) 0.6 0.711650652125 0.6 0.711650652125 0.23 (-0.247199694168) := by
    apply apply_logs (by unfold c; linarith) (by linarith) (by unfold c; linarith)
    · exact (band_s _ (by linarith) (by linarith)).2
    · exact (band_s _ (by unfold c; linarith) (by unfold c; linarith)).1
    exact (band_t _ (by linarith) (by linarith)).2
  refine h.trans (sub_nonneg.mp ?_)
  have eq : x*(1-x)*quad 0.105 0.8535481016 (-6.28747425) (-29.8575721) x -
      major x 0.2055 (0.35-x) 0.6 0.711650652125 0.6 0.711650652125 0.23 (-0.247199694168) =
      (22826216202912153368894230128671875/574409634949501049518848)*(x-0.105)^0*(0.114-x)^8 +
      (44197738863353282693706349566484375/71801204368687631189856)*(x-0.105)^1*(0.114-x)^7 +
      (47412390228883030965012038363359375/20514629819625037482816)*(x-0.105)^2*(0.114-x)^6 +
      (38549134997994192464809119529796875/10257314909812518741408)*(x-0.105)^3*(0.114-x)^5 +
      (118339484054607548804808116095034375/41029259639250074965632)*(x-0.105)^4*(0.114-x)^4 +
      (8810226480643879559286198781909375/10257314909812518741408)*(x-0.105)^5*(0.114-x)^3 +
      (5999490969633493260707134375/20514629819625037482816)*(x-0.105)^6*(0.114-x)^2 +
      (3244195203990955021001782766021875/71801204368687631189856)*(x-0.105)^7*(0.114-x)^1 +
      (3504803997646773299151548631803125/82058519278500149931264)*(x-0.105)^8*(0.114-x)^0 := by
    unfold major poly eps c quad
    ring
  rw [eq]
  have h1 := sub_nonneg.mpr ha
  have h2 := sub_nonneg.mpr hb
  positivity

lemma piece_shift0 (hn : threshold ≤ N) : slice N (fun _ => 0.2055) sideL 0.105 0.114 ≤ 0.0074345455974 := by
  exact (panel hn (by norm_num) (by norm_num) (by norm_num [quad])
    (fun _ ha hb => valid_side (by linarith) (by linarith) (by norm_num) (by norm_num)) major_shift0).trans
    (by norm_num [cost,integral,eps,max_def])

lemma major_shift1 (x : ℝ) (ha : 0.114 ≤ x) (hb : x ≤ 0.124) :
    area x ((fun _ => 0.2055) x) (sideL x) ≤ x*(1-x)*quad 0.114 0.7993796079 (-5.75023303) (-21.1170585) x := by
  unfold sideL
  have h : area x 0.2055 (0.35-x) ≤ major x 0.2055 (0.35-x) 0.6 0.711650652125 0.6 0.711650652125 0.23 (-0.247199694168) := by
    apply apply_logs (by unfold c; linarith) (by linarith) (by unfold c; linarith)
    · exact (band_s _ (by linarith) (by linarith)).2
    · exact (band_s _ (by unfold c; linarith) (by unfold c; linarith)).1
    exact (band_t _ (by linarith) (by linarith)).2
  refine h.trans (sub_nonneg.mp ?_)
  have eq : x*(1-x)*quad 0.114 0.7993796079 (-5.75023303) (-21.1170585) x -
      major x 0.2055 (0.35-x) 0.6 0.711650652125 0.6 0.711650652125 0.23 (-0.247199694168) =
      (45628473833175466809562107881/2440021033808363520)*(x-0.114)^0*(0.124-x)^8 +
      (206008964162569688689141489909/711672801527439360)*(x-0.114)^1*(0.124-x)^7 +
      (73688089340529223176361581623/67778362050232320)*(x-0.114)^2*(0.124-x)^6 +
      (179835302916343141552611908869/101667543075348480)*(x-0.114)^3*(0.124-x)^5 +
      (331473729427267701407527483327/244002103380836352)*(x-0.114)^4*(0.124-x)^4 +
      (41173238010886924045970034389/101667543075348480)*(x-0.114)^5*(0.124-x)^3 +
      (1688175463983880573445327/610005258452090880)*(x-0.114)^6*(0.124-x)^2 +
      (15077228442652120021711943269/711672801527439360)*(x-0.114)^7*(0.124-x)^1 +
      (16357016139038800274876916067/813340344602787840)*(x-0.114)^8*(0.124-x)^0 := by
    unfold major poly eps c quad
    ring
  rw [eq]
  have h1 := sub_nonneg.mpr ha
  have h2 := sub_nonneg.mpr hb
  positivity

lemma piece_shift1 (hn : threshold ≤ N) : slice N (fun _ => 0.2055) sideL 0.114 0.124 ≤ 0.0077133234471 := by
  exact (panel hn (by norm_num) (by norm_num) (by norm_num [quad])
    (fun _ ha hb => valid_side (by linarith) (by linarith) (by norm_num) (by norm_num)) major_shift1).trans
    (by norm_num [cost,integral,eps,max_def])

lemma major_shift2 (x : ℝ) (ha : 0.124 ≤ x) (hb : x ≤ 0.1345) :
    area x ((fun _ => 0.2055) x) (sideL x) ≤ x*(1-x)*quad 0.124 0.7439867186 (-5.3292381) (-14.0577902) x := by
  unfold sideL
  have h : area x 0.2055 (0.35-x) ≤ major x 0.2055 (0.35-x) 0.6 0.711650652125 0.6 0.711650652125 0.23 (-0.247199694168) := by
    apply apply_logs (by unfold c; linarith) (by linarith) (by unfold c; linarith)
    · exact (band_s _ (by linarith) (by linarith)).2
    · exact (band_s _ (by unfold c; linarith) (by unfold c; linarith)).1
    exact (band_t _ (by linarith) (by linarith)).2
  refine h.trans (sub_nonneg.mp ?_)
  have eq : x*(1-x)*quad 0.124 0.7439867186 (-5.3292381) (-14.0577902) x -
      major x 0.2055 (0.35-x) 0.6 0.711650652125 0.6 0.711650652125 0.23 (-0.247199694168) =
      (1121567194015575851429139867734375/93880790608332885378543)*(x-0.124)^0*(0.1345-x)^8 +
      (2472330372289093721878069455625000/13411541515476126482649)*(x-0.124)^1*(0.1345-x)^7 +
      (9287184590272543569598087371800000/13411541515476126482649)*(x-0.124)^2*(0.1345-x)^6 +
      (15122981010696959396608316690500000/13411541515476126482649)*(x-0.124)^3*(0.1345-x)^5 +
      (11629712916895403476250368057700000/13411541515476126482649)*(x-0.124)^4*(0.1345-x)^4 +
      (3474520457620091082018629066800000/13411541515476126482649)*(x-0.124)^5*(0.1345-x)^3 +
      (25313838505661238834027200000/13411541515476126482649)*(x-0.124)^6*(0.1345-x)^2 +
      (1253160904264275232661214779200000/93880790608332885378543)*(x-0.124)^7*(0.1345-x)^1 +
      (171708121132233281101514391200000/13411541515476126482649)*(x-0.124)^8*(0.1345-x)^0 := by
    unfold major poly eps c quad
    ring
  rw [eq]
  have h1 := sub_nonneg.mpr ha
  have h2 := sub_nonneg.mpr hb
  positivity

lemma piece_shift2 (hn : threshold ≤ N) : slice N (fun _ => 0.2055) sideL 0.124 0.1345 ≤ 0.0075235108449 := by
  exact (panel hn (by norm_num) (by norm_num) (by norm_num [quad])
    (fun _ ha hb => valid_side (by linarith) (by linarith) (by norm_num) (by norm_num)) major_shift2).trans
    (by norm_num [cost,integral,eps,max_def])

theorem shift_cap (hn : threshold ≤ N) :
    slice N (fun _ => 0.2055) sideL 0.105 0.1345 ≤ 0.0226713798894 := by
  have h0 := cut_slice (D:=(fun _ => 0.2055)) (L:=sideL) N (a:=0.105) (k:=0.114) (b:=0.1345)
    (by norm_num) (by norm_num) (fun _ ha hb => valid_side (by linarith) (by linarith) (by norm_num) (by norm_num))
  have h1 := cut_slice (D:=(fun _ => 0.2055)) (L:=sideL) N (a:=0.114) (k:=0.124) (b:=0.1345)
    (by norm_num) (by norm_num) (fun _ ha hb => valid_side (by linarith) (by linarith) (by norm_num) (by norm_num))
  linarith only [h0,h1,
    piece_shift0 hn,piece_shift1 hn,piece_shift2 hn]

theorem blank_volume (hn : threshold ≤ N) : A88N10.volume N ≤ 0.0494575025052 := by
  refine le_trans (le_of_eq ?_) (blank_cap hn)
  have h : ∀ x y, A88N10.ker x y = kernel x (blankD x) y := by
    intro x y
    unfold A88N10.ker A88N10.fee kernel blankD c
    rw [show (0.2945:ℝ)-(0.411-x) = x-0.1165 by ring,
      show y-(0.411-x) = x+y-0.411 by ring]
  simp only [A88N10.volume,A88N10.inner,h,slice,rowSum,blankL,A88N10.foot]

theorem zero_bill (hn : threshold ≤ N) (he : Even N) :
    bill N (A88N10.target N) ≤ 0.395669575067 * H N := by
  have hp := P13.hpos (above hn)
  linarith only [B89N05.Triangle.reduction hn he,
    mul_le_mul_of_nonneg_left (blank_volume hn) hp.le,hp]

open B89N16 (fan edge slab)
open C86N05 (partners mulPair)
open A88N15 (products mem_products portion)
open B89N15 (shifted)

lemma side_support (N : ℕ) : fan N 0.35 ⊆ products N 0.105 0.1345 0.27 0.56725 := by
  intro m hm
  obtain ⟨⟨r,s⟩,hi,rfl⟩ := mem_image.mp hm
  obtain ⟨hr,hs⟩ := mem_sigma.mp hi
  obtain ⟨hr,hl,hu⟩ := mem_filter.mp hr
  obtain ⟨hs,hN⟩ := mem_filter.mp hs
  obtain ⟨hs,h1,h2⟩ := mem_filter.mp hs
  exact mem_products.mpr ⟨r,s,hr,hs,hl,hu,by linarith only [h1,hu],
    by linarith only [h1],by linarith only [hu,h2],hN,rfl⟩

def load (N j m : ℕ) := shifted N j m * ((partners N m).card:ℝ)
def scale (N : ℕ) := 1.00002 * ((N:ℝ)/log N)
lemma scale_nn (N : ℕ) : 0 ≤ scale N :=
  mul_nonneg (by norm_num) (div_nonneg (Nat.cast_nonneg _) (log_natCast_nonneg _))

variable {j : ℕ}

lemma side_point (hn : threshold ≤ N) (hd : d = 0.1165+(j:ℝ)/1000000) (hd' : d ≤ 0.2055)
    (hr : r ∈ strip N 0.105 0.1345) (hs : s ∈ edge N 0.35 r) :
    load N j (r*s) ≤ W N r * (W N s * kernel (size N r) d (size N s)) * scale N := by
  obtain ⟨hr,hl,hu⟩ := mem_filter.mp hr
  obtain ⟨hs,hN⟩ := mem_filter.mp hs
  obtain ⟨hs,h1,h2⟩ := mem_filter.mp hs
  have pr := (mem_filter.mp hr).2
  have ps := (mem_filter.mp hs).2
  have hrs : r < s := by
    by_contra! hh
    have hx := div_le_div_of_nonneg_right (log_le_log (Nat.cast_pos.mpr ps.pos)
      (Nat.cast_le.mpr hh)) (log_natCast_nonneg N)
    change size N s ≤ size N r at hx
    linarith
  have hM : r*s ∈ products N 0.105 0.1345 0.27 (size N r + size N s) :=
    mem_products.mpr ⟨r,s,hr,hs,hl,hu,by linarith only [h1,hu],
      by linarith only [h1],le_rfl,hN,rfl⟩
  have hc := A88N15.partner_count hn (by linarith only [h2,hu]) hM
  have hp : shifted N j (r*s) ≤ min (c-d) (size N s-d) := by
    rw [shifted,A88N15.unit_eq pr ps hrs,
      max_eq_right (show 0 ≤ size N s - 0.1165 by linarith)]
    unfold c
    refine max_le (le_min (by linarith) (by linarith)) (le_min ?_ ?_)
    · linarith only [hd,min_le_left (0.178:ℝ) (size N s - 0.1165)]
    linarith only [hd,min_le_right (0.178:ℝ) (size N s - 0.1165)]
  have h0 : 0 ≤ shifted N j (r*s) := le_max_left _ _
  refine (mul_le_mul hp hc (Nat.cast_nonneg _) (h0.trans hp)).trans_eq ?_
  have hr0 := Nat.cast_pos (α:=ℝ) |>.mpr pr.pos
  have hs0 := Nat.cast_pos (α:=ℝ) |>.mpr ps.pos
  have hx : 0 < size N r := by linarith
  have hy : 0 < size N s := by linarith
  rw [Nat.cast_mul, show 1-(size N r+size N s) = 1-size N r-size N s by ring]
  change _ = (size N r / (r:ℝ)) * (size N s / (s:ℝ) * _) * _
  unfold kernel scale
  field_simp

lemma side_mass (hn : threshold ≤ N) (hd : d = 0.1165+(j:ℝ)/1000000) (hd' : d ≤ 0.2055) :
    (∑ m ∈ fan N 0.35, load N j m) ≤
      slice N (fun _ => d) sideL 0.105 0.1345 * scale N := by
  rw [fan]
  refine (sum_image_le_of_nonneg (g:=mulPair) (f:=load N j)
    (fun m _ => mul_nonneg (le_max_left _ _) (Nat.cast_nonneg _))).trans ?_
  rw [sum_sigma,slice,sum_mul]
  refine sum_le_sum fun r hr => ?_
  refine (sum_le_sum fun s hs => side_point hn hd hd' hr hs).trans ?_
  rw [← sum_mul,← mul_sum]
  apply mul_le_mul_of_nonneg_right _ (scale_nn N)
  apply mul_le_mul_of_nonneg_left _ (W_nn N r)
  refine sum_le_sum_of_subset_of_nonneg (filter_subset _ _) ?_
  intro s hs _
  obtain ⟨_,h1,h2⟩ := mem_filter.mp hs
  obtain ⟨_,hl,hu⟩ := mem_filter.mp hr
  change 0.35-size N r ≤ size N s at h1
  change size N s ≤ (1-size N r)/2 at h2
  apply mul_nonneg (W_nn _ _)
  unfold kernel c
  exact div_nonneg (le_min (by linarith) (by linarith))
    (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith))

theorem side_switch (hn : threshold ≤ N) (he : Even N)
    (hd : d = 0.1165+(j:ℝ)/1000000) (hd' : d ≤ 0.2055) {S : Finset ℕ}
    (hs : S ⊆ sideRows N) (hv : slice N (fun _ => d) sideL 0.105 0.1345 ≤ a) :
    bill N S ≤ (j:ℝ)/1000000 * S.card + (8.001617522*(a*1.00002)+1/10^99) * H N := by
  have hsub : S ⊆ portion N (fan N 0.35) := by
    have h := B89N16.sub_fan hn 0.35
    rw [B89N16.start hn] at h
    exact hs.trans h
  have hs' := B89N15.shifted_switch hn he j (Band88.admissible hn (side_support N)) hsub
  have hv' := (side_mass hn hd hd').trans (mul_le_mul_of_nonneg_right hv (scale_nn N))
  rw [scale,← mul_assoc] at hv'
  have ht := mul_le_mul_of_nonneg_left hv' (Band88.rate_nn N)
  rw [Band88.to_H] at ht
  unfold load at ht
  linarith only [hs',ht]

theorem side_gross (hn : threshold ≤ N) (he : Even N) :
    bill N (sideRows N) ≤ 0.388866610960 * H N := by
  have h := side_switch hn he (j:=0) (d:=0.1165) (by norm_num) (by norm_num)
    (Subset.refl (sideRows N)) (gross_cap hn)
  rw [Nat.cast_zero,zero_div,zero_mul,zero_add] at h
  linarith only [h,P13.hpos (above hn)]

theorem shifted_price (hn : threshold ≤ N) (he : Even N) {S : Finset ℕ}
    (hs : S ⊆ sideRows N) :
    bill N S ≤ 0.089 * S.card + 0.181411338726 * H N := by
  have h := side_switch hn he (j:=89000) (d:=0.2055) (by norm_num) (by norm_num) hs (shift_cap hn)
  push_cast at h
  linarith only [h,P13.hpos (above hn)]

/-- The part of Tight89's alternative credit still available after
taking the new absolute bound. -/
def margin (N : ℕ) := max 0 (Tight89.margin N - 0.001752886933 * H N)
def credit (N : ℕ) := margin N + B89N15.retained N
def receipts (N : ℕ) := credit N + A88N14.unusedError N + Tight89.extra N

theorem credit_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ credit N :=
  add_nonneg (le_max_left _ _) (B89N15.retained_nn hn he)

theorem zero (hn : threshold ≤ N) (he : Even N) :
    bill N (A88N10.target N) + margin N ≤ 0.395669575067 * H N := by
  rw [margin,add_max,max_le_iff]
  constructor
  · rw [add_zero]; exact zero_bill hn he
  linarith only [Tight89.zero hn he]

theorem survivor (hn : threshold ≤ N) (he : Even N) :
    bill N (Reduce88.survivor N) ≤ 0.784536186027 * H N := by
  rw [Volume88.split hn]
  linarith only [zero_bill hn he,side_gross hn he]

theorem signed_side (hn : threshold ≤ N) (he : Even N) :
    bill N (sideRows N) - C86N02.credit N + B89N15.idle N + B89N15.unmarked N +
      A88N19.exterior N ≤ 0.36338412514211105 * H N := by
  linarith only [B89N15.half_price hn he,shifted_price hn he (Subset.refl (sideRows N))]

theorem survivor_paid (hn : threshold ≤ N) (he : Even N) :
    Bill88.net N (Reduce88.survivor N) + B89N15.idle N + B89N15.unmarked N +
      A88N19.exterior N + Balance87.credit N + A88N14.unusedError N + margin N ≤
      0.75905370020911105 * H N := by
  rw [Bill88.net,Volume88.split hn,Bill88.reserve,Panel87.credit]
  linarith only [signed_side hn he,zero hn he]

theorem survivor_net (hn : threshold ≤ N) (he : Even N) :
    Bill88.net N (Reduce88.survivor N) ≤ 0.75905370020911105 * H N := by
  have hi : 0 ≤ B89N15.idle N := by
    unfold B89N15.idle
    exact add_nonneg (by positivity) (mul_nonneg (by norm_num)
      (sum_nonneg fun _ _ => Nat.cast_nonneg _))
  have hu : 0 ≤ B89N15.unmarked N := sum_nonneg fun _ _ => le_max_right _ _
  have hx : 0 ≤ A88N19.exterior N := add_nonneg (A88N08.outside_nn hn)
    (mul_nonneg (by norm_num) (A78N17.plus_nonneg N))
  have hm : 0 ≤ margin N := le_max_left _ _
  linarith only [survivor_paid hn he,hi,hu,hx,hm,A88N14.unused_nn N,Balance87.credit_nn hn he]

theorem all_three (hn : threshold ≤ N) (he : Even N) :
    bill N (A88N04.three N) - Panel87.credit N + credit N + 0.089 * (B89N15.other N).card ≤
    0.763909519754008657 * H N := by
  have h := survivor_paid hn he
  rw [Bill88.net,Bill88.reserve] at h
  unfold credit B89N15.retained
  linarith only [h,B89N15.idle_split hn,B89N15.complementary N,B89N15.low_bill hn he]

theorem joint (hn : threshold ≤ N) (he : Even N) :
    bill N (A88N04.three N) - Panel87.credit N + bill N (C86N04.four N) + credit N ≤
    0.801005267254008657 * H N := by
  linarith only [all_three hn he,B89N15.four_rebate hn he]

theorem left (hn : threshold ≤ N) (he : Even N) :
    Close87.left N + credit N ≤ 0.867749250140408657 * H N := by
  linarith only [joint hn he,Reduce88.separate hn he,B89N05.Triangle.central hn he]

theorem net (hn : threshold ≤ N) (he : Even N) :
    Close87.net N + credit N ≤ 0.801005267254008657 * H N := by
  have hx : Panel87.remaining N \ C86N04.four N ⊆ A88N04.three N := by
    intro p hp
    obtain ⟨hr,hf⟩ := mem_sdiff.mp hp
    obtain ⟨hl,hu,h⟩ := Panel87.shape hn hr
    refine mem_filter.mpr ⟨hr,?_⟩
    rcases h with h|⟨hb,h|h⟩
    · exact h.2.1
    · exact h
    exact (hf (mem_filter.mpr ⟨mem_filter.mpr ⟨hl,by omega⟩,hb,h.1⟩)).elim
  have hv : bill N (Panel87.remaining N \ C86N04.four N) ≤ bill N (A88N04.three N) :=
    sum_le_sum_of_subset_of_nonneg hx fun p hp _ =>
      (mem_filter.mp (Panel87.shape hn (mem_filter.mp hp).1).1).2.le
  unfold Close87.net
  linarith only [joint hn he,hv,Cut87.cut N (Panel87.remaining N) (C86N04.four N)
    (filter_subset _ _)]

theorem absolute (hn : threshold ≤ N) (he : Even N) :
    Close87.net N ≤ 0.801005267254008657 * H N ∧
    Close87.left N ≤ 0.867749250140408657 * H N :=
  ⟨by linarith only [net hn he,credit_nn hn he],by linarith only [left hn he,credit_nn hn he]⟩

theorem refund (hn : threshold ≤ N) (he : Even N) :
    receipts N < 0.558158716880408657 * H N + 0.178 * Close86.gap N := by
  unfold receipts
  linarith only [left hn he,Tight89.lower hn he]
lemma high_window (hn : threshold ≤ N) (hx : x ≤ c) (hct : c ≤ v) (hv : v ≤ top x)
    (hd : 0 ≤ d) (hdc : d ≤ c) :
    (∑ s ∈ strip N c v, W N s * hi x d (size N s)) ≤
      (c-d)*(log (1-x-c)-log c + (log v-log (1-x-v))) + eps*100 := by
  have hc : 0 < c := by norm_num [c]
  have ht := hc.trans_le hct
  have he : 0 < 1-x-v := by unfold top at hv; linarith
  have hcd := sub_nonneg.mpr hdc
  have hxp : 0 < 1-x := by linarith
  have hm : hi x d c ≤ 100 := by
    have hp : 0 < 1-x-c := by linarith
    rw [hi,← mul_div_assoc,div_le_iff₀ (mul_pos hc hp)]
    unfold c at *
    linarith only [hx,mul_nonneg hd hxp.le]
  have hh := fall hn (by norm_num [c] : 0.10 ≤ c) hct (hi x d)
    (fun y => (c-d)*(log y-log (1-x-y))) (by rw [hi]; positivity) (by
      intro i j h1 h2 h3
      have hi0 := hc.trans_le h1
      have hj0 := hi0.trans_le h2
      have hj : 0 < 1-x-j := by linarith
      unfold hi
      constructor
      · refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hxp.le
          (mul_pos hi0 (show 0 < 1-x-i by linarith)) ?_) hcd
        linarith only [mul_nonneg (sub_nonneg.mpr h2) (show 0 ≤ 1-x-i-j by unfold top at hv; linarith)]
      linarith only [mul_le_mul_of_nonneg_left (high_step hx h1 h2 (h3.trans hv)) hcd])
  linarith only [hh,mul_le_mul_of_nonneg_left hm (show 0 ≤ eps by norm_num [eps])]

theorem row_window (hct : c ≤ v) (hv : v ≤ top x) (hn : threshold ≤ N) (hx0 : 0.10 ≤ x) (hx : x ≤ c)
    (hd : 0 ≤ d) (hdl : d ≤ l) (hl : 0.2 ≤ l) (hlc : l ≤ c) :
    x*(1-x)*(∑ s ∈ strip N l v, W N s * kernel x d (size N s)) ≤
      area x d l + (c-d)*(rel v-rel (1-x-v)) := by
  have h0 : 0 < x := by linarith
  have h1 : 0 < 1-x := by unfold c at hx; linarith
  have ht : ∀ y, l ≤ y → y ≤ top x → 0 < y ∧ 0 < 1-x-y := by
    unfold top; intros; constructor <;> linarith
  rw [mul_sum]
  refine (cut_sum N _ hlc hct (fun s hs => ?_)).trans ?_
  · obtain ⟨_,h2,h3⟩ := mem_filter.mp hs
    obtain ⟨hy,hz⟩ := ht _ h2 (h3.trans hv)
    have hp := le_min (sub_nonneg.mpr (hdl.trans hlc)) (sub_nonneg.mpr (hdl.trans h2))
    exact mul_nonneg (mul_pos h0 h1).le (mul_nonneg (W_nn _ _)
      (div_nonneg hp (by positivity)))
  refine le_trans ?_ ((add_le_add (low_sum hn hx hd hdl hl hlc)
    (high_window hn hx hct hv hd (hdl.trans hlc))).trans_eq (by unfold area rel; ring))
  apply add_le_add
  · refine le_of_eq (sum_congr rfl fun s hs => ?_)
    obtain ⟨_,h2,h3⟩ := mem_filter.mp hs
    obtain ⟨hy,hz⟩ := ht _ h2 (h3.trans (hct.trans hv))
    rw [kernel,min_eq_right (by linarith only [h3]),lo]
    field_simp
    ring
  refine le_of_eq (sum_congr rfl fun s hs => ?_)
  obtain ⟨_,h2,h3⟩ := mem_filter.mp hs
  obtain ⟨hy,hz⟩ := ht _ (hlc.trans h2) (h3.trans hv)
  rw [kernel,min_eq_left (by linarith only [h2]),hi]
  field_simp


lemma band_w : LogBand 0.3655 0.4945 0.43 0.378506205596 := by
  apply log_band (by norm_num) (by norm_num) (by norm_num)
  apply center_bound (by norm_num) (by norm_num [c])
  norm_num [c,sum_range_succ]

def limited (x d : ℝ) :=
  area x d (0.37-x) + (c-d)*(rel (0.53-x)-rel (1-x-(0.53-x)))
def limitedPoly (x d : ℝ) :=
  major x d (0.37-x) 0.6 0.711650652125 0.6 0.711650652125 0.26 (-0.124597372076) +
  (c-d)*(poly (0.53-x) 0.43 - poly (1-x-(0.53-x)) 0.43 + 0.0000008)

lemma limited_le (ha : 0.105 ≤ x) (hb : x ≤ 0.1345) (hd : 0 ≤ d) (hd' : d ≤ 0.2055) :
    limited x d ≤ limitedPoly x d := by
  unfold limited limitedPoly
  apply add_le_add
  · apply apply_logs (by unfold c; linarith) hd (by unfold c; linarith)
    · exact (band_s _ (by linarith) (by linarith)).2
    · exact (band_s _ (by unfold c; linarith) (by unfold c; linarith)).1
    exact (band_l _ (by linarith) (by linarith)).2
  apply mul_le_mul_of_nonneg_left _ (by unfold c; linarith)
  have h1 := (band_w (0.53-x) (by linarith) (by linarith)).2
  have h2 := (band_w (1-x-(0.53-x)) (by linarith) (by linarith)).1
  linarith only [h1,h2]

def limitedSum (N j : ℕ) (a b : ℝ) :=
  ∑ r ∈ strip N a b, ∑ s ∈ A88N15.side N 0.37 0.53 r, load N j (r*s)

lemma limited_panel (hn : threshold ≤ N) {w : ℝ} (ha : 0.105 ≤ a) (hab : a ≤ b)
    (hb : b ≤ 0.1345) (hd : d = 0.1165+(j:ℝ)/1000000) (hd' : d ≤ 0.2055)
    (hu : 0 ≤ quad a u v w b) (hv : v ≤ 0) (hw : v ≤ 2*w*(b-a))
    (h : ∀ x, a ≤ x → x ≤ b → limitedPoly x d ≤ x*(1-x)*quad a u v w x) :
    limitedSum N j a b ≤ cost a b u v w * scale N := by
  have h0 : 0 ≤ d := by rw [hd]; positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (down_quad hn (by linarith) hab hu hv hw) (scale_nn N))
  rw [sum_mul]
  refine sum_le_sum fun r hr => ?_
  obtain ⟨hr,h1,h2⟩ := mem_filter.mp hr
  have h3 := ha.trans h1
  have h4 := h2.trans hb
  have hp : ∀ s ∈ A88N15.side N 0.37 0.53 r, s ∈ edge N 0.35 r := by
    intro s hs
    obtain ⟨hs,_,hN⟩ := mem_filter.mp hs
    obtain ⟨hs,h5,h6⟩ := mem_filter.mp hs
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hs,by linarith,by linarith⟩,hN⟩
  refine (sum_le_sum fun s hs => side_point hn hd hd'
    (mem_filter.mpr ⟨hr,h3,h4⟩) (hp s hs)).trans ?_
  rw [← sum_mul,← mul_sum]
  apply mul_le_mul_of_nonneg_right _ (scale_nn N)
  apply mul_le_mul_of_nonneg_left _ (W_nn N r)
  have ht := row_window (x:=size N r) (v:=0.53-size N r) (l:=0.37-size N r)
    (by unfold c; linarith) (by unfold top; linarith) hn (by linarith)
    (by unfold c; linarith) h0 (by linarith) (by linarith) (by unfold c; linarith)
  have hq := (limited_le h3 h4 h0 hd').trans (h _ h1 h2)
  refine le_trans ?_ (le_of_mul_le_mul_left (ht.trans hq)
    (mul_pos (by linarith) (by linarith)))
  refine sum_le_sum_of_subset_of_nonneg (filter_subset _ _) ?_
  intro s hs _
  obtain ⟨_,h5,h6⟩ := mem_filter.mp hs
  apply mul_nonneg (W_nn _ _)
  unfold kernel c
  exact div_nonneg (le_min (by linarith) (by linarith))
    (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith))

lemma limited_switch (hn : threshold ≤ N) (he : Even N)
    (hv : limitedSum N j 0.105 0.1345 ≤ a * scale N) :
    bill N (slab N 0.37 0.53) ≤ (j:ℝ)/1000000 * (slab N 0.37 0.53).card +
      (8.001617522*(a*1.00002)+1/10^99) * H N := by
  let S := products N 0.105 0.1345 0.37 0.53
  have hs : S ⊆ products N 0.105 0.1345 0.27 0.53 := by
    intro m hm
    obtain ⟨r,s,hr,hs,h1,h2,h3,hl,hu,hN,e⟩ := mem_products.mp hm
    exact mem_products.mpr ⟨r,s,hr,hs,h1,h2,h3,by linarith,hu,hN,e⟩
  have hc : slab N 0.37 0.53 ⊆ portion N S := by
    intro p hp
    obtain ⟨hp,hl,hu⟩ := mem_filter.mp hp
    obtain ⟨ht,_,r,s,hr,hs,h0,_,hN,h2,h3⟩ := B89N16.shape hn hp
    obtain ⟨hr,h1,h4⟩ := mem_filter.mp hr
    rw [h3] at hl hu
    exact mem_filter.mpr ⟨ht,mem_products.mpr ⟨r,s,hr,hs,h1,h4,h0,hl,hu.le,hN,h2⟩⟩
  have hh : (∑ m ∈ S, load N j m) ≤ a * scale N := by
    refine (sum_image_le_of_nonneg (g:=mulPair) (f:=load N j)
      (fun m _ => mul_nonneg (le_max_left _ _) (Nat.cast_nonneg _))).trans ?_
    rw [A88N15.box,sum_sigma]
    exact hv
  rw [scale,← mul_assoc] at hh
  have ht := mul_le_mul_of_nonneg_left hh (Band88.rate_nn N)
  rw [Band88.to_H] at ht
  unfold load at ht
  linarith only [ht,B89N15.shifted_switch hn he j (Band88.admissible hn hs) hc]

lemma limited_cut (N j : ℕ) : limitedSum N j 0.105 0.1345 ≤
    limitedSum N j 0.105 0.12 + limitedSum N j 0.12 0.1345 := by
  refine cut_sum N _ (by norm_num) (by norm_num) ?_
  exact fun _ _ => sum_nonneg fun _ _ => mul_nonneg (le_max_left _ _) (Nat.cast_nonneg _)

lemma limited_gross0 (hn : threshold ≤ N) :
    limitedSum N 0 0.105 0.12 ≤ 0.0202318691749 * scale N := by
  have h : ∀ x, 0.105 ≤ x → x ≤ 0.12 →
      limitedPoly x 0.1165 ≤ x*(1-x)*quad 0.105 1.4254960185 (-10.90650059) (-67.92019) x := by
    intro x ha hb
    have eq : x*(1-x)*quad 0.105 1.4254960185 (-10.90650059) (-67.92019) x - limitedPoly x 0.1165 =
        (288998795264074393300157843163381448133/50996577444626043765445397760)*(x-0.105)^0*(0.12-x)^8 +
        (270678022054477643205380203957840378889/3012160480932582255376582560)*(x-0.105)^1*(0.12-x)^7 +
        (26495833351837807466203061815694465934179/78316172504247138639791146560)*(x-0.105)^2*(0.12-x)^6 +
        (21519935071021051367056697349220984615559/39158086252123569319895573280)*(x-0.105)^3*(0.12-x)^5 +
        (13167300009163770095141094970756481477039/31326469001698855455916458624)*(x-0.105)^4*(0.12-x)^4 +
        (4864172177557264190157234066937276246619/39158086252123569319895573280)*(x-0.105)^5*(0.12-x)^3 +
        (7165658524764063001484313584226299/78316172504247138639791146560)*(x-0.105)^6*(0.12-x)^2 +
        (1927759768593617213055360180296264092079/274106603764864985239269012960)*(x-0.105)^7*(0.12-x)^1 +
        (324748856006244363572022971963532713813/50996577444626043765445397760)*(x-0.105)^8*(0.12-x)^0 := by
      unfold limitedPoly major poly c quad eps
      ring
    apply sub_nonneg.mp
    rw [eq]
    have h1 := sub_nonneg.mpr ha
    have h2 := sub_nonneg.mpr hb
    positivity
  exact (limited_panel hn (d:=0.1165) (j:=0) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [quad])
    (by norm_num) (by norm_num) h).trans
    (mul_le_mul_of_nonneg_right (by norm_num [cost,integral,eps,max_def]) (scale_nn N))

lemma limited_gross1 (hn : threshold ≤ N) :
    limitedSum N 0 0.12 0.1345 ≤ 0.0176286539573 * scale N := by
  have h : ∀ x, 0.12 ≤ x → x ≤ 0.1345 →
      limitedPoly x 0.1165 ≤ x*(1-x)*quad 0.12 1.2771132005 (-8.89311319) (-44.6769354) x := by
    intro x ha hb
    have eq : x*(1-x)*quad 0.12 1.2771132005 (-8.89311319) (-44.6769354) x - limitedPoly x 0.1165 =
        (14314578519921004958437980430806513266640625/3037700872099577284296488943895017)*(x-0.12)^0*(0.1345-x)^8 +
        (9667797700595690229158193713210383921026875000/130621137500281823224749024587485731)*(x-0.12)^1*(0.1345-x)^7 +
        (1730925394587738821181004722197685198445000000/6220054166680086820226144027975511)*(x-0.12)^2*(0.1345-x)^6 +
        (8436437024700841119445054964324176663748500000/18660162500040260460678432083926533)*(x-0.12)^3*(0.1345-x)^5 +
        (6459389847820979424934465085251828296257300000/18660162500040260460678432083926533)*(x-0.12)^4*(0.1345-x)^4 +
        (49079652985435135062680433784341565062800000/478465705129237447709703386767347)*(x-0.12)^5*(0.1345-x)^3 +
        (843151680676879407832876745213828800000/18660162500040260460678432083926533)*(x-0.12)^6*(0.1345-x)^2 +
        (737628669088191279640393915384847427304400000/130621137500281823224749024587485731)*(x-0.12)^7*(0.1345-x)^1 +
        (75392867641378753777669466785810825788400000/14513459722253535913861002731942859)*(x-0.12)^8*(0.1345-x)^0 := by
      unfold limitedPoly major poly c quad eps
      ring
    apply sub_nonneg.mp
    rw [eq]
    have h1 := sub_nonneg.mpr ha
    have h2 := sub_nonneg.mpr hb
    positivity
  exact (limited_panel hn (d:=0.1165) (j:=0) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [quad])
    (by norm_num) (by norm_num) h).trans
    (mul_le_mul_of_nonneg_right (by norm_num [cost,integral,eps,max_def]) (scale_nn N))

theorem slab_gross (hn : threshold ≤ N) (he : Even N) :
    bill N (slab N 0.37 0.53) ≤ 0.302951484196 * H N := by
  have hv := (limited_cut N 0).trans (add_le_add (limited_gross0 hn) (limited_gross1 hn))
  rw [← add_mul] at hv
  have h := limited_switch hn he hv
  rw [Nat.cast_zero,zero_div,zero_mul,zero_add] at h
  linarith only [h,P13.hpos (above hn)]

#print axioms slab_gross

lemma limited_shift0 (hn : threshold ≤ N) :
    limitedSum N 89000 0.105 0.12 ≤ 0.0098394224231 * scale N := by
  have h : ∀ x, 0.105 ≤ x → x ≤ 0.12 →
      limitedPoly x 0.2055 ≤ x*(1-x)*quad 0.105 0.7005823432 (-6.20194093) (-25.2494486) x := by
    intro x ha hb
    have eq : x*(1-x)*quad 0.105 0.7005823432 (-6.20194093) (-25.2494486) x - limitedPoly x 0.2055 =
        (132682036742324672733737345440433454533/50996577444626043765445397760)*(x-0.105)^0*(0.12-x)^8 +
        (123942329592985459662860532134141742089/3012160480932582255376582560)*(x-0.105)^1*(0.12-x)^7 +
        (12141511873733764332231752391982620250979/78316172504247138639791146560)*(x-0.105)^2*(0.12-x)^6 +
        (9875583412466568161671366546486769652359/39158086252123569319895573280)*(x-0.105)^3*(0.12-x)^5 +
        (6054425055656490855558489367135323629999/31326469001698855455916458624)*(x-0.105)^4*(0.12-x)^4 +
        (2243361845672457752291329881751295830619/39158086252123569319895573280)*(x-0.105)^5*(0.12-x)^3 +
        (4921168084483701220564855763451899/78316172504247138639791146560)*(x-0.105)^6*(0.12-x)^2 +
        (874712951991089870904424528614615042479/274106603764864985239269012960)*(x-0.105)^7*(0.12-x)^1 +
        (21299343167681327614056562904032024259/7285225349232291966492199680)*(x-0.105)^8*(0.12-x)^0 := by
      unfold limitedPoly major poly c quad eps
      ring
    apply sub_nonneg.mp
    rw [eq]
    have h1 := sub_nonneg.mpr ha
    have h2 := sub_nonneg.mpr hb
    positivity
  exact (limited_panel hn (d:=0.2055) (j:=89000) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [quad])
    (by norm_num) (by norm_num) h).trans
    (mul_le_mul_of_nonneg_right (by norm_num [cost,integral,eps,max_def]) (scale_nn N))

lemma limited_shift1 (hn : threshold ≤ N) :
    limitedSum N 89000 0.12 0.1345 ≤ 0.0083326792495 * scale N := by
  have h : ∀ x, 0.12 ≤ x → x ≤ 0.1345 →
      limitedPoly x 0.2055 ≤ x*(1-x)*quad 0.12 0.6132050386 (-5.45498831) (-14.4279823) x := by
    intro x ha hb
    have eq : x*(1-x)*quad 0.12 0.6132050386 (-5.45498831) (-14.4279823) x - limitedPoly x 0.2055 =
        (976499244192177733496719733512125895234375/433957267442796754899498420556431)*(x-0.12)^0*(0.1345-x)^8 +
        (4596851700164685523445995482320543281026875000/130621137500281823224749024587485731)*(x-0.12)^1*(0.1345-x)^7 +
        (824024710878330675592919793933672266605000000/6220054166680086820226144027975511)*(x-0.12)^2*(0.1345-x)^6 +
        (4025642689813225625036749454995580722244500000/18660162500040260460678432083926533)*(x-0.12)^3*(0.1345-x)^5 +
        (3092065820257158103137873929787042402790100000/18660162500040260460678432083926533)*(x-0.12)^4*(0.1345-x)^4 +
        (23608714019184798937508555738703788723600000/478465705129237447709703386767347)*(x-0.12)^5*(0.1345-x)^3 +
        (1960387901951248679142184562044705600000/18660162500040260460678432083926533)*(x-0.12)^6*(0.1345-x)^2 +
        (49343525957940774523230122707444112800400000/18660162500040260460678432083926533)*(x-0.12)^7*(0.1345-x)^1 +
        (36001608111630789116702841930113200670800000/14513459722253535913861002731942859)*(x-0.12)^8*(0.1345-x)^0 := by
      unfold limitedPoly major poly c quad eps
      ring
    apply sub_nonneg.mp
    rw [eq]
    have h1 := sub_nonneg.mpr ha
    have h2 := sub_nonneg.mpr hb
    positivity
  exact (limited_panel hn (d:=0.2055) (j:=89000) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [quad])
    (by norm_num) (by norm_num) h).trans
    (mul_le_mul_of_nonneg_right (by norm_num [cost,integral,eps,max_def]) (scale_nn N))

theorem slab_shift (hn : threshold ≤ N) (he : Even N) :
    bill N (slab N 0.37 0.53) ≤ 0.089 * (slab N 0.37 0.53).card + 0.14540911528 * H N := by
  have hv := (limited_cut N 89000).trans (add_le_add (limited_shift0 hn) (limited_shift1 hn))
  rw [← add_mul] at hv
  have h := limited_switch hn he hv
  push_cast at h
  linarith only [h,P13.hpos (above hn)]

#print axioms slab_shift

/-- Raw price on all three-factor rows in the original remaining panel. -/
theorem remaining_three (hn : threshold ≤ N) (he : Even N) :
    bill N (A88N04.three N) ≤ 0.861825054811702216 * H N := by
  linarith only [Reduce88.remove_prefix hn he,survivor hn he]

/-- A comparison which keeps the full R89 credit, even if the older
alternative estimate was already stronger on this N. -/
theorem old_credit (N : ℕ) :
    Tight89.credit N ≤ credit N + 0.001752886933 * H N := by
  have h : Tight89.margin N - 0.001752886933 * H N ≤ margin N := le_max_right _ _
  unfold Tight89.credit credit
  linarith only [h]

theorem same_ledger (hn : threshold ≤ N) (he : Even N) :
    Close87.net N + Tight89.credit N ≤ 0.802758154187008657 * H N ∧
    Close87.left N + Tight89.credit N ≤ 0.869502137073408657 * H N ∧
    Tight89.receipts N < 0.559911603813408657 * H N + 0.178 * Close86.gap N := by
  refine ⟨by linarith only [old_credit N,net hn he],
    by linarith only [old_credit N,left hn he],?_⟩
  have h := refund hn he
  unfold receipts at h
  unfold Tight89.receipts
  linarith only [old_credit N,h]

#print axioms remaining_three
#print axioms same_ledger

#print axioms row_area
#print axioms blank_volume
#print axioms zero_bill
#print axioms side_gross
#print axioms shifted_price
#print axioms survivor
#print axioms survivor_paid
#print axioms survivor_net
#print axioms all_three
#print axioms joint
#print axioms net
#print axioms left
#print axioms absolute
#print axioms refund

end Article169.A90N16
