import A101N19

/-! An integrated upper bound for the same one-small/two-high rank-three
selection as in A101N19. Keep the actual first-factor levels separate. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 9000000
set_option exponentiation.threshold 512
open scoped Classical
namespace Article169.A102N19
open Finset Real Tables Angle Pricing
open V04 (size)
open A95N10 (logpos)
open C86N05 (strip mulPair)
open A88N05 (partners survivors)
open A90N09 (rate rate_nn)
open A90N09.Lift (Admissible admissible restrict)
open A99N02 (Triple triples label)
open A101N19 (cols band count hits mids selected cost pack first_low level_bounds)
open private Article169.A94N20.fall Article169.A94N20.eps from A94N20
open private Article169.A93N12.prime_count from A93N12
variable {N r s t : ℕ} {a b u v x : ℝ}

lemma log_lower (hu : 0 < u) (hv : u ≤ v) :
    2 * (v-u)/(v+u) ≤ log v - log u := by
  have hp := hu.trans_le hv
  have hd : 0 < v+u := by positivity
  have h0 := div_nonneg (sub_nonneg.mpr hv) hd.le
  have h1 : (v-u)/(v+u) < 1 := by rw [div_lt_iff₀ hd]; linarith
  have h := Real.sum_range_le_log_div h0 h1 1
  have e : (1+(v-u)/(v+u))/(1-(v-u)/(v+u)) = v/u := by
    rw [div_eq_div_iff (by linarith : 1-(v-u)/(v+u) ≠ 0) hu.ne']
    field_simp; ring
  rw [e,log_div hp.ne' hu.ne'] at h
  norm_num at h
  rw [mul_div_assoc]
  linarith only [h]

def inner (a y : ℝ) := 1/(y*(a-y))
def primitive (a y : ℝ) := (log y - log (a-y))/a

lemma inner_fall (hu : 0 < u) (huv : u ≤ v) (hv : v ≤ a/2) :
    inner a v ≤ inner a u ∧ (v-u)*inner a v ≤ primitive a v - primitive a u := by
  have hp := hu.trans_le huv
  have ha : 0 < a := by linarith
  have hm : 0 < a-v := by linarith
  have hn : 0 < a-u := by linarith
  constructor
  · exact one_div_le_one_div_of_le (by positivity)
      (by linarith only [mul_nonneg (sub_nonneg.mpr huv) (show 0 ≤ a-v-u by linarith)])
  have h := log_lower (mul_pos hu hm)
    (show u*(a-v) ≤ v*(a-u) by linarith only [mul_nonneg ha.le (sub_nonneg.mpr huv)])
  rw [log_mul hp.ne' hn.ne',log_mul hu.ne' hm.ne'] at h
  unfold inner primitive
  rw [← sub_div,le_div_iff₀ ha]
  refine le_trans ?_ (h.trans_eq (by ring))
  rw [mul_one_div,div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_nonneg (mul_nonneg ha.le (sq_nonneg (v-u)))
    (show 0 ≤ a - 2*v by linarith)]

lemma inner_sum (hn : threshold ≤ N) (hr : size N r ≤ 0.18) :
    (∑ s ∈ mids N r, C86N05.W N s * inner (1-size N r) (size N s)) ≤
    log ((0.7055-size N r)/0.2945) / (1-size N r) + 1/10^35 := by
  let a := 1 - size N r
  have ha : 0.82 ≤ a := by unfold a; linarith
  have h := Article169.A94N20.fall hn (by norm_num : (0.087:ℝ) ≤ 0.2945)
    (show 0.2945 ≤ a/2 by linarith) (inner a) (primitive a)
    (by unfold inner; exact one_div_nonneg.mpr (mul_nonneg (by linarith) (by linarith)))
    (fun _ _ h₀ h₁ h₂ ↦ inner_fall (by linarith) h₁ h₂)
  have hs : Article169.A94N20.eps * inner a 0.2945 ≤ 1 / 10^35 := by
    unfold Article169.A94N20.eps inner
    rw [mul_one_div,div_le_iff₀ (show 0 < 0.2945*(a-0.2945) by
      exact mul_pos (by norm_num) (by linarith))]
    linarith only [ha]
  refine h.trans (add_le_add (le_of_eq ?_) hs)
  unfold primitive
  rw [show a-a/2=a/2 by ring,sub_self,zero_div,zero_sub,← neg_div,neg_sub,
    show a-0.2945=0.7055-size N r by unfold a; ring,
    log_div (by linarith : 0.7055-size N r ≠ 0) (by norm_num)]

#print axioms inner_sum
lemma per_product_tight (hn : threshold ≤ N) (pr : r.Prime) (ps : s.Prime)
    (hu : 0.4 ≤ 1-size N r-size N s) :
    count N (r*s) ≤ 1.00000000000000000000000000000000001 * (N:ℝ) / (r*s:ℕ) /
      ((1-size N r-size N s) * log N) := by
  have hl := logpos hn
  have hp := Nat.cast_pos (α:=ℝ) |>.mpr (Nat.mul_pos pr.pos ps.pos)
  have hN := zero_lt_one.trans (show (1:ℝ) < N by exact_mod_cast above hn)
  have eq : (1-size N r-size N s) * log N = log ((N:ℝ)/(r*s:ℕ)) := by
    rw [log_div hN.ne' hp.ne',Nat.cast_mul,log_mul (by exact_mod_cast pr.ne_zero)
      (by exact_mod_cast ps.ne_zero),size,size,sub_mul,sub_mul,one_mul,
      div_mul_cancel₀ _ hl.ne',div_mul_cancel₀ _ hl.ne']
    ring
  have ht : 10^38 ≤ log ((N:ℝ)/(r*s:ℕ)) := by
    linarith only [eq,Grid80.tall hn,mul_le_mul_of_nonneg_right hu hl.le]
  have h := Article169.A93N12.prime_count
    (by linarith only [ht,log_le_sub_one_of_pos (div_pos hN hp)]) ht
    (partners (cols N) N (r*s)) (by
      intro t h
      obtain ⟨h,hb⟩ := mem_filter.mp h
      refine ⟨((band hn).point _ h).1,(le_div_iff₀ hp).mpr ?_⟩
      rw [mul_comm]
      exact_mod_cast hb)
  rw [eq,le_div_iff₀ (by linarith only [ht] : 0 < log ((N:ℝ)/(r*s:ℕ))),mul_div_assoc]
  unfold count
  linarith only [h,div_pos hN hp]

/-- Second order bound with the larger of the two endpoints replaced by
any common upper bound. -/
lemma log_quad {y w c : ℝ} (hy : 0 < y) (hw : 0 < w) (hc : y ≤ c) (hc' : w ≤ c) :
    log y - log w ≤ (y-w)/w - (y-w)^2/(2*w*c) := by
  have cp := hy.trans_le hc
  rcases le_total y w with h|h
  · have hl := log_lower hy h
    refine le_trans (by linarith only [hl] : log y - log w ≤ -(2*(w-y)/(w+y))) ?_
    have hk : 0 ≤ 2*c-(w+y) := by linarith
    field_simp
    linarith only [mul_nonneg (sq_nonneg (w-y)) hk]
  let t := (y-w)/(y+w)
  have h0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr h) (by positivity)
  have h1 : t < 1 := by unfold t; rw [div_lt_iff₀ (by positivity)]; linarith
  have hu := (abs_le.mp (Real.sum_range_sub_log_div_le
    (by rwa [abs_of_nonneg h0] : |t| < 1) 0)).2
  have e : (1+t)/(1-t) = y/w := by
    rw [div_eq_div_iff (by linarith : 1-t ≠ 0) hw.ne']
    unfold t
    field_simp; ring
  rw [e,log_div hy.ne' hw.ne',abs_of_nonneg h0] at hu
  simp only [sum_range_zero,sub_zero,mul_zero,zero_add,pow_one] at hu
  have hd : 0 < 1 - t^2 := by nlinarith
  refine le_trans (by linarith only [hu] : log y-log w ≤ 2*(t/(1-t^2))) ?_
  have eq : 2*(t/(1-t^2)) = (y-w)/w - (y-w)^2/(2*w*y) := by
    rw [← mul_div_assoc,div_eq_iff hd.ne']
    unfold t
    field_simp; ring
  rw [eq]
  exact sub_le_sub le_rfl (div_le_div_of_nonneg_left (sq_nonneg _)
    (by positivity) (mul_le_mul_of_nonneg_left hc (by positivity)))

def major (A B C x : ℝ) := A/x - B - C*x
def antideriv (A B C x : ℝ) := A*log x - B*x - C/2*x^2

lemma outer_fall {A B C : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C) (hu : 0 < u) (huv : u ≤ v) :
    major A B C v ≤ major A B C u ∧
    (v-u)*major A B C v ≤ antideriv A B C v - antideriv A B C u := by
  have hv := hu.trans_le huv
  unfold major antideriv
  constructor
  · exact sub_le_sub (sub_le_sub (div_le_div_of_nonneg_left hA hu huv) le_rfl)
      (mul_le_mul_of_nonneg_left huv hC)
  have h := log_le_sub_one_of_pos (div_pos hu hv)
  rw [log_div hu.ne' hv.ne'] at h
  have e : (v-u)*(A/v) = A*(1-u/v) := by field_simp
  rw [mul_sub,mul_sub,e]
  linarith only [mul_le_mul_of_nonneg_left h hA,mul_nonneg hC (sq_nonneg (v-u))]

def coeff : ℝ := 1.00000000000000000000000000000000001

lemma row (hn : threshold ≤ N) (hr : r ∈ strip N a b)
    (ha : 0.087 ≤ a) (hb : b ≤ 0.18) :
    (∑ s ∈ mids N r, count N (r*s)) ≤
    (coeff * ((N:ℝ)/log N)) * (C86N05.W N r *
      ((log ((0.7055-size N r)/0.2945)/(1-size N r)+1/10^35)/size N r)) := by
  obtain ⟨hr,hl,hu⟩ := mem_filter.mp hr
  have pr := (mem_filter.mp hr).2
  have hx := hu.trans hb
  have hx0 : 0 < size N r := by linarith only [hl,ha]
  have hL := logpos hn
  have hpr := Nat.cast_pos (α:=ℝ) |>.mpr pr.pos
  have hp : 0 ≤ coeff * ((N:ℝ)/log N) := by unfold coeff; positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (inner_sum hn hx) hx0.le) (A88N10.W_nn _ _)) hp)
  rw [sum_div,mul_sum,mul_sum]
  refine sum_le_sum fun s hs ↦ ?_
  obtain ⟨hs,hs₁,hs₂⟩ := mem_filter.mp hs
  have ps := (mem_filter.mp hs).2
  have hps := Nat.cast_pos (α:=ℝ) |>.mpr ps.pos
  have hy : 0 < size N s := by linarith only [hs₁]
  have hz : 0.4 ≤ 1-size N r-size N s := by linarith only [hx,hs₂]
  have hz' : 0 < 1-size N r-size N s := by linarith only [hz]
  refine (per_product_tight hn pr ps hz).trans_eq ?_
  rw [Nat.cast_mul,C86N05.W,C86N05.W,inner,coeff]
  field_simp

#print axioms row
#print axioms log_quad

lemma quad {A B C L : ℝ} (ha : 0.087 ≤ a) (hav : a ≤ v) (hv : v ≤ 0.18)
    (hx : a ≤ x) (hxb : x ≤ 0.18) (hC : 0 ≤ C)
    (hl : log ((0.7055-v)/0.2945) ≤ L)
    (hval : L + 1/10^35 ≤ (A - B*v - C*v^2)*(1-v))
    (hslope : -A-B + 2*(B-C)*v + 3*C*v^2 = -(1/(0.7055-v)))
    (hcurv : 0 ≤ B-C+C*(a+2*v)+1/(2*(0.7055-v)*(0.7055-a))) :
    (log ((0.7055-x)/0.2945)/(1-x) + 1/10^35)/x ≤ major A B C x := by
  have h0 : 0 < x := by linarith
  have h1 : 0 < 1-x := by linarith
  have h2 : 0 < 0.7055-x := by linarith
  have h3 : 0 < 0.7055-v := by linarith
  have ht := log_quad h2 h3 (show 0.7055-x ≤ 0.7055-a by linarith) (by linarith)
  rw [show 0.7055-x-(0.7055-v) = -(x-v) by ring,neg_sq,neg_div,
    div_eq_mul_one_div (x-v),div_eq_mul_one_div ((x-v)^2)] at ht
  rw [log_div h3.ne' (by norm_num)] at hl
  have hy := mul_nonneg hcurv (sq_nonneg (x-v))
  have hz := mul_nonneg hC (mul_nonneg (sub_nonneg.mpr hx) (sq_nonneg (x-v)))
  have he := congrArg (fun d : ℝ ↦ d*(x-v)) hslope
  rw [log_div h2.ne' (by norm_num),div_le_iff₀ h0,major,sub_mul,sub_mul,
    div_mul_cancel₀ _ h0.ne',← le_sub_iff_add_le,div_le_iff₀ h1]
  linarith only [hl,hval,hy,hz,he,ht,h0]

def grid (N : ℕ) (a b : ℝ) := (strip N a b).sigma (mids N)
def products (N : ℕ) (a b : ℝ) := restrict ((grid N a b).image mulPair) N

theorem volume (hn : threshold ≤ N) {A B C L U R : ℝ}
    (ha : 0.087 ≤ a) (hav : a ≤ v) (hvb : v ≤ b) (hb : b ≤ 0.18)
    (hA : 0 ≤ A) (hC : 0 ≤ C) (hf : 0 ≤ major A B C b)
    (hl : log ((0.7055-v)/0.2945) ≤ L)
    (hval : L + 1/10^35 ≤ (A - B*v - C*v^2)*(1-v))
    (hslope : -A-B + 2*(B-C)*v + 3*C*v^2 = -(1/(0.7055-v)))
    (hcurv : 0 ≤ B-C+C*(a+2*v)+1/(2*(0.7055-v)*(0.7055-a)))
    (hu : log (b/a) ≤ U)
    (hr : coeff * (A*U-B*(b-a)-C/2*(b^2-a^2)+Article169.A94N20.eps * major A B C a) ≤ R) :
    (∑ m ∈ products N a b, count N m) ≤ R * ((N:ℝ)/log N) := by
  have h₀ : 0 < a := by linarith
  have h₁ : 0 < b := by linarith
  have h := Article169.A94N20.fall hn ha (hav.trans hvb)
    (major A B C) (antideriv A B C) hf
    (fun _ _ hx hxy _ ↦ outer_fall hA hC (h₀.trans_le hx) hxy)
  have hs : products N a b ⊆ (grid N a b).image mulPair :=
    (filter_subset _ _).trans inter_subset_left
  refine (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ ↦ Nat.cast_nonneg _)).trans ?_
  refine (sum_image_le_of_nonneg (fun _ _ ↦ Nat.cast_nonneg _)).trans ?_
  unfold grid
  rw [sum_sigma]
  have hp : 0 ≤ (N:ℝ)/log N := div_nonneg (Nat.cast_nonneg _) (logpos hn).le
  have hc : 0 ≤ coeff := by norm_num [coeff]
  have hrw : coeff * ((N:ℝ)/log N) *
      (antideriv A B C b - antideriv A B C a + Article169.A94N20.eps * major A B C a)
      ≤ R * ((N:ℝ)/log N) := by
    rw [mul_right_comm]
    rw [log_div h₁.ne' h₀.ne'] at hu
    refine mul_le_mul_of_nonneg_right (le_trans (mul_le_mul_of_nonneg_left ?_ hc) hr) hp
    unfold antideriv
    linarith only [mul_le_mul_of_nonneg_left hu hA]
  have hnn := mul_nonneg hc hp
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left h hnn).trans hrw)
  rw [mul_sum]
  refine sum_le_sum fun r hmem ↦ (row hn hmem ha hb).trans ?_
  obtain ⟨_,hx,hxb⟩ := mem_filter.mp hmem
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (quad ha hav (hvb.trans hb) hx (hxb.trans hb) hC hl hval hslope hcurv)
    (A88N10.W_nn N r)) hnn

#print axioms volume

def series (x : ℚ) : ℚ :=
  let z := (x-1)/(x+1)
  2 * ((∑ i ∈ range 13, z^(2*i+1) / (2*(i:ℚ)+1)) + z^27 / (1-z^2))

lemma log_cert (q l : ℚ) (hq : 1 ≤ q) (hl : series q ≤ l) :
    log (q:ℝ) ≤ (l:ℝ) := by
  have hq' : (1:ℝ) ≤ (q:ℝ) := by exact_mod_cast hq
  have hp : 0 < (q:ℝ)+1 := by linarith
  let z := ((q:ℝ)-1)/((q:ℝ)+1)
  have h0 : 0 ≤ z := div_nonneg (by linarith) hp.le
  have h1 : z < 1 := by unfold z; rw [div_lt_iff₀ hp]; linarith
  have h := (abs_le.mp (Real.sum_range_sub_log_div_le
    (by rwa [abs_of_nonneg h0] : |z| < 1) 13)).2
  have e : (1+z)/(1-z) = (q:ℝ) := by
    rw [div_eq_iff (by linarith : 1-z ≠ 0)]
    unfold z
    field_simp; ring
  rw [e,abs_of_nonneg h0] at h
  refine le_trans ?_ ((Rat.cast_le (K:=ℝ)).mpr hl)
  unfold series
  push_cast
  unfold z at h
  linarith only [h]

def lo (i : ℕ) : ℝ := edges.getD i 0
def hi (i : ℕ) : ℝ := min 0.18 (edges.getD (i+1) 0 : ℝ)
def cap (i : ℕ) : ℝ :=
  [0.15104286919,0.10206194082,0.09146298776,0.04525992157,
   0.04585427341,0.06927312252,0.05472662106].getD i 0

/- Each line uses the midpoint of a level and two certified log bounds. -/
set_option maxHeartbeats 24000000 in
theorem volumes (hn : threshold ≤ N) (i : ℕ) (hi' : i ∈ range 7) :
    (∑ m ∈ products N (lo i) (hi i), count N m) ≤ cap i * ((N:ℝ)/log N) := by
  rw [mem_range] at hi'
  interval_cases i
  · have hL := log_cert (1400594/676761) 0.72733352882 (by decide +kernel) (by decide +kernel)
    have hU := log_cert (24129/20000) 0.18768216304 (by decide +kernel) (by decide +kernel)
    refine volume hn (v:=44129/459600) (A:=4293101157127375280048977/4930841598384000000000000)
      (B:=0.45139920609) (C:=2.466029666) (L:=0.72733352882) (U:=0.18768216304)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      norm_num [lo,hi,edges,cap,List.getD,min_def,major,coeff,Article169.A94N20.eps] at hL hU ⊢ <;>
      first | exact hL | exact hU
  · have hL := log_cert (2373/1178) 0.70033689223 (by decide +kernel) (by decide +kernel)
    have hU := log_cert (239/210) 0.12935602122 (by decide +kernel) (by decide +kernel)
    refine volume hn (v:=449/4000) (A:=3296748117156963397/3796800000000000000)
      (B:=0.40469211461) (C:=2.69681459) (L:=0.70033689223) (U:=0.12935602122)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      norm_num [lo,hi,edges,cap,List.getD,min_def,major,coeff,Article169.A94N20.eps] at hL hU ⊢ <;>
      first | exact hL | exact hU
  · have hL := log_cert (1157/589) 0.67515954355 (by decide +kernel) (by decide +kernel)
    have hU := log_cert (269/239) 0.11824782768 (by decide +kernel) (by decide +kernel)
    refine volume hn (v:=127/1000) (A:=500564485832970313/578500000000000000)
      (B:=0.35307357857) (C:=2.917790074) (L:=0.67515954355) (U:=0.11824782768)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      norm_num [lo,hi,edges,cap,List.getD,min_def,major,coeff,Article169.A94N20.eps] at hL hU ⊢ <;>
      first | exact hL | exact hU
  · have hL := log_cert (4535/2356) 0.65485981778 (by decide +kernel) (by decide +kernel)
    have hU := log_cert (571/538) 0.0595306495 (by decide +kernel) (by decide +kernel)
    refine volume hn (v:=1109/8000) (A:=250077927364203529/290240000000000000)
      (B:=0.29722678622) (C:=3.13121204) (L:=0.65485981778) (U:=0.0595306495)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      norm_num [lo,hi,edges,cap,List.getD,min_def,major,coeff,Article169.A94N20.eps] at hL hU ⊢ <;>
      first | exact hL | exact hU
  · have hL := log_cert (2233/1178) 0.63952788763 (by decide +kernel) (by decide +kernel)
    have hU := log_cert (607/571) 0.06113958141 (by decide +kernel) (by decide +kernel)
    refine volume hn (v:=589/4000) (A:=1227090458721689389/1429120000000000000)
      (B:=0.25488017645) (C:=3.281119975) (L:=0.63952788763) (U:=0.06113958141)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      norm_num [lo,hi,edges,cap,List.getD,min_def,major,coeff,Article169.A94N20.eps] at hL hU ⊢ <;>
      first | exact hL | exact hU
  · have hL := log_cert (115/62) 0.61779774332 (by decide +kernel) (by decide +kernel)
    have hU := log_cert (667/607) 0.09426125486 (by decide +kernel) (by decide +kernel)
    refine volume hn (v:=637/4000) (A:=5971152131213498483/6992000000000000000)
      (B:=0.19335498334) (C:=3.485274917) (L:=0.61779774332) (U:=0.09426125486)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      norm_num [lo,hi,edges,cap,List.getD,min_def,major,coeff,Article169.A94N20.eps] at hL hU ⊢ <;>
      first | exact hL | exact hU
  · have hL := log_cert (4257/2356) 0.59159942106 (by decide +kernel) (by decide +kernel)
    have hU := log_cert (720/667) 0.0764611661 (by decide +kernel) (by decide +kernel)
    refine volume hn (v:=1387/8000) (A:=5762489850924443993/6811200000000000000)
      (B:=0.09606435083) (C:=3.7824358) (L:=0.59159942106) (U:=0.0764611661)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      norm_num [lo,hi,edges,cap,List.getD,min_def,major,coeff,Article169.A94N20.eps] at hL hU ⊢ <;>
      first | exact hL | exact hU

#print axioms volumes

/-- The raw word price is constant on each of the seven levels. -/
def fee (i : ℕ) : ℝ := ((180000000 - V20.debits.getD i 0 : ℕ):ℝ) / 10^7

def key (N : ℕ) (t : Triple) := level N t.1
def bucket (N i : ℕ) := (selected N).filter fun t ↦ key N t = i

lemma level_lower {k : ℕ} (hk : k ≤ 24)
    (h : (edges.getD k 0:ℝ) ≤ size N r) : k ≤ level N r := by
  have tab : ∀ i ∈ range 24, ∀ j ∈ range 25, i+1 ≤ j →
      edges.getD (i+1) 0 ≤ edges.getD j 0 := by decide +kernel
  unfold level
  refine (card_range k).symm.le.trans (card_le_card ?_)
  intro j hj
  have hj' := mem_range.mp hj
  have hj24 := mem_range.mpr (show j < 24 by omega)
  exact mem_filter.mpr ⟨hj24,((Rat.cast_le (K:=ℝ)).mpr (tab j hj24 k
    (mem_range.mpr (by omega)) hj')).trans h⟩

lemma level_high (h : 0.2945 < size N r) : 16 ≤ level N r :=
  level_lower (by decide) (le_trans (by norm_num [edges,List.getD]) h.le)

lemma level_mem {t : Triple} (ht : t ∈ selected N) : key N t ∈ range 7 := by
  rcases t with ⟨r,s,t⟩
  obtain ⟨ht,hu,_⟩ := mem_filter.mp ht
  exact mem_range.mpr (Nat.lt_succ_of_le (level_bounds (first_low ht) hu).1)

lemma bracket (ht : (r,s,t) ∈ selected N) :
    lo (level N r) ≤ size N r ∧ size N r ≤ hi (level N r) := by
  obtain ⟨ht,hu,_⟩ := mem_filter.mp ht
  obtain ⟨hk,hl⟩ := level_bounds (first_low ht) hu
  refine ⟨hl,le_min hu.le ?_⟩
  by_contra! h
  have := level_lower (k:=level N r + 1) (by omega) h.le
  omega

theorem exact_price (ht : (r,s,t) ∈ selected N) :
    A99N02.weight (label N (r,s,t)) = fee (level N r) := by
  obtain ⟨ht,hu,hs,hq⟩ := mem_filter.mp ht
  change size N r < 0.18 at hu
  change 0.2945 < size N s at hs
  change 0.2945 < size N t at hq
  obtain ⟨hp,hf,he⟩ := A99N02.recover ht
  obtain ⟨hl,h3⟩ := mem_filter.mp hp
  have hw := (A99N14.weight3 hl h3).1
  rw [he] at hw
  have hz : V20.low N (r*s*t) = [level N r] := by
    have hk : level N r < 16 := by
      have := (level_bounds (first_low ht) hu).1
      omega
    have hk' := not_lt.mpr (level_high hs)
    have hk'' := not_lt.mpr (level_high hq)
    have hrs : r < s := (mem_filter.mp ht).2.1
    have hst : s < t := (mem_filter.mp ht).2.2.1
    have nd : [r,s,t].Nodup := by simp [hrs.ne,hst.ne,(hrs.trans hst).ne]
    unfold V20.low marks
    rw [hf,List.dedup_eq_self.mpr nd]
    apply List.perm_singleton.mp
    have hh := (List.perm_insertionSort (· ≤ ·) ([r,s,t].map (level N))).filter
      (fun x ↦ decide (x < 16))
    simpa only [List.map_cons,List.map_nil,List.filter_cons,List.filter_nil,
      decide_eq_true hk,decide_eq_false hk',decide_eq_false hk'',Bool.false_eq_true,
      ite_true,ite_false] using hh
  have hp0 : pay (charge N) (r*s*t) = 0 := by
    refine sum_eq_zero fun i hi ↦ ?_
    have tab : ∀ j ∈ range 20, 483039600 ≤ Pricing.cuts.getD j 0 ∧
        Pricing.cuts.getD (j+1) 0 ≤ 515872275 := by decide +kernel
    have h₁ : (483039600:ℝ) ≤ Pricing.cuts.getD i 0 := by exact_mod_cast (tab i hi).1
    have h₂ : (Pricing.cuts.getD (i+1) 0:ℝ) ≤ 515872275 := by exact_mod_cast (tab i hi).2
    have hzero : (r*s*t).primeFactors.filter (A99N02.inside N i) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro q h
      obtain ⟨hm,hlo,hhi⟩ := mem_filter.mp h
      have hmem := Nat.mem_primeFactors_iff_mem_primeFactorsList.mp hm
      rw [hf] at hmem
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hmem
      unfold size at hu hs hq
      rcases hmem with rfl|rfl|rfl <;> linarith only [hlo,hhi,hu,hs,hq,h₁,h₂]
    change (((r*s*t).primeFactors.filter (A99N02.inside N i)).card:ℝ) *
      (penalties.getD i 0:ℝ) / 10^7 = 0
    simp [hzero]
  rw [← A99N02.exact_weight ht,U20.residual,hp0,sub_zero]
  rw [hz] at hw
  refine hw.trans ?_
  simp [A99N14.basic,A99N14.dust,fee]

#print axioms exact_price

lemma inclusion (hn : threshold ≤ N) {i : ℕ} :
    (bucket N i).image pack ⊆ survivors (products N (lo i) (hi i)) (cols N) N := by
  intro x hx
  obtain ⟨⟨r,s,t⟩,hBucket,rfl⟩ := mem_image.mp hx
  obtain ⟨h,hi⟩ := mem_filter.mp hBucket
  subst i
  obtain ⟨he,hp⟩ := mem_filter.mp (A101N19.embed hn h).1
  obtain ⟨h₁,h₂⟩ := mem_filter.mp he
  obtain ⟨hm,ht⟩ := mem_product.mp h₁
  obtain ⟨h₃,hg⟩ := mem_filter.mp hm
  have hr := (mem_product.mp (mem_filter.mp (mem_filter.mp h).1).1)
  have hprime := (mem_filter.mp hr.1).2
  have ps := (mem_filter.mp (mem_product.mp hr.2).1).2
  have pt := (mem_filter.mp (mem_product.mp hr.2).2).2
  have hst : s < t := (mem_filter.mp (mem_filter.mp h).1).2.2.1
  have hle : r*s*t ≤ N := h₂
  have hl := logpos hn
  have ht' : size N s ≤ size N t := div_le_div_of_nonneg_right
    (log_le_log (Nat.cast_pos.mpr ps.pos) (Nat.cast_le.mpr hst.le)) hl.le
  have hsum : size N r + size N s + size N t ≤ 1 := by
    unfold size
    rw [← add_div,← add_div,← log_mul (by exact_mod_cast hprime.ne_zero)
      (by exact_mod_cast ps.ne_zero),← Nat.cast_mul,
      ← log_mul (by exact_mod_cast (Nat.mul_pos hprime.pos ps.pos).ne')
      (by exact_mod_cast pt.ne_zero),← Nat.cast_mul,div_le_iff₀ hl,one_mul]
    exact log_le_log (Nat.cast_pos.mpr (Nat.mul_pos (Nat.mul_pos hprime.pos ps.pos) pt.pos))
      (Nat.cast_le.mpr hle)
  have hs : s ∈ mids N r := mem_filter.mpr ⟨(mem_product.mp hr.2).1,
    (mem_filter.mp h).2.2.1.le,by linarith only [hsum,ht']⟩
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨?_,ht⟩,h₂⟩,hp⟩
  exact mem_filter.mpr ⟨mem_inter.mpr ⟨mem_image.mpr ⟨⟨r,s⟩,mem_sigma.mpr
    ⟨mem_filter.mpr ⟨hr.1,bracket h⟩,hs⟩,rfl⟩,(mem_inter.mp h₃).2⟩,hg⟩

theorem prices (N : ℕ) :
    cost N = ∑ i ∈ range 7, fee i * (bucket N i).card := by
  unfold cost
  rw [← sum_fiberwise_of_maps_to (g:=key N) (fun _ ht ↦ level_mem ht)]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [mul_comm,← nsmul_eq_mul,← sum_const]
  refine sum_congr rfl ?_
  rintro ⟨r,s,t⟩ h
  exact (exact_price (mem_filter.mp h).1).trans (congrArg fee (mem_filter.mp h).2)

def support (N i : ℕ) := products N (lo i) (hi i)

lemma dominated (hn : threshold ≤ N) (i : ℕ) :
    ((bucket N i).card:ℝ) ≤ ∑ m ∈ support N i, hits N m := by
  have hc := card_le_card (inclusion hn (i:=i))
  rw [card_image_of_injOn ((A101N19.inj N).mono
    (show (↑(bucket N i) : Set Triple) ⊆ ↑(selected N) from
      fun _ ht ↦ (mem_filter.mp ht).1))] at hc
  have hh : ∑ m ∈ support N i, hits N m =
      ((survivors (support N i) (cols N) N).card:ℝ) := by
    simpa [hits,survivors] using Clip94.fibers N (support N i) (cols N)
      (fun x ↦ (C86N05.rem N x).Prime) (fun _ ↦ 1)
  rw [hh]
  exact Nat.cast_le.mpr hc

/-- Count unused prime outputs and the negative row errors. The transfer
is applied only to the rows with positive error. -/
def unused (N i : ℕ) := (∑ m ∈ support N i, hits N m) - (bucket N i).card

def negative (N i : ℕ) :=
  ∑ m ∈ support N i, max 0 (rate N * count N m - hits N m)

def refund (N : ℕ) := ∑ i ∈ range 7, fee i * (unused N i + negative N i)

lemma refund_nn (hn : threshold ≤ N) : 0 ≤ refund N := by
  refine sum_nonneg fun i _ ↦ mul_nonneg (by unfold fee; positivity) ?_
  exact add_nonneg (sub_nonneg.mpr (dominated hn i))
    (sum_nonneg fun _ _ ↦ le_max_left _ _)

def limit (i : ℕ) := 8.000000000000000016 * cap i + 1/10^98

theorem level_bound (hn : threshold ≤ N) (he : Even N) {i : ℕ} (hi : i ∈ range 7) :
    ((bucket N i).card:ℝ) + (unused N i + negative N i) ≤ limit i * H N := by
  let p := fun m ↦ rate N * count N m ≤ hits N m
  let S := support N i
  have hs : Admissible S N := admissible _ _
  have ht : Admissible (S.filter p) N :=
    ⟨(filter_subset _ _).trans hs.range,fun m hm ↦ hs.tag m (mem_filter.mp hm).1⟩
  have hp := A101N19.transfer hn he ht
  have e : (∑ m ∈ S.filter p, (hits N m - rate N * count N m)) =
      (∑ m ∈ S, hits N m) + negative N i - rate N * ∑ m ∈ S, count N m := by
    unfold negative
    rw [sum_filter,mul_sum,← sum_add_distrib,← sum_sub_distrib]
    refine sum_congr rfl fun m _ ↦ ?_
    by_cases h : rate N * count N m ≤ hits N m
    · rw [ite_eq_left h,max_eq_left (sub_nonpos.mpr h),add_zero]
    · rw [ite_eq_right h,max_eq_right (sub_nonneg.mpr (le_of_not_ge h))]
      ring
  have hc := mul_le_mul_of_nonneg_left (volumes hn i hi) (rate_nn N)
  have heq : rate N * (cap i * ((N:ℝ)/log N)) =
      8.000000000000000016 * cap i * H N := by unfold rate H; ring
  rw [e] at hp
  change rate N * (∑ m ∈ S, count N m) ≤ _ at hc
  rw [heq] at hc
  unfold unused limit
  linarith only [hp,hc]

lemma total : (∑ i ∈ range 7, fee i * limit i) < 22.24913683 := by
  norm_num [sum_range_succ,fee,limit,cap,V20.debits,List.getD]

theorem with_refund (hn : threshold ≤ N) (he : Even N) :
    cost N + refund N < 22.24913683 * H N := by
  rw [prices,refund,← sum_add_distrib]
  refine lt_of_le_of_lt ?_ (mul_lt_mul_of_pos_right total (P13.hpos (above hn)))
  rw [sum_mul]
  refine sum_le_sum fun i hi ↦ ?_
  rw [← mul_add,mul_assoc]
  exact mul_le_mul_of_nonneg_left (level_bound hn he hi) (by unfold fee; positivity)

theorem bound (hn : threshold ≤ N) (he : Even N) :
    A101N19.cost N < 22.24913683 * H N :=
  lt_of_le_of_lt (le_add_of_nonneg_right (refund_nn hn)) (with_refund hn he)

theorem remainder_bound (hn : threshold ≤ N) (he : Even N) :
    A100N02.remainder N + refund N < A101N19.rest N + 22.24913683 * H N := by
  rw [A101N19.exact_split,add_assoc]
  exact add_lt_add_right (with_refund hn he) _

#print axioms prices
#print axioms dominated
#print axioms level_bound
#print axioms with_refund
#print axioms bound
#print axioms remainder_bound
end Article169.A102N19
