import Overlap93

/-! A majorant for the outer prime switch on both wing and tail.
The new variable z = (371/778) x/(1-x) satisfies
  log ((778/1149 - x)/(371/1149)) = log (778/371) + log (1-z) + log (1-x).
Both dilogarithm arguments are at most 371/1149. Their truncation gives
a derivative upper bound on the entire interval without midpoint pricing.
The prime strip argument follows A93N12, down to exponent 0.087.
The signed unit and exceptional transfers refine A93N20 on all three regions. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 9000000
open scoped Classical
namespace Article169.A94N20
open Finset Real
open V04 (size)
open C86N05 (strip W)
open A88N05 (region partners abovePrimes)
open A88N10 (W_nn)
open Move90 (high)
open Tail90 (tailT)
open B90N16 (tailS spare)
open A90N18 (wing Y)
open A92N16 (recovery)
open A93N20 (tailGain wingGain)
open private Article169.E90N01.row Article169.E90N01.count Article169.E90N01.ys
  Article169.E90N01.reduction Article169.E90N01.L Article169.E90N01.L_nn
  Article169.E90N01.D Article169.E90N01.D_low Article169.E90N01.increment
  Article169.E90N01.f Article169.E90N01.F from E90N01
open private Article169.A93N12.prime_count from A93N12
local notation "den" => Article169.E90N01.D
local notation "ell" => Article169.E90N01.L
local notation "row" => Article169.E90N01.row
local notation "innerF" => Article169.E90N01.F
local notation "innerf" => Article169.E90N01.f
local notation "ys" => Article169.E90N01.ys
variable {N r s : ℕ} {a b x y : ℝ}

private def eps : ℝ := 1 / 10^38
private def zeta (x : ℝ) := 371/778 * x / (1-x)
private def li (m : ℕ) (x : ℝ) :=
  ∑ j ∈ range m, x^(j+1) / ((j:ℝ)+1)^2
private def partialLog (m : ℕ) (x : ℝ) :=
  ∑ j ∈ range m, x^(j+1) / ((j:ℝ)+1)
private def c := log (778/371) + eps*10
private def primitive (m : ℕ) (x : ℝ) :=
  c * log (zeta x) - li m (zeta x) - li m x - log (1-x)^2 / 2
private def slope (m : ℕ) (x : ℝ) :=
  (c - partialLog m (zeta x) - (1-x)*partialLog m x + x*log (1-x)) / den x
private def kernel (x : ℝ) := (ell x + eps*10) / den x

private theorem partial_upper (m : ℕ) (hx : 0 < x) (h : x < 1) :
    partialLog m x ≤ -log (1-x) := by
  have hh := Real.hasSum_pow_div_log_of_abs_lt_one (x:=x) (by rwa [abs_of_pos hx])
  rw [← hh.tsum_eq]
  exact hh.summable.sum_le_tsum _ (fun j _ => by positivity)

private theorem li_deriv (m : ℕ) (hx : 0 < x) :
    HasDerivAt (li m) (partialLog m x / x) x := by
  unfold li partialLog
  rw [sum_div]
  refine HasDerivAt.fun_sum fun j _ => ?_
  have h := ((hasDerivAt_id' x).pow (j+1)).div_const (((j:ℝ)+1)^2)
  convert h using 1
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, pow_succ]
  field_simp

private theorem zeta_range (hx : 0.087 ≤ x) (hu : x ≤ 371/1149) :
    0 < zeta x ∧ zeta x < 1 := by
  have h1 : 0 < x := by linarith only [hx]
  have h2 : 0 < 1-x := by linarith only [hu]
  exact ⟨div_pos (mul_pos (by norm_num) h1) h2,
    (div_lt_iff₀ h2).mpr (by linarith only [hu])⟩

private theorem primitive_deriv (m : ℕ) (hx : 0.087 ≤ x) (hu : x ≤ 371/1149) :
    HasDerivAt (primitive m) (slope m x) x := by
  have h1 : 0 < x := by linarith only [hx]
  have h2 : 0 < 1-x := by linarith only [hu]
  have hz := (zeta_range hx hu).1
  have h3 : HasDerivAt zeta (zeta x / den x) x := by
    have h := ((hasDerivAt_id' x).const_mul ((371:ℝ)/778)).div
      ((hasDerivAt_id' x).const_sub 1) h2.ne'
    convert h using 1
    · rfl
    unfold zeta Article169.E90N01.D
    field_simp
    ring
  have h4 := ((((h3.log hz.ne').const_mul c).sub
    ((li_deriv m hz).comp x h3)).sub (li_deriv m h1)).sub
      (((((hasDerivAt_id' x).const_sub 1).log h2.ne').pow 2).div_const 2)
  convert h4 using 1
  · rfl
  unfold slope Article169.E90N01.D
  field_simp
  ring

private theorem kernel_le (m : ℕ) (hx : 0.087 ≤ x) (hu : x ≤ 371/1149) :
    kernel x ≤ slope m x := by
  obtain ⟨hz,hu'⟩ := zeta_range hx hu
  have hx' : 0 < x := by linarith only [hx]
  have h : 0 < 1-x := by linarith only [hu]
  have hi : ell x = log (778/371) + log (1-zeta x) + log (1-x) := by
    have he : (778/1149-x)/(371/1149) = 778/371 * (1-zeta x) * (1-x) := by
      unfold zeta
      field_simp
      ring
    rw [Article169.E90N01.L,he,log_mul (by positivity) h.ne',
      log_mul (by norm_num) (sub_pos.mpr hu').ne']
  unfold kernel slope c
  refine div_le_div_of_nonneg_right ?_ (mul_pos hx' h).le
  linarith only [hi,partial_upper m hz hu',mul_le_mul_of_nonneg_left
    (partial_upper m hx' (by linarith only [hu])) h.le]

private theorem kernel_anti (ha : 0.087 ≤ a) (hab : a ≤ b) (hb : b ≤ 371/1149) :
    kernel b ≤ kernel a := by
  have h1 : 0 < a := by linarith only [ha]
  have h2 : 0 < 1-a := by linarith only [hab,hb]
  have he : ell b ≤ ell a := log_le_log (by linarith only [hb]) (by linarith only [hab])
  have hn := Article169.E90N01.L_nn hb
  unfold kernel
  have hb0 : 0 < den b := mul_pos (h1.trans_le hab) (by linarith only [hb] : 0 < 1-b)
  refine (div_le_div_of_nonneg_right (add_le_add_left he _) hb0.le).trans
    (div_le_div_of_nonneg_left (add_nonneg (hn.trans he) (by norm_num [eps])) (mul_pos h1 h2) ?_)
  unfold Article169.E90N01.D
  linarith only [mul_nonneg (sub_nonneg.mpr hab) (show 0 ≤ 1-a-b by linarith only [hab,hb])]

private theorem increment (m : ℕ) (ha : 0.087 ≤ a) (hab : a ≤ b) (hb : b ≤ 371/1149) :
    kernel b ≤ kernel a ∧ (b-a)*kernel b ≤ primitive m b-primitive m a := by
  refine ⟨kernel_anti ha hab hb,?_⟩
  rcases hab.eq_or_lt with rfl|h
  · simp
  obtain ⟨t,ht,hd⟩ := exists_hasDerivAt_eq_slope (primitive m) (slope m) h
    (fun t ht => (primitive_deriv m (ha.trans ht.1) (ht.2.trans hb)).continuousAt.continuousWithinAt)
    (fun t ht => primitive_deriv m (ha.trans ht.1.le) (ht.2.le.trans hb))
  rw [mul_comm]
  exact (le_div_iff₀ (sub_pos.mpr h)).mp ((kernel_anti (ha.trans ht.1.le) ht.2.le hb).trans
    ((kernel_le m (ha.trans ht.1.le) (ht.2.le.trans hb)).trans hd.le))

#print axioms increment
open private Article169.BE13.cut Article169.BE13.cut_mem from Route56.E13
open private Article169.BG06.large from Route57.G06

private theorem strip_mass (hn : threshold ≤ N) (ha : 0.087 ≤ a) (hab : a ≤ b) :
    ∑ r ∈ strip N a b, W N r ≤ b-a+eps := by
  unfold eps
  have hL := log_pos (Article169.BG06.large hn)
  let c := a - 1/log N
  have hc : c * log N = a*log N-1 := by
    unfold c; rw [sub_mul,div_mul_cancel₀ _ hL.ne']
  have h0 : 0 ≤ c * log N := by
    linarith only [hc,mul_le_mul_of_nonneg_right ha hL.le,Grid80.tall hn]
  have hc' : c * log N ≤ b * log N := by
    linarith only [hc,mul_le_mul_of_nonneg_right hab hL.le]
  have hsub : strip N a b ⊆ Article169.BE13.cut N b \ Article169.BE13.cut N c := by
    intro p hp
    obtain ⟨h,hl,hu⟩ := mem_filter.mp hp
    have hpr := (mem_filter.mp h).2
    rw [mem_sdiff,Article169.BE13.cut_mem hpr,Article169.BE13.cut_mem hpr]
    exact ⟨(div_le_iff₀ hL).mp hu,not_le.mpr
      (by linarith only [hc,(le_div_iff₀ hL).mp hl])⟩
  have mono : Article169.BE13.cut N c ⊆ Article169.BE13.cut N b :=
    Nat.primesLE_mono (Nat.floor_mono (exp_le_exp.mpr hc'))
  have heq (p : ℕ) : W N p = log p / (p:ℝ) / log N := by unfold W size; ring
  simp_rw [heq]
  refine (sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ =>
    div_nonneg (div_nonneg (log_natCast_nonneg p) (Nat.cast_nonneg _)) hL.le)).trans ?_
  rw [sum_sdiff_eq_sub mono]
  simp only [← sum_div,← sub_div]
  change (M50.F (b*log N) - M50.F (c*log N)) / log N ≤ _
  rw [div_le_iff₀ hL]
  linarith only [(M59.F_bounds_five h0).1,(M59.F_bounds_five (h0.trans hc')).2,hc,Grid80.tall hn]

private lemma strip_mass_sub (hn : threshold ≤ N) {S : Finset ℕ} (ha : 0.087 ≤ a) (hab : a ≤ b)
    (hs : S ⊆ strip N a b) : ∑ r ∈ S, W N r ≤ b-a+eps :=
  (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => W_nn _ _)).trans (strip_mass hn ha hab)

private lemma fall (hn : threshold ≤ N) (ha : 0.087 ≤ a) (hab : a ≤ b)
    (f F : ℝ → ℝ) (h0 : 0 ≤ f b)
    (ht : ∀ u v, a ≤ u → u ≤ v → v ≤ b →
      f v ≤ f u ∧ (v-u)*f v ≤ F v-F u) :
    (∑ r ∈ strip N a b, W N r * f (size N r)) ≤ F b-F a+eps*f a := by
  suffices ∀ S : Finset ℕ, ∀ l, a ≤ l → l ≤ b → S ⊆ strip N a l →
      (∑ r ∈ S, W N r * f (size N r)) + (l-a+eps-∑ r ∈ S, W N r)*f l ≤ F l-F a+eps*f a by
    exact (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr (strip_mass_sub hn ha hab (Subset.refl _))) h0)).trans
      (this _ b hab le_rfl (Subset.refl _))
  intro S
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro l hl hb hs
    rcases S.eq_empty_or_nonempty with rfl|hne
    · rw [sum_empty,sum_empty]
      have hh := ht a l le_rfl hl hb
      linarith only [hh.2,mul_le_mul_of_nonneg_left hh.1 (by norm_num [eps] : 0 ≤ eps)]
    obtain ⟨p,hp,hmax⟩ := S.exists_max_image (size N) hne
    obtain ⟨_,hlp,hpb⟩ := mem_filter.mp (hs hp)
    have sub : S ⊆ strip N a (size N p) := by
      intro r hr
      obtain ⟨hm,hu,_⟩ := mem_filter.mp (hs hr)
      exact mem_filter.mpr ⟨hm,hu,hmax r hr⟩
    have hi := ih (S.erase p) (erase_ssubset hp) _ hlp (hpb.trans hb) ((erase_subset p S).trans sub)
    have hh := ht (size N p) l hlp hpb hb
    have hd := mul_nonneg (sub_nonneg.mpr (strip_mass_sub hn ha hlp sub)) (sub_nonneg.mpr hh.1)
    rw [← add_sum_erase S (W N) hp] at hd ⊢
    rw [← add_sum_erase S (fun r => W N r * f (size N r)) hp]
    linarith only [hd,hi,hh.2]



private def scale (N : ℕ) := 1.00000000000000000000000000000000001 * (N:ℝ) / log N

private lemma scale_nn (N : ℕ) : 0 ≤ scale N :=
  div_nonneg (by positivity) (log_natCast_nonneg _)

private lemma per_row (hn : threshold ≤ N) {B : Finset ℕ}
    (hB : ∀ t ∈ B, Nat.Prime t) (pr : r.Prime) (ps : s.Prime)
    (h0 : 0.3 ≤ 1-size N r-size N s) :
    ((partners B N (r*s)).card:ℝ) ≤
      1.00000000000000000000000000000000001 * (N:ℝ) / (r*s:ℕ) / ((1-size N r-size N s) * log N) := by
  have hL : 0 < log N := by linarith only [Grid80.tall hn]
  have hN : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by have := above hn; omega)
  have hr0 : 0 < (r:ℝ) := Nat.cast_pos.mpr pr.pos
  have hs0 : 0 < (s:ℝ) := Nat.cast_pos.mpr ps.pos
  have hn0 : 0 < ((r*s:ℕ):ℝ) := Nat.cast_pos.mpr (Nat.mul_pos pr.pos ps.pos)
  have eq : (1-size N r-size N s) * log N = log ((N:ℝ)/(r*s:ℕ)) := by
    rw [log_div hN.ne' hn0.ne',Nat.cast_mul,log_mul hr0.ne' hs0.ne',size,size,
      sub_mul,sub_mul,one_mul,div_mul_cancel₀ _ hL.ne',div_mul_cancel₀ _ hL.ne']
    ring
  have hlog : 10^38 ≤ log ((N:ℝ)/(r*s:ℕ)) := by
    linarith only [Grid80.tall hn,eq,mul_le_mul_of_nonneg_right h0 hL.le]
  have hz : 0 < 1-size N r-size N s := by linarith only [h0]
  rw [le_div_iff₀ (mul_pos hz hL),eq,mul_div_assoc]
  apply Article169.A93N12.prime_count
    (by linarith only [hlog,log_le_sub_one_of_pos (div_pos hN hn0)]) hlog
  intro t ht
  obtain ⟨hb,hprod⟩ := mem_filter.mp ht
  refine ⟨hB t hb,(le_div_iff₀ hn0).mpr ?_⟩
  rw [mul_comm]
  exact_mod_cast hprod

private lemma inner (hn : threshold ≤ N) (hb : size N r ≤ 371/1149) :
    (∑ s ∈ ys N r, W N s * innerf (size N r) (size N s)) ≤ ell (size N r) + eps*10 := by
  let x := size N r
  have ht : 371/1149 ≤ (1-x)/2 := by unfold x; linarith only [hb]
  have h1 : 0 < 1-x := by linarith only [ht]
  have h2 : 0 < 1-x-371/1149 := by linarith only [ht]
  have h0 : 0 ≤ innerf x ((1-x)/2) := by
    unfold Article169.E90N01.f
    rw [show 1-x-(1-x)/2 = (1-x)/2 by ring]
    positivity
  have h := fall hn (by norm_num : (0.087:ℝ) ≤ 371/1149) ht (innerf x) (innerF x) h0
    (fun _ _ hl huv hv => Article169.E90N01.increment hl huv hv)
  have he : innerF x ((1-x)/2)-innerF x (371/1149) = ell x := by
    unfold Article169.E90N01.F Article169.E90N01.L
    rw [show 1-x-(1-x)/2 = (1-x)/2 by ring,
        show 778/1149-x = 1-x-371/1149 by ring,log_div h2.ne' (by norm_num)]
    ring
  have hs : innerf x (371/1149) ≤ 10 := by
    unfold Article169.E90N01.f
    apply (div_le_iff₀ (mul_pos (by norm_num) h2)).mpr
    linarith only [ht]
  rw [he] at h
  exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hs (by norm_num [eps])))

private lemma row_bound (hn : threshold ≤ N) (hr : r ∈ primes N)
    (ha : 0.087 ≤ size N r) (hb : size N r ≤ 371/1149) :
    row N r ≤ scale N * (W N r * ((ell (size N r)+eps*10)/den (size N r))) := by
  have pr := (mem_filter.mp hr).2
  have hL : 0 < log N := by linarith only [Grid80.tall hn]
  have hd : 0 < den (size N r) := lt_of_lt_of_le (by norm_num) (Article169.E90N01.D_low ha hb)
  unfold Article169.E90N01.row
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (inner hn hb) hd.le) (W_nn N r)) (scale_nn N))
  rw [sum_div,mul_sum,mul_sum]
  refine sum_le_sum fun s hs => ?_
  obtain ⟨hs,hlo,ht⟩ := mem_filter.mp hs
  have ps := (mem_filter.mp hs).2
  have hz : 0.3 ≤ 1-size N r-size N s := by linarith only [hb,ht]
  refine (per_row hn (B := abovePrimes N (371/1149)) (fun _ h => (mem_filter.mp h).2.1)
    pr ps hz).trans_eq ?_
  have hr0 : 0 < (r:ℝ) := Nat.cast_pos.mpr pr.pos
  have hs0 : 0 < (s:ℝ) := Nat.cast_pos.mpr ps.pos
  have h1 : 0 < size N r := by linarith only [ha]
  have h2 : 0 < size N s := by linarith only [hlo]
  have h3 : 0 < 1-size N r := by linarith only [hb]
  have h4 : 0 < 1-size N r-size N s := by linarith only [hz]
  rw [Nat.cast_mul,W,W,scale,Article169.E90N01.D,Article169.E90N01.f]
  field_simp


#print axioms row_bound

private lemma log_two : log (2/1) ≤ 0.693147180559945309417232122 := by
  have h := Real.sum_range_sub_log_div_le (x := 1/3) (by norm_num) 32
  rw [show (1+(1/3:ℝ))/(1-(1/3:ℝ)) = 2/1 by norm_num] at h
  norm_num [sum_range_succ] at h
  linarith only [(abs_le.mp h).2]

private lemma log_top : log (778/1149) ≤ -0.389920753670364079122447418 := by
  have h := Real.sum_range_sub_log_div_le (x := -371/1927) (by norm_num) 22
  rw [show (1+(-371/1927:ℝ))/(1-(-371/1927:ℝ)) = 778/1149 by norm_num] at h
  norm_num [sum_range_succ] at h
  linarith only [(abs_le.mp h).2]

private lemma log_c : log (778/371) ≤ 0.740524461570956463016030473 := by
  have h := Real.sum_range_sub_log_div_le (x := 407/1149) (by norm_num) 34
  rw [show (1+(407/1149:ℝ))/(1-(407/1149:ℝ)) = 778/371 by norm_num] at h
  norm_num [sum_range_succ] at h
  linarith only [(abs_le.mp h).2]

private theorem volume (hn : threshold ≤ N) (ha : 0.087 ≤ a) (hb : a ≤ 371/1149)
    (m : ℕ) (v : ℝ) (hv : (1.00000000000000000000000000000000001:ℝ) *
      (primitive m (371/1149) - primitive m a + 20 * eps) ≤ v) :
    (∑ r ∈ strip N a (371/1149), row N r) ≤ v * ((N:ℝ)/log N) := by
  have hp : 0 ≤ kernel (371/1149) := div_nonneg
    (add_nonneg (Article169.E90N01.L_nn le_rfl) (by norm_num [eps]))
    (by norm_num [Article169.E90N01.D])
  have hq : kernel a ≤ 20 := by
    have hd := Article169.E90N01.D_low ha hb
    have ht : 0 < (778/1149-a)/(371/1149) := by linarith only [hb]
    unfold kernel Article169.E90N01.L eps
    exact (div_le_iff₀ (by linarith only [hd] : 0 < den a)).mpr (by
      linarith only [hd,ha,log_le_sub_one_of_pos ht])
  have ht := fall hn ha hb kernel (primitive m) hp
    (fun _ _ h1 h2 h3 => increment m (ha.trans h1) h2 h3)
  have hs := ht.trans (add_le_add le_rfl
    (show eps * kernel a ≤ 20 * eps by unfold eps at *; linarith only [hq]))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hv
    (div_nonneg (Nat.cast_nonneg _) (log_natCast_nonneg N)))
  rw [mul_comm _ ((N:ℝ)/log N),← mul_assoc,div_mul_eq_mul_div,mul_comm (N:ℝ)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hs (scale_nn N))
  rw [mul_sum]
  refine sum_le_sum fun r hr => ?_
  obtain ⟨hr,hx,hy⟩ := mem_filter.mp hr
  exact row_bound hn hr (ha.trans hx) hy

private lemma wing_lo : -0.091054669452458506300407500 ≤ log (1049/1149) := by
  have h := Real.sum_range_sub_log_div_le (x := -50/1099) (by norm_num) 13
  rw [show (1+(-50/1099:ℝ))/(1-(-50/1099:ℝ)) = 1049/1149 by norm_num] at h
  norm_num [sum_range_succ] at h
  linarith only [(abs_le.mp h).1]

private lemma wing_ratio : log (389179/311200) ≤ 0.223603599717358725201414651 := by
  have h := Real.sum_range_sub_log_div_le (x := 77979/700379) (by norm_num) 17
  rw [show (1+(77979/700379:ℝ))/(1-(77979/700379:ℝ)) = 389179/311200 by norm_num] at h
  norm_num [sum_range_succ] at h
  linarith only [(abs_le.mp h).2]

private theorem wing_volume :
    (1.00000000000000000000000000000000001:ℝ) *
      (primitive 46 (371/1149) - primitive 46 (100/1149) + 20 * eps) ≤ 0.659899651012827537356821 := by
  have hd : log (zeta (371/1149)) - log (zeta (100/1149)) ≤ 2 * 0.693147180559945309417232122 + 0.223603599717358725201414651 := by
    rw [← log_div (by norm_num [zeta]) (by norm_num [zeta]),
      show zeta (371/1149) / zeta (100/1149) = 2^2 * (389179/311200) by norm_num [zeta],
      log_mul (by norm_num) (by norm_num),log_pow]
    norm_num only [Nat.cast_ofNat]
    linarith only [log_two,wing_ratio]
  have hc : 0 ≤ c := add_nonneg (Real.log_nonneg (by norm_num)) (by norm_num [eps])
  have hm := (mul_le_mul_of_nonneg_left hd hc).trans (mul_le_mul_of_nonneg_right
    (show c ≤ 0.740524461570956463016030473 + eps*10 from add_le_add_left log_c _) (by norm_num))
  have ha : log (1-(100/1149))^2 ≤ (-0.091054669452458506300407500:ℝ)^2 := by
    rw [show (1-(100/1149):ℝ) = 1049/1149 by norm_num]
    have hl := Real.log_nonpos (by norm_num : (0:ℝ) ≤ 1049/1149) (by norm_num)
    linarith only [mul_nonneg (sub_nonneg.mpr wing_lo)
      (show 0 ≤ -(-0.091054669452458506300407500:ℝ) - log (1049/1149) by linarith only [hl])]
  have hb : (-0.389920753670364079122447418:ℝ)^2 ≤ log (1-371/1149)^2 := by
    rw [show (1-371/1149:ℝ) = 778/1149 by norm_num]
    linarith only [mul_nonneg (sub_nonneg.mpr log_top)
      (show 0 ≤ -(-0.389920753670364079122447418:ℝ) - log (778/1149) by linarith only [log_top])]
  have hv : li 46 (371/1149) + li 46 (zeta (371/1149)) -
      li 46 (100/1149) - li 46 (zeta (100/1149)) ≥ 0.460395548963473156283814925 := by
    norm_num [li,zeta,sum_range_succ]
  unfold primitive eps
  unfold eps at hm
  linarith only [ha,hb,hm,hv]

private lemma tail_lo : -0.110931560707281681275410601 ≤ log (179/200) := by
  have h := Real.sum_range_sub_log_div_le (x := -21/379) (by norm_num) 13
  rw [show (1+(-21/379:ℝ))/(1-(-21/379:ℝ)) = 179/200 by norm_num] at h
  norm_num [sum_range_succ] at h
  linarith only [(abs_le.mp h).1]

private lemma tail_ratio : log (9487/9336) ≤ 0.016044545426484917826711735 := by
  have h := Real.sum_range_sub_log_div_le (x := 151/18823) (by norm_num) 12
  rw [show (1+(151/18823:ℝ))/(1-(151/18823:ℝ)) = 9487/9336 by norm_num] at h
  norm_num [sum_range_succ] at h
  linarith only [(abs_le.mp h).2]

private theorem tail_volume :
    (1.00000000000000000000000000000000001:ℝ) *
      (primitive 46 (371/1149) - primitive 46 (21/200) + 20 * eps) ≤ 0.537855874245710037714505 := by
  have hd : log (zeta (371/1149)) - log (zeta (21/200)) ≤ 2 * 0.693147180559945309417232122 + 0.016044545426484917826711735 := by
    rw [← log_div (by norm_num [zeta]) (by norm_num [zeta]),
      show zeta (371/1149) / zeta (21/200) = 2^2 * (9487/9336) by norm_num [zeta],
      log_mul (by norm_num) (by norm_num),log_pow]
    norm_num only [Nat.cast_ofNat]
    linarith only [log_two,tail_ratio]
  have hc : 0 ≤ c := add_nonneg (Real.log_nonneg (by norm_num)) (by norm_num [eps])
  have hm := (mul_le_mul_of_nonneg_left hd hc).trans (mul_le_mul_of_nonneg_right
    (show c ≤ 0.740524461570956463016030473 + eps*10 from add_le_add_left log_c _) (by norm_num))
  have ha : log (1-(21/200))^2 ≤ (-0.110931560707281681275410601:ℝ)^2 := by
    rw [show (1-(21/200):ℝ) = 179/200 by norm_num]
    have hl := Real.log_nonpos (by norm_num : (0:ℝ) ≤ 179/200) (by norm_num)
    linarith only [mul_nonneg (sub_nonneg.mpr tail_lo)
      (show 0 ≤ -(-0.110931560707281681275410601:ℝ) - log (179/200) by linarith only [hl])]
  have hb : (-0.389920753670364079122447418:ℝ)^2 ≤ log (1-371/1149)^2 := by
    rw [show (1-371/1149:ℝ) = 778/1149 by norm_num]
    linarith only [mul_nonneg (sub_nonneg.mpr log_top)
      (show 0 ≤ -(-0.389920753670364079122447418:ℝ) - log (778/1149) by linarith only [log_top])]
  have hv : li 46 (371/1149) + li 46 (zeta (371/1149)) -
      li 46 (21/200) - li 46 (zeta (21/200)) ≥ 0.430744197973592829379742192 := by
    norm_num [li,zeta,sum_range_succ]
  unfold primitive eps
  unfold eps at hm
  linarith only [ha,hb,hm,hv]

#print axioms wing_volume
#print axioms tail_volume

def wingVol : ℝ := 0.659899651012827537356821
def tailVol : ℝ := 0.537855874245710037714505

theorem wing_grid (hn : threshold ≤ N) :
    ((region (E90N01.S N) (high N) N).card:ℝ) ≤ wingVol * ((N:ℝ)/log N) :=
  (Article169.E90N01.reduction N).trans
    (volume hn (by norm_num) (by norm_num) 46 wingVol wing_volume)

theorem tail_grid (hn : threshold ≤ N) :
    ((region (tailS N) (high N) N).card:ℝ) ≤ tailVol * ((N:ℝ)/log N) := by
  have heq : (region (tailS N) (high N) N).card =
      ∑ m ∈ tailS N, (partners (high N) N m).card := by
    unfold region partners
    simp only [card_filter,sum_product]
  rw [heq,Nat.cast_sum]
  change (∑ m ∈ tailS N, Article169.E90N01.count N m) ≤ _
  refine (sum_image_le_of_nonneg (f := Article169.E90N01.count N)
    (fun _ _ ↦ Nat.cast_nonneg _)).trans ?_
  rw [sum_sigma]
  have h := volume hn (a:=21/200) (by norm_num) (by norm_num) 46 tailVol tail_volume
  rw [show (21:ℝ)/200 = 0.105 by norm_num] at h
  exact h

#print axioms wing_grid
#print axioms tail_grid

open A88N05 (survivors outputs onAP corrected)
open A90N09 (pay_nn)
open A90N09.Joint (moduli mass payment weight z)
open A90N09.Lift (full distribution admissible Admissible restrict)
open A90N09.Joint.Flex (collect retained exceptional_cost)
open Product86 (exceptionSet)
open A93N20 (delta gain signed_unit)
open Move90 (high_band)
open C86N05 (rem)
open A90N18 (core)
variable {S : Finset ℕ}

/-- Keep the true sieve mass wherever the transfer is used. -/
def massCap : ℝ := 8.00000000000000000032000000000000004
def excCap : ℝ := 8.000000000000000015 / 10^40
def coeff := massCap + excCap

def densitySave (N : ℕ) :=
  (massCap * CN N / log N - mass N) * ((N:ℝ)/log N)

theorem densitySave_nn (hn : threshold ≤ N) (he : Even N) :
    0 ≤ densitySave N :=
  mul_nonneg (sub_nonneg.mpr (A93N08.density_bound hn he))
    (div_nonneg (Nat.cast_nonneg _) (log_natCast_nonneg _))

/-- Only the positive exceptional part remains after the R93 gain. -/
def exactCost (N : ℕ) (S : Finset ℕ) :=
  mass N * (region S (high N) N).card + retained S (high N) N +
    max 0 (-retained S (high N) N)

def saved (N : ℕ) (R : Finset ℕ) (v : ℝ) :=
  coeff * v * H N - exactCost N (restrict R N)

theorem saved_lower (hn : threshold ≤ N) (he : Even N)
    {R : Finset ℕ} {v : ℝ}
    (hv : ((region R (high N) N).card:ℝ) ≤ v * ((N:ℝ)/log N)) :
    v * densitySave N ≤ saved N R v := by
  let S := restrict R N
  let T := high N
  have hsub : region S T N ⊆ region R T N :=
    filter_subset_filter _ (product_subset_product
      (Subset.trans (filter_subset _ _) inter_subset_left) (Subset.refl _))
  have hc : 0 ≤ CN N := by linarith only [Sector.cn N]
  have hl := log_natCast_nonneg N
  have hm : 0 ≤ mass N := by
    rw [A93N19.decompose hn]
    exact add_nonneg (le_trans (by positivity) (A93N19.base hn he))
      (A93N19.extra_nn hn he)
  have hr : retained S T N + max 0 (-retained S T N) ≤
      (8.000000000000000015 * (1/10^40) * CN N / log N) * (region S T N).card := by
    rcases le_total 0 (retained S T N) with hr|hr
    · rw [max_eq_left (neg_nonpos.mpr hr),add_zero]
      exact exceptional_cost S T hn he
    rw [max_eq_right (neg_nonneg.mpr hr),add_neg_cancel]
    positivity
  have hv' := (Nat.cast_le (α:=ℝ) |>.mpr (card_le_card hsub)).trans hv
  have hr' := mul_le_mul_of_nonneg_left hv'
    (show 0 ≤ mass N + 8.000000000000000015 * (1/10^40) * CN N / log N by positivity)
  have id : coeff * v * H N = v * densitySave N +
      (mass N + 8.000000000000000015 * (1/10^40) * CN N / log N) *
      (v * ((N:ℝ)/log N)) := by
    unfold densitySave coeff excCap H
    ring
  rw [saved,id,exactCost]
  linarith only [hr,hr']

theorem signed_price (hn : threshold ≤ N) (he : Even N) (hs : Admissible S N) :
    (∑ x ∈ region S (high N) N, payment N (weight N) x) + gain N S ≤
      exactCost N S + 2 * H N / 10^130 := by
  let T := high N
  have h : (∑ q ∈ moduli N, weight N q * full S T N q) -
      (∑ q ∈ moduli N, weight N q * corrected S T N (exceptionSet N) q) +
      (∑ q ∈ moduli N, (|delta N S q| - delta N S q)) ≤ H N / 10^241 := by
    rw [← sum_sub_distrib,← sum_add_distrib]
    refine le_trans ?_ (distribution S T hn (high_band hn) hs.range he)
    refine sum_le_sum fun q _ ↦ ?_
    rw [← mul_sub,← abs_mul]
    change delta N S q + (|delta N S q| - delta N S q) ≤ |delta N S q|
    linarith only
  rw [collect] at h
  have eq : (∑ x ∈ region S T N, payment N (weight N) x) =
      ∑ q ∈ moduli N, weight N q * ((onAP S T N q).card:ℝ) := by
    unfold payment
    rw [sum_comm]
    refine sum_congr rfl fun q _ ↦ ?_
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
    rfl
  unfold gain exactCost
  linarith only [h,eq,signed_unit hn hs,P13.hpos (above hn)]

theorem paid_cap (hn : threshold ≤ N) (he : Even N) {X R : Finset ℕ} {a : ℝ}
    (hX : X ⊆ outputs (restrict R N) (high N) N) :
    (X.card:ℝ) + recovery N R X + gain N (restrict R N) +
      saved N R a ≤ (coeff * a + 5/10^100) * H N := by
  rw [A92N16.account hX]
  let S := restrict R N
  let T := high N
  have hs : Admissible S N := admissible _ _
  have h : ((survivors S T N).card:ℝ) ≤
      ((survivors S T N).filter (fun x ↦ rem N x ≤ z N)).card +
        ∑ x ∈ survivors S T N, payment N (weight N) x := by
    rw [← sum_boole,← sum_add_distrib,← mul_one ((survivors S T N).card:ℝ),
      ← nsmul_eq_mul,← sum_const]
    refine sum_le_sum fun x hx ↦ ?_
    split
    · exact le_add_of_nonneg_right (pay_nn hn (mem_filter.mp hx).1)
    · rename_i hz
      rw [zero_add,A90N09.Joint.Flex.prime_eq S T hn hx (lt_of_not_ge hz)]
  have hp := sum_sdiff (f:=payment N (weight N))
    (show survivors S T N ⊆ region S T N from filter_subset _ _)
  change ((survivors S T N).card:ℝ) +
    (∑ x ∈ region S T N \ survivors S T N, payment N (weight N) x) + gain N S + saved N R a ≤ _
  unfold saved
  linarith only [h,hp,signed_price hn he hs,
    A90N09.Joint.Flex.small_pairs S T hn hs.range (high_band hn),P13.hpos (above hn)]

def coreVol : ℝ := 0.002210369060996852296828533334271130739555

theorem core_grid (hn : threshold ≤ N) :
    ((region (E90N02.S N) (high N) N).card:ℝ) ≤ coreVol * ((N:ℝ)/log N) := by
  rw [← mul_div_assoc]
  exact A93N12.region_count hn

def coreGain (N : ℕ) :=
  recovery N (E90N02.S N) (core N Y) - A92N05.credit N (E90N02.S N) +
    gain N (restrict (E90N02.S N) N)

theorem recovery_extra {R X : Finset ℕ}
    (h : X ⊆ outputs (restrict R N) (high N) N) :
    (((outputs (restrict R N) (high N) N \ X).card):ℝ) ≤
      recovery N R X - A92N05.credit N R := by
  have hs := A92N05.select_max (R:=R) (N:=N)
    (Subset.refl (outputs (restrict R N) (high N) N))
  have h' := Nat.cast_le (α:=ℝ) |>.mpr hs
  rw [Nat.cast_add] at h'
  rw [card_sdiff_of_subset h,Nat.cast_sub (card_le_card h)]
  have ha := A92N16.account h
  change (X.card:ℝ) + recovery N R X = ((A92N05.good N R).card:ℝ) + A92N05.rejected N R at ha
  unfold A92N05.credit
  linarith only [ha,h']

theorem coreGain_nn (hn : threshold ≤ N) : 0 ≤ coreGain N :=
  add_nonneg ((Nat.cast_nonneg _).trans (recovery_extra (A92N05.core_sub hn))) (A93N20.gain_nn _ _)

theorem tail_bound (hn : threshold ≤ N) (he : Even N) :
    ((tailT N).card:ℝ) + recovery N (tailS N) (tailT N) + tailGain N +
      saved N (tailS N) tailVol ≤ (coeff * tailVol + 5/10^100) * H N :=
  paid_cap hn he (Best91.tail_embedding hn)

theorem wing_signed (hn : threshold ≤ N) (he : Even N) :
    ((wing N Y).card:ℝ) + wingGain N + saved N (E90N01.S N) wingVol ≤
      (coeff * wingVol + 5/10^100) * H N := by
  rw [A93N20.wingGain,← add_assoc]
  exact paid_cap hn he (A92N05.wing_sub hn)

theorem core_credit (hn : threshold ≤ N) (he : Even N) :
    ((core N Y).card:ℝ) + A92N05.credit N (E90N02.S N) + coreGain N +
      saved N (E90N02.S N) coreVol ≤ (coeff * coreVol + 5/10^100) * H N := by
  unfold coreGain
  linarith only [paid_cap hn he (a:=coreVol) (A92N05.core_sub hn)]

#print axioms saved_lower
#print axioms signed_price
#print axioms recovery_extra
#print axioms coreGain_nn
#print axioms tail_bound
#print axioms wing_signed
#print axioms core_credit

/- R93-compatible prices, with the signed terms still on the left. -/
theorem tail_strict (hn : threshold ≤ N) (he : Even N) :
    ((tailT N).card:ℝ) + recovery N (tailS N) (tailT N) + tailGain N +
      tailVol * densitySave N + 7.37604153712239e-10 * H N <
      (8.000000000000000016 * 0.5378558743379105558743373727 + 5/10^100) * H N := by
  have h := tail_bound hn he
  have hl := saved_lower hn he (tail_grid hn)
  unfold coeff massCap excCap tailVol at *
  linarith only [h,hl,P13.hpos (above hn)]

theorem wing_strict (hn : threshold ≤ N) (he : Even N) :
    ((wing N Y).card:ℝ) + wingGain N + wingVol * densitySave N +
      2.18482850870294e-9 * H N <
      (8.000000000000000016 * 0.6598996512859310996512852712 + 5/10^100) * H N := by
  have h := wing_signed hn he
  have hl := saved_lower hn he (wing_grid hn)
  unfold coeff massCap excCap wingVol at *
  linarith only [h,hl,P13.hpos (above hn)]

def extra (N : ℕ) :=
  (saved N (tailS N) tailVol + 2 * saved N (E90N01.S N) wingVol) / 6 +
    saved N (E90N02.S N) coreVol + coreGain N

theorem extra_lower (hn : threshold ≤ N) (he : Even N) :
    0.311819565106224371034853033334271130739555 * densitySave N +
      coreGain N ≤ extra N := by
  have h1 := saved_lower hn he (tail_grid hn)
  have h2 := saved_lower hn he (wing_grid hn)
  have h3 := saved_lower hn he (core_grid hn)
  unfold extra
  unfold tailVol wingVol coreVol at *
  linarith only [h1,h2,h3]

theorem extra_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ extra N :=
  (add_nonneg (mul_nonneg (by norm_num) (densitySave_nn hn he)) (coreGain_nn hn)).trans
    (extra_lower hn he)

/-- Direct replacement for the three switch prices in Best93.lower.
The weights 1, 2 and 6 include the wing term on the left of Union92.combined.
Keep the R93 credits in reserve and add extra exactly once after dividing by six. -/
theorem switch_total (hn : threshold ≤ N) (he : Even N) :
    ((tailT N).card:ℝ) + recovery N (tailS N) (tailT N) + tailGain N +
      2 * (((wing N Y).card:ℝ) + wingGain N) +
      6 * (((core N Y).card:ℝ) + A92N05.credit N (E90N02.S N)) + 6 * extra N <
      14.967339125098769810271639165048965143 * H N := by
  have hw := wing_signed hn he
  have hc := core_credit hn he
  have ht := tail_bound hn he
  unfold extra
  unfold coeff massCap excCap wingVol coreVol tailVol at *
  linarith only [hw,hc,ht,P13.hpos (above hn)]

#print axioms switch_total

open Reverse92 (score)
open B90N05 (paid)
open B90N07 (cleanTwo)

theorem lower (hn : threshold ≤ N) (he : Even N) :
    2 * (0.7665527068367304221933379 * H N + Best93.reserve N + extra N) +
      2 * H N / 10^107 < score N := by
  unfold score Best93.reserve Best92.reserve
  have h := Best93.anchor hn he
  unfold A92N18.scored at h
  linarith only [h,Union92.combined hn,A93N15.short_bound hn he,B90N08.cross_lower hn he,
    switch_total hn he,Quartic93.fourth hn he,P13.hpos (above hn)]

theorem clean (hn : threshold ≤ N) (he : Even N) :
    0.7665527068367304221933379 * H N + Best93.reserve N + extra N +
      paid N Y / 2 < ((cleanTwo N).card:ℝ) := by
  have hs := lower hn he
  unfold score at hs
  linarith only [hs,A92N11.chen_cut hn Y,Clip90.split N Y]

theorem signed (hn : threshold ≤ N) (he : Even N) :
    0.7665527068367304221933379 * H N + Best93.credit N + extra N < (D12 N:ℝ) := by
  have h := congrArg (Nat.cast (R:=ℝ)) (B90N16.two_split N)
  rw [Nat.cast_add] at h
  change ((spare N).card:ℝ) + ((cleanTwo N).card:ℝ) = _ at h
  unfold Best93.credit
  linarith only [h,clean hn he]

theorem chen (hn : threshold ≤ N) (he : Even N) :
    0.7665527068367304221933379 * H N < (D12 N:ℝ) := by
  linarith only [signed hn he,Best93.credit_nn hn he,extra_nn hn he]

open Close86 (gap)
open A90N09.Coupled (pairWave)
open B90N09 (box)

theorem target (hn : threshold ≤ N) (he : Even N) :
    Overlap93.limit N + 1.7024203904466758e-9 * H N + 2 * extra N <
      mass N * (box N).card + 2 * gap N := by
  unfold Overlap93.limit gap
  linarith only [Overlap93.bound hn he,signed hn he,A93N10.gap_identity hn,
    (A93N10.defect_bounds hn).2,P13.hpos (above hn)]

theorem wave (hn : threshold ≤ N) (he : Even N) :
    Close93.fourth N + Overlap93.rest N + 6.8096815617867032e-9 * H N + 8 * extra N <
      pairWave N 4 + 8 * gap N := by
  have hr := Frontier92.evaluate hn
  unfold Frontier92.obstruction at hr
  unfold Close93.fourth gap
  linarith only [hr,signed hn he,A93N10.gap_identity hn,
    (A93N10.defect_bounds hn).2,A93N08.mass_bound hn he,Overlap93.combine hn he,
    P13.hpos (above hn)]

#print axioms tail_strict
#print axioms wing_strict
#print axioms extra_lower
#print axioms extra_nn
#print axioms lower
#print axioms clean
#print axioms signed
#print axioms chen
#print axioms target
#print axioms wave

/- Keep the exact s=3 evaluation to more places. This gives a strict
   lower bound on densitySave even if all other refunds vanish. -/
section Density
open Sift U15 GoldbachBelowTwo.Sieve GoldbachBelowTwo.Sieve.Linear
  GoldbachBelowTwo.Lower170 GoldbachBelowTwo.Lower170.Wire
open A90N09.Joint (radius level_eq mass_eq)
attribute [local irreducible] Mertens52.start Mertens52.eps
private theorem factor_le (hn : threshold ≤ N) :
    Kernel53.factor true N 0.16666666666666666666 (radius N) ≤ cBuchstab / 3 + 1 / 10^60 := by
  have hp := zero_lt_one.trans (show (1:ℝ) < N by exact_mod_cast (show 1 < N from above hn))
  have hl := log_pos (show (1:ℝ) < N by exact_mod_cast (show 1 < N from above hn))
  have hs : log (Kernel53.level N 0.16666666666666666666 (radius N)) / log (Core53.z N 0.16666666666666666666) = 3 := by
    rw [level_eq hn, radius, Core53.z, log_rpow hp, log_rpow hp, mul_div_mul_right _ _ hl.ne']
    norm_num
  simp only [Kernel53.factor,ite_true,hs]
  rw [buchstabF_on_zero_three _ (by norm_num) (by norm_num), S12.preGen_error]
  have heps := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 10^60)
    (pow_le_pow_right₀ (by norm_num) (by decide : 60 ≤ 9995))
  exact add_le_add le_rfl heps

theorem mass_bound (hn : threshold ≤ N) (he : Even N) :
    A90N09.Joint.mass N ≤ (massCap - 2.5987e-35) * CN N / log N := by
  rw [mass_eq hn]
  have hl := log_pos (show (1:ℝ) < N by exact_mod_cast (show 1 < N from above hn))
  have hc : (0.01:ℝ) ≤ 0.16666666666666666666 := by norm_num
  have hd := BD10.density_upper hn he hc (by norm_num)
  have hpair := A93N08.paired_density hn he
  have hp := Sift.positive_density he 0.16666666666666666666
  refine (BL05.upper_density hn he (by norm_num : (0:ℝ) < 0.16666666666666666666) (radius N)).2.trans ?_
  refine (mul_le_mul_of_nonneg_left (factor_le hn) hp.le).trans ?_
  apply (le_div_iff₀ hl).mpr
  unfold massCap
  linarith only [hpair,hd,Sector.cn N]

end Density

theorem density_floor (hn : threshold ≤ N) (he : Even N) :
    2.5987e-35 * H N ≤ densitySave N := by
  have h := mul_le_mul_of_nonneg_right (mass_bound hn he)
    (div_nonneg (Nat.cast_nonneg (α:=ℝ) N) (log_natCast_nonneg N))
  rw [show (massCap - 2.5987e-35) * CN N / log N * ((N:ℝ) / log N) =
      (massCap - 2.5987e-35) * H N by unfold H; ring] at h
  rw [densitySave,sub_mul,show massCap * CN N / log N * ((N:ℝ)/log N) =
    massCap * H N by unfold H; ring]
  linarith only [h]

theorem extra_pos (hn : threshold ≤ N) (he : Even N) :
    8.10e-36 * H N + coreGain N < extra N := by
  linarith only [extra_lower hn he,density_floor hn he,P13.hpos (above hn)]

open A90N09 (edge)
def boxVol : ℝ := 0.713355602171342324395595865328345

theorem box_price (hn : threshold ≤ N) (he : Even N) :
    mass N * (box N).card + boxVol * densitySave N ≤ massCap * boxVol * H N := by
  have h : ((box N).card:ℝ) ≤ boxVol * ((N:ℝ)/log N) := by
    have ht : 90/log N ≤ 90/10^40 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (Grid80.tall hn)
    have ha : 0.41175 ≤ edge := by norm_num [edge]
    refine (C89N05.region_card hn ha (by norm_num [edge])).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (div_nonneg (Nat.cast_nonneg _) (log_natCast_nonneg _))
    unfold boxVol
    linarith only [ht,A93N08.edge_log]
  have hc : 0 ≤ CN N := by linarith only [Sector.cn N]
  have hl := log_natCast_nonneg N
  have hm : 0 ≤ mass N := by
    rw [A93N19.decompose hn]
    exact add_nonneg (le_trans (by positivity) (A93N19.base hn he))
      (A93N19.extra_nn hn he)
  refine (add_le_add (mul_le_mul_of_nonneg_left h hm) le_rfl).trans_eq ?_
  unfold densitySave H
  ring

/-- A unit saved on the Euler mass benefits both the three-factor switches
and the subtraction of the two-factor box. All quantities refer to one N. -/
theorem margin (hn : threshold ≤ N) (he : Even N) :
    Best93.credit N + coreGain N + (A93N10.hits N).card +
      Overlap93.recovered N / 2 + 0.668497366191895533232650965998443630739555 * densitySave N -
      2.086873141106638875503182458 * H N <
      (D b170 N:ℝ) - (3439258:ℝ)/10^12 * H N := by
  have h := target hn he
  unfold Overlap93.limit gap at h
  have hbox := box_price hn he
  unfold massCap boxVol at hbox
  linarith only [h,hbox,extra_lower hn he,P13.hpos (above hn)]

#print axioms mass_bound
#print axioms density_floor
#print axioms extra_pos
#print axioms box_price
#print axioms margin
end Article169.A94N20
