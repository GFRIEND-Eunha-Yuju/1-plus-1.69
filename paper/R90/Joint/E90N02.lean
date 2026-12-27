import Fine89

/-! R90. Switched volume for the central triangle. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 3500000
open scoped Classical
namespace Article169.E90N02
open Finset Real
open V04 (size)
open C86N05 (strip W)
open A88N05 (region abovePrimes partners)
variable {N m r s : ℕ}

def S (N : ℕ) : Finset ℕ :=
  (((primes N) ×ˢ (primes N)).filter fun p =>
    371/1149 ≤ size N p.1 ∧ size N p.1 < 1/3 ∧
    size N p.1 ≤ size N p.2 ∧ size N p.1 + 2 * size N p.2 < 1 ∧
    p.1 * p.2 ≤ N).image fun p => p.1 * p.2

theorem mem_S :
    m ∈ S N ↔ ∃ r s, r ∈ primes N ∧ s ∈ primes N ∧
      371/1149 ≤ size N r ∧ size N r < 1/3 ∧
      size N r ≤ size N s ∧ size N r + 2 * size N s < 1 ∧
      r*s ≤ N ∧ r*s = m := by
  constructor
  · intro h
    obtain ⟨⟨r,s⟩,hp,he⟩ := mem_image.mp h
    obtain ⟨h,ha,hb,hc,hd,hN⟩ := mem_filter.mp hp
    exact ⟨r,s,(mem_product.mp h).1,(mem_product.mp h).2,ha,hb,hc,hd,hN,he⟩
  rintro ⟨r,s,hr,hs,ha,hb,hc,hd,hN,he⟩
  exact mem_image.mpr ⟨(r,s),mem_filter.mpr ⟨mem_product.mpr ⟨hr,hs⟩,ha,hb,hc,hd,hN⟩,he⟩

theorem cover (hr : r ∈ primes N) (hs : s ∈ primes N)
    (ha : 371/1149 ≤ size N r) (hb : size N r < 1/3)
    (hc : size N r ≤ size N s) (hd : size N r + 2 * size N s < 1)
    (hN : r*s ≤ N) : r*s ∈ S N :=
  mem_S.mpr ⟨r,s,hr,hs,ha,hb,hc,hd,hN,rfl⟩

open A88N10 (W_nn top)

/-- Enlarge the set of pairs to closed logarithmic strips for the upper sum. -/
private def ys (N r : ℕ) := strip N (size N r) (top (size N r))
private def count (N m : ℕ) : ℝ := (partners (abovePrimes N (371/1149)) N m).card
private def row (N r : ℕ) : ℝ := ∑ s ∈ ys N r, count N (r*s)

private lemma reduction (N : ℕ) :
    ((region (S N) (abovePrimes N (371/1149)) N).card : ℝ) ≤
      ∑ r ∈ strip N (371/1149) (1/3), row N r := by
  have heq : (region (S N) (abovePrimes N (371/1149)) N).card =
      ∑ m ∈ S N, (partners (abovePrimes N (371/1149)) N m).card := by
    unfold region partners
    simp only [card_filter,sum_product]
  rw [heq,Nat.cast_sum]
  let T := (strip N (371/1149) (1/3)).sigma (ys N)
  have hsub : S N ⊆ T.image C86N05.mulPair := by
    intro m hm
    obtain ⟨r,s,hr,hs,ha,hb,hc,hd,_,rfl⟩ := mem_S.mp hm
    refine mem_image.mpr ⟨⟨r,s⟩,mem_sigma.mpr ⟨?_,?_⟩,rfl⟩
    · exact mem_filter.mpr ⟨hr,ha,hb.le⟩
    · exact mem_filter.mpr ⟨hs,hc,show size N s ≤ (1-size N r)/2 by linarith only [hd]⟩
  change (∑ m ∈ S N, count N m) ≤ _
  refine (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.cast_nonneg _)).trans ?_
  refine (sum_image_le_of_nonneg (f := count N) (fun _ _ => Nat.cast_nonneg _)).trans ?_
  unfold T
  rw [sum_sigma]
  exact le_rfl

/- Sharpen A86N16.prime_count at the available logarithmic height. -/
open scoped LSeries.notation
open ArithmeticFunction hiding log id
private theorem prime_count {x : ℝ} (hx : 2 ≤ x) (hl : 10^38 ≤ log x)
    (s : Finset ℕ) (hs : ∀ t ∈ s, t.Prime ∧ (t:ℝ) ≤ x) :
    (s.card:ℝ) * log x ≤ 1.0000000000000000001 * x := by
  have hx0 : 0 < x := by linarith only [hx]
  have hl0 : 0 < log x := by linarith only [hl]
  let y := x / (10^20 * log x)
  have hy : 0 < y := by unfold y; positivity
  have hy' : log x ≤ 1.00000000000000000002 * log y := by
    have h := log_le_sub_one_of_pos (div_pos hl0 (by norm_num : (0:ℝ) < 10^20))
    rw [log_div hl0.ne' (by norm_num),log_pow] at h
    unfold y
    rw [log_div hx0.ne' (by positivity),log_mul (by norm_num) hl0.ne',log_pow]
    norm_num only [Nat.cast_ofNat] at h ⊢
    linarith only [h,hl,log_le_sub_one_of_pos (show (0:ℝ)<10 by norm_num)]
  have hs1 : (∑ t ∈ s, Λ t) ≤ 1.00000000000000000001 * x := by
    have sub : s ⊆ Ioc 0 ⌊x⌋₊ := fun t ht =>
      mem_Ioc.mpr ⟨(hs t ht).1.pos,Nat.le_floor (hs t ht).2⟩
    have hv := (le_abs_self _).trans (A81N11.psi_fourteen hx hl)
    have hp : (10:ℝ)^20 ≤ log x ^ 14 :=
      le_trans (by norm_num : (10:ℝ)^20 ≤ 100^14)
        (pow_le_pow_left₀ (by norm_num) (by linarith only [hl] : (100:ℝ) ≤ log x) _)
    have h := div_le_div_of_nonneg_left hx0.le (by norm_num : (0:ℝ) < 10^20) hp
    refine (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => vonMangoldt_nonneg)).trans ?_
    change Chebyshev.psi x ≤ _
    linarith only [hv,h]
  have hs2 : (∑ t ∈ s, if (t:ℝ) ≤ y then log x else 0) ≤ x / 10^20 := by
    have sub : s.filter (fun t : ℕ => (t:ℝ) ≤ y) ⊆ Ioc 0 ⌊y⌋₊ := by
      intro t ht
      exact mem_Ioc.mpr ⟨(hs t (mem_filter.mp ht).1).1.pos,Nat.le_floor (mem_filter.mp ht).2⟩
    have h := card_le_card sub
    rw [Nat.card_Ioc,Nat.sub_zero] at h
    rw [←sum_filter,sum_const,nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr h).trans (Nat.floor_le hy.le)) hl0.le).trans_eq ?_
    unfold y
    field_simp
  have hs3 : ∑ _ ∈ s, log x ≤ ∑ t ∈ s, (1.00000000000000000002 * Λ t + if (t:ℝ) ≤ y then log x else 0) := by
    refine sum_le_sum fun t ht => ?_
    split
    · exact le_add_of_nonneg_left (mul_nonneg (by norm_num) vonMangoldt_nonneg)
    · rename_i h
      rw [add_zero,vonMangoldt_apply_prime (hs t ht).1]
      exact hy'.trans (mul_le_mul_of_nonneg_left (log_le_log hy ((lt_of_not_ge h).le)) (by norm_num))
  rw [sum_const,nsmul_eq_mul,sum_add_distrib,←mul_sum] at hs3
  linarith only [hs1,hs2,hs3,hx0]

/- The triangle gives log(N/(rs)) ≥ log(N)/3 independently of the cutoff. -/
private lemma per_product (hn : threshold ≤ N) (pr : r.Prime) (ps : s.Prime)
    (h0 : 1/3 ≤ 1-size N r-size N s) :
    count N (r*s) ≤
      1.0000000000000000001 * (N:ℝ) / (r*s:ℕ) / ((1-size N r-size N s) * log N) := by
  have hL : 0 < log N := by linarith only [Grid80.tall hn]
  have hN : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by have := above hn; omega)
  have hr0 : 0 < (r:ℝ) := Nat.cast_pos.mpr pr.pos
  have hs0 : 0 < (s:ℝ) := Nat.cast_pos.mpr ps.pos
  have hn0 : 0 < ((r*s:ℕ):ℝ) := Nat.cast_pos.mpr (Nat.mul_pos pr.pos ps.pos)
  have eq : (1-size N r-size N s) * log N = log ((N:ℝ)/(r*s:ℕ)) := by
    rw [log_div hN.ne' hn0.ne',Nat.cast_mul,log_mul hr0.ne' hs0.ne',size,size,
      sub_mul,sub_mul,one_mul,div_mul_cancel₀ _ hL.ne',div_mul_cancel₀ _ hL.ne']
    ring
  have hz : 0 < 1-size N r-size N s := by linarith only [h0]
  have hlog : (1/3:ℝ) * log N ≤ log ((N:ℝ)/(r*s:ℕ)) :=
    (mul_le_mul_of_nonneg_right h0 hL.le).trans_eq eq
  unfold count
  have hlt := Grid80.tall hn
  rw [le_div_iff₀ (mul_pos hz hL),eq,mul_div_assoc]
  apply prime_count
    (by linarith only [hlt,hlog,log_le_sub_one_of_pos (div_pos hN hn0)])
    (by linarith only [hlt,hlog])
  intro i hi
  obtain ⟨hi,hri⟩ := mem_filter.mp hi
  refine ⟨(mem_filter.mp hi).2.1,(le_div_iff₀ hn0).mpr ?_⟩
  rw [mul_comm]
  exact_mod_cast hri

/- The proof of C89N04.strip_mass_low and A88N10.fall with the
   endpoint loss evaluated using Grid80.tall. -/
variable {a b : ℝ}
private def eps : ℝ := 1/10^25
open private Article169.BE13.cut Article169.BE13.cut_mem from Route56.E13
open private Article169.BG06.large from Route57.G06

private theorem strip_mass (hn : threshold ≤ N) (ha : 0.10 ≤ a) (hab : a ≤ b) :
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

private lemma mass (hn : threshold ≤ N) {S : Finset ℕ} (ha : 0.10 ≤ a) (hab : a ≤ b)
    (hs : S ⊆ strip N a b) : ∑ r ∈ S, W N r ≤ b-a+eps :=
  (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => W_nn _ _)).trans (strip_mass hn ha hab)

private lemma fall (hn : threshold ≤ N) (ha : 0.10 ≤ a) (hab : a ≤ b)
    (f F : ℝ → ℝ) (h0 : 0 ≤ f b)
    (ht : ∀ u v, a ≤ u → u ≤ v → v ≤ b →
      f v ≤ f u ∧ (v-u)*f v ≤ F v-F u) :
    (∑ r ∈ strip N a b, W N r * f (size N r)) ≤ F b-F a+eps*f a := by
  suffices ∀ S : Finset ℕ, ∀ l, a ≤ l → l ≤ b → S ⊆ strip N a l →
      (∑ r ∈ S, W N r * f (size N r)) + (l-a+eps-∑ r ∈ S, W N r)*f l ≤ F l-F a+eps*f a by
    exact (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr (mass hn ha hab (Subset.refl _))) h0)).trans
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
    have hd := mul_nonneg (sub_nonneg.mpr (mass hn ha hlp sub)) (sub_nonneg.mpr hh.1)
    rw [← add_sum_erase S (W N) hp] at hd ⊢
    rw [← add_sum_erase S (fun r => W N r * f (size N r)) hp]
    linarith only [hd,hi,hh.2]

/- Write h = 1/3-x, z = (1-x)/2-y. The deficit of the denominator
   from 1/27 is d = h²(1+h)/4 + x z². This keeps the full dependence on
   both variables, including the mixed terms, throughout the integration. -/
private def A (x : ℝ) := (1/3-x)^2 * (1 + (1/3-x)) / 4
private def P (d : ℝ) := 27 + 729*d + 19683*d^2 + 533100*d^3
private def K (x z : ℝ) := P (A x + x*z^2)

variable {x y u v : ℝ}

private lemma A_nonneg (hb : x ≤ 1/3) : 0 ≤ A x := by
  have h := sub_nonneg.mpr hb
  unfold A
  positivity

private lemma deficit (ha : 371/1149 ≤ x) (hb : x ≤ 1/3)
    (hl : x ≤ y) (hu : y ≤ top x) :
    A x + x*(top x-y)^2 ≤ 0.00011 := by
  have h : 0 ≤ 1/3-x := sub_nonneg.mpr hb
  have hh : 1/3-x ≤ 0.01045 := by linarith only [ha]
  have hq := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (sub_nonneg.mpr hu) (sub_le_sub_left hl (top x)) 2)
    (show 0 ≤ x by linarith only [ha])
  unfold A top at *
  linarith only [hq,pow_le_pow_left₀ h hh 2,pow_nonneg h 3]

private lemma P_mono (hu : 0 ≤ u) (huv : u ≤ v) : P u ≤ P v := by
  unfold P
  linarith only [huv,pow_le_pow_left₀ hu huv 2,pow_le_pow_left₀ hu huv 3]

private lemma reciprocal (hu : 0 ≤ u) (hv : u ≤ 0.00011) :
    1 / (1/27-u) ≤ P u := by
  rw [div_le_iff₀ (by linarith only [hv] : 0 < 1/27-u),P]
  have h : 0 ≤ 533100*(1/27-u)-19683 := by linarith only [hv]
  linarith only [mul_nonneg h (pow_nonneg hu 3)]

private lemma kernel_bound (ha : 371/1149 ≤ x) (hb : x ≤ 1/3)
    (hl : x ≤ y) (hu : y ≤ top x) :
    1 / (x*y*(1-x-y)) ≤ K x (top x-y) := by
  have hx : 0 ≤ x := by linarith only [ha]
  have he : x*y*(1-x-y) = 1/27-(A x + x*(top x-y)^2) := by unfold A top; ring
  rw [he]
  exact reciprocal (add_nonneg (A_nonneg hb) (mul_nonneg hx (sq_nonneg _)))
    (deficit ha hb hl hu)

/- An increasing integrand gives an upper estimate after reversing the
   coordinate. Supply both inequalities required by A88N10.fall. -/
private lemma step (f F : ℝ → ℝ) (hd : ∀ t, HasDerivAt F (f t) t)
    (huv : u ≤ v) (hm : ∀ t, u ≤ t → t ≤ v → f u ≤ f t) :
    f u ≤ f v ∧ (v-u)*f u ≤ F v-F u := by
  refine ⟨hm v huv le_rfl,?_⟩
  rcases huv.eq_or_lt with rfl|hlt
  · simp
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope F f hlt
    (fun t _ => (hd t).continuousAt.continuousWithinAt) (fun t _ => hd t)
  rw [mul_comm]
  exact (le_div_iff₀ (sub_pos.mpr hlt)).mp ((hm _ ht.1.le ht.2.le).trans_eq he)

/- Primitive in the inner variable z. -/
private def G (x z : ℝ) :=
  P (A x) * z +
  (729 + 39366*A x + 1599300*(A x)^2)*x * z^3 / 3 +
  (19683 + 1599300*A x)*x^2 * z^5 / 5 +
  533100*x^3 * z^7 / 7

private lemma G_deriv (x z : ℝ) : HasDerivAt (G x) (K x z) z := by
  have h1 := (hasDerivAt_id' z).const_mul (P (A x))
  have h3 := ((hasDerivAt_pow 3 z).const_mul ((729 + 39366*A x + 1599300*(A x)^2)*x)).div_const 3
  have h5 := ((hasDerivAt_pow 5 z).const_mul ((19683 + 1599300*A x)*x^2)).div_const 5
  have h7 := ((hasDerivAt_pow 7 z).const_mul (533100*x^3)).div_const 7
  refine (((h1.add h3).add h5).add h7).congr_deriv ?_
  unfold K P
  norm_num
  ring

private lemma inner_step (ha : 371/1149 ≤ x) (hb : x ≤ 1/3)
    (huv : u ≤ v) (hv : v ≤ top x) :
    K x (top x-v) ≤ K x (top x-u) ∧
    (v-u)*K x (top x-v) ≤ -G x (top x-v) - -G x (top x-u) := by
  have hx : 0 ≤ x := by linarith only [ha]
  have h := step (K x) (G x) (G_deriv x) (sub_le_sub_left huv (top x)) (by
    intro t ht _
    exact P_mono (add_nonneg (A_nonneg hb) (mul_nonneg hx (sq_nonneg _)))
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (sub_nonneg.mpr hv) ht 2) hx)))
  exact ⟨h.1,by linarith only [h.2]⟩


/- Outer polynomial and its primitive in h = 1/3-x. Adjacent powers
   are grouped in pairs so that monotonicity is checked term by term. -/
private def R (h : ℝ) :=
  28*eps + 40.5*h + (546.75*h^3 - 546.75*h^4) +
  (8857.35*h^5 - 23619.6*h^6) +
  ((20667.15+533100*87/280)*h^7 - (533100*81/56)*h^8) +
  ((533100*711/280)*h^9 - (533100*417/280)*h^10)

private def F (h : ℝ) :=
  28*eps*h + 40.5*h^2/2 + (546.75*h^4/4 - 546.75*h^5/5) +
  (8857.35*h^6/6 - 23619.6*h^7/7) +
  ((20667.15+533100*87/280)*h^8/8 - (533100*81/56)*h^9/9) +
  ((533100*711/280)*h^10/10 - (533100*417/280)*h^11/11)

private lemma row_identity (x : ℝ) :
    G x (top x-x) + 28*eps = R (1/3-x) := by
  unfold R G P A top
  ring

private lemma inner (hn : threshold ≤ N) (ha : 371/1149 ≤ x) (hb : x ≤ 1/3) :
    (∑ s ∈ strip N x (top x), W N s * K x (top x-size N s)) ≤ R (1/3-x) := by
  have ht : x ≤ top x := by unfold top; linarith only [hb]
  have hx : 0 ≤ x := by linarith only [ha]
  have hA := A_nonneg hb
  have h := fall hn (by linarith only [ha] : 0.10 ≤ x) ht
    (fun y => K x (top x-y)) (fun y => -G x (top x-y))
    (by unfold K P; positivity) (fun _ _ _ huv hv => inner_step ha hb huv hv)
  have hK : K x (top x-x) ≤ 28 :=
    (P_mono (add_nonneg hA (mul_nonneg hx (sq_nonneg _)))
      (deficit ha hb le_rfl ht)).trans (by norm_num [P])
  refine h.trans ?_
  rw [sub_self,show G x 0 = 0 by simp [G],← row_identity]
  linarith only [mul_le_mul_of_nonneg_left hK (show 0 ≤ eps by norm_num [eps])]

private lemma F_deriv (t : ℝ) : HasDerivAt F (R t) t := by
  have h1 := (hasDerivAt_id' t).const_mul (28*eps)
  have h2 := ((hasDerivAt_pow 2 t).const_mul 40.5).div_const 2
  have h4 := ((hasDerivAt_pow 4 t).const_mul 546.75).div_const 4
  have h5 := ((hasDerivAt_pow 5 t).const_mul 546.75).div_const 5
  have h6 := ((hasDerivAt_pow 6 t).const_mul 8857.35).div_const 6
  have h7 := ((hasDerivAt_pow 7 t).const_mul 23619.6).div_const 7
  have h8 := ((hasDerivAt_pow 8 t).const_mul (20667.15+533100*87/280)).div_const 8
  have h9 := ((hasDerivAt_pow 9 t).const_mul (533100*81/56)).div_const 9
  have h10 := ((hasDerivAt_pow 10 t).const_mul (533100*711/280)).div_const 10
  have h11 := ((hasDerivAt_pow 11 t).const_mul (533100*417/280)).div_const 11
  refine (((((h1.add h2).add (h4.sub h5)).add (h6.sub h7)).add
    (h8.sub h9)).add (h10.sub h11)).congr_deriv ?_
  unfold R
  norm_num
  ring

private lemma pair_mono (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 0.011)
    (a b : ℝ) (n : ℕ) (hb : 0 ≤ b) (hc : 0.022*b ≤ a) :
    a*u^(n+1)-b*u^(n+2) ≤ a*v^(n+1)-b*v^(n+2) := by
  have h := pow_le_pow_left₀ hu huv (n+1)
  have hd : (v-u)*u^n ≤ v^(n+1)-u^(n+1) := by
    rw [pow_succ,pow_succ]
    linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu huv n) (hu.trans huv)]
  have hq : v^(n+2)-u^(n+2) ≤ 0.022*(v^(n+1)-u^(n+1)) := by
    have he : u^(n+1)*(v-u) ≤ u*(v^(n+1)-u^(n+1)) := by
      calc
        _ = u*((v-u)*u^n) := by rw [pow_succ]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hd hu
    rw [pow_succ v (n+1),pow_succ u (n+1)]
    linarith only [he,mul_le_mul_of_nonneg_right
      (show v+u ≤ 0.022 by linarith only [huv,hv]) (sub_nonneg.mpr h)]
  linarith only [mul_le_mul_of_nonneg_left hq hb,mul_le_mul_of_nonneg_right hc (sub_nonneg.mpr h)]

private lemma R_mono (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 0.011) :
    R u ≤ R v := by
  unfold R
  exact add_le_add (add_le_add (add_le_add (add_le_add
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left huv (by norm_num)))
    (pair_mono hu huv hv _ _ 2 (by norm_num) (by norm_num)))
    (pair_mono hu huv hv _ _ 4 (by norm_num) (by norm_num)))
    (pair_mono hu huv hv _ _ 6 (by norm_num) (by norm_num)))
    (pair_mono hu huv hv _ _ 8 (by norm_num) (by norm_num))

private lemma integral (hn : threshold ≤ N) :
    (∑ r ∈ strip N (371/1149) (1/3), W N r * R (1/3-size N r)) ≤
      0.00221036906100784 := by
  have h := fall hn (by norm_num : (0.10:ℝ) ≤ 371/1149)
    (by norm_num : (371:ℝ)/1149 ≤ 1/3)
    (fun x => R (1/3-x)) (fun x => -F (1/3-x))
    (by norm_num [R,eps]) (by
      intro u v hu huv hv
      have hh := step R F F_deriv (sub_le_sub_left huv (1/3)) (by
        intro t ht ht'
        exact R_mono (sub_nonneg.mpr hv) ht (by linarith only [hu,ht']))
      exact ⟨hh.1,by linarith only [hh.2]⟩)
  exact h.trans (by norm_num [F,R,eps])

private lemma pointwise (hn : threshold ≤ N) (pr : r.Prime) (ps : s.Prime)
    (ha : 371/1149 ≤ size N r) (hb : size N r ≤ 1/3)
    (hl : size N r ≤ size N s) (hu : size N s ≤ top (size N r)) :
    count N (r*s) ≤ (1.0000000000000000001 * (N:ℝ) / log N) *
      (W N r * (W N s * K (size N r) (top (size N r)-size N s))) := by
  have hx : 0 < size N r := by linarith only [ha]
  have hy : 0 < size N s := hx.trans_le hl
  have he : 1/3 ≤ 1-size N r-size N s := by unfold top at hu; linarith only [hb,hu]
  have hz : 0 < 1-size N r-size N s := by linarith only [he]
  have hL : 0 < log N := by linarith only [Grid80.tall hn]
  have hr : 0 < (r:ℝ) := Nat.cast_pos.mpr pr.pos
  have hs : 0 < (s:ℝ) := Nat.cast_pos.mpr ps.pos
  refine (per_product hn pr ps he).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (kernel_bound ha hb hl hu)
      (W_nn N s)) (W_nn N r)) (by positivity))
  rw [W,W,Nat.cast_mul]
  field_simp

/-- Unconditional volume of the switched core, including the diagonal r = s. -/
theorem region_count (hn : threshold ≤ N) :
    ((A88N05.region (S N) (A88N05.abovePrimes N (371/1149)) N).card : ℝ) ≤
      0.002210369061007841 * (N:ℝ) / Real.log N := by
  have hL : 0 < log N := by linarith only [Grid80.tall hn]
  have hp : 0 ≤ 1.0000000000000000001 * (N:ℝ) / log N := by positivity
  refine (reduction N).trans (le_trans ?_ ((mul_le_mul_of_nonneg_left (integral hn) hp).trans ?_))
  · rw [mul_sum]
    refine sum_le_sum fun r hr => ?_
    obtain ⟨hr,ha,hb⟩ := mem_filter.mp hr
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (inner hn ha hb) (W_nn _ _)) hp)
    rw [mul_sum,mul_sum]
    refine sum_le_sum fun s hs => ?_
    obtain ⟨hs,hl,hu⟩ := mem_filter.mp hs
    exact pointwise hn (mem_filter.mp hr).2 (mem_filter.mp hs).2 ha hb hl hu
  · rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (by
      linarith only [Nat.cast_nonneg (α:=ℝ) N]) hL.le

end Article169.E90N02
#print axioms Article169.E90N02.cover
#print axioms Article169.E90N02.region_count
