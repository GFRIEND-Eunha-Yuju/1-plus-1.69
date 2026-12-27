import Fusion76
import B76N01
import B76N02

/-! Weighted positive triples.  Use the exact marked radius and perform
finite partial summation on each side of the peak.  Sieve the whole
rough pool so payments on the other ranks remain available. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 26000000
open scoped Classical
namespace Article169.A77N01
open Real Finset Filter Sift Base57 Charge55 GoldbachBelowTwo.Sieve
open V04 (size band mem_band)
open BG11 (active)
open private Article169.B76N02.reciprocal Article169.B76N02.width from B76N02
open private Article169.BG11.facts from Route57.G11
open private Article169.BG11.shape Article169.BG11.pool_mem from Route57.G11
open private Article169.B76N01.due_eq Article169.B76N01.above_cut
  Article169.B76N01.distribute Article169.B76N01.minimum from B76N01
attribute [local irreducible] Mertens52.eps
variable {N p q : ℕ} {a b c A B k : ℝ}

private def e : ℝ := 0.499899
private def f (A B x : ℝ) := (A+B*x)/(e-x)
private def prim (A B x : ℝ) :=
  (A/e) * log x - (B+A/e)*log (e-x)
private def w (q : ℕ) : ℝ := 1/((q:ℝ)-1)

private theorem gap (ha : 0 < a) (hab : a ≤ b) (hb : b < e) :
    0 ≤ log (e-a) - log (e-b) - a/(e-a)*(log b-log a) ∧
    log (e-a) - log (e-b) - b/(e-b)*(log b-log a) ≤ 0 := by
  have ha' := sub_pos.mpr (hab.trans_lt hb)
  have hb' := sub_pos.mpr hb
  have hb0 := ha.trans_le hab
  have h1 := log_le_sub_one_of_pos (div_pos hb' ha')
  have h2 := log_le_sub_one_of_pos (div_pos hb0 ha)
  have h3 := log_le_sub_one_of_pos (div_pos ha' hb')
  have h4 := log_le_sub_one_of_pos (div_pos ha hb0)
  rw [log_div hb'.ne' ha'.ne'] at h1
  rw [log_div hb0.ne' ha.ne'] at h2
  rw [log_div ha'.ne' hb'.ne'] at h3
  rw [log_div ha.ne' hb0.ne'] at h4
  constructor
  · have h : a/(e-a)*(b/a-1) = 1-(e-b)/(e-a) := by field_simp; ring
    linarith only [h1,mul_le_mul_of_nonneg_left h2 (div_pos ha ha').le,h]
  · have h : b/(e-b)*(a/b-1) = 1-(e-a)/(e-b) := by field_simp; ring
    linarith only [h3,mul_le_mul_of_nonneg_left h4 (div_pos hb0 hb').le,h]

private theorem mono_id (A B : ℝ) (hab : a ≤ b) (hb : b < e) :
    f A B b - f A B a = (B+A/e)*(e*(b-a)/((e-b)*(e-a))) := by
  have h := sub_pos.mpr (hab.trans_lt hb)
  have h' := sub_pos.mpr hb
  have he : 0 < e := by norm_num [e]
  unfold f
  field_simp
  ring

private theorem slope_id (A B a b x : ℝ) (hx : x < e) :
    prim A B b - prim A B a - f A B x * (log b - log a) =
      (B+A/e)*(log (e-a) - log (e-b) - x/(e-x)*(log b-log a)) := by
  have h := sub_pos.mpr hx
  have he : 0 < e := by norm_num [e]
  unfold prim f
  field_simp
  ring

private theorem tail (hn : threshold ≤ N) (ha : 0.01 ≤ a) (hab : a ≤ b)
    {S : Finset ℕ} (hs : S ⊆ band N a b) :
    ∑ q ∈ S, w q ≤ log b - log a + 1/10^12 := by
  have h : 0 < a := by linarith
  rw [← log_div (h.trans_le hab).ne' h.ne']
  refine le_trans ?_ (Article169.B76N02.reciprocal hn ha hab)
  exact sum_le_sum_of_subset_of_nonneg hs fun q hq _ =>
    div_nonneg zero_le_one (sub_nonneg.mpr (by exact_mod_cast
      (Article169.BG11.facts hq).1.one_le))

private theorem inc (hn : threshold ≤ N) (hsign : 0 ≤ B+A/e)
    (S : Finset ℕ) (ha : 0.01 ≤ a) (hab : a ≤ b) (hb : b < e) (hs : S ⊆ band N a b) :
    (∑ q ∈ S, f A B (size N q) * w q) +
      f A B a * (log b - log a + 1/10^12 - ∑ q ∈ S, w q) ≤
    prim A B b - prim A B a + f A B b * (1/10^12) := by
  have mono {a : ℝ} (x : ℝ) (hx : a ≤ x) (hu : x < e) : f A B a ≤ f A B x := by
    rw [← sub_nonneg,mono_id A B hx hu]
    exact mul_nonneg hsign (div_nonneg (mul_nonneg (by norm_num [e]) (sub_nonneg.mpr hx))
      (mul_nonneg (sub_nonneg.mpr hu.le) (sub_nonneg.mpr (hx.trans hu.le))))
  have slope {a : ℝ} (ha : 0.01 ≤ a) (x : ℝ) (hx : a ≤ x) (hu : x < e) :
      f A B a * (log x - log a) ≤ prim A B x - prim A B a := by
    rw [← sub_nonneg,slope_id A B _ _ _ (hx.trans_lt hu)]
    exact mul_nonneg hsign (gap (by linarith only [ha]) hx hu).1
  induction S using Finset.strongInductionOn generalizing a with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl|hne
    · rw [sum_empty,sum_empty]
      linarith only [mono b hab hb,slope ha b hab hb]
    obtain ⟨p,hp,hmin⟩ := S.exists_min_image (size N) hne
    obtain ⟨_,_,hl,hu⟩ := mem_band.mp (hs hp)
    have ht : S ⊆ band N (size N p) b := by
      intro q hq
      obtain ⟨h1,h2,_,h3⟩ := mem_band.mp (hs hq)
      exact mem_band.mpr ⟨h1,h2,hmin q hq,h3⟩
    have hi := ih (S.erase p) (erase_ssubset hp) (ha.trans hl) hu.le
      ((erase_subset p S).trans ht)
    have ht' := mul_nonneg (sub_nonneg.mpr (mono _ hl (hu.trans hb)))
      (sub_nonneg.mpr (tail hn (ha.trans hl) hu.le ht))
    rw [← add_sum_erase S w hp] at ht' ⊢
    rw [← add_sum_erase S (fun q => f A B (size N q) * w q) hp]
    linarith only [hi,ht',slope ha _ hl (hu.trans hb)]

private theorem dec (hn : threshold ≤ N) (hsign : B+A/e ≤ 0)
    (S : Finset ℕ) (ha : 0.01 ≤ a) (hab : a ≤ b) (hb : b < e) (hs : S ⊆ band N a b) :
    (∑ q ∈ S, f A B (size N q) * w q) +
      f A B b * (log b - log a + 2/10^12 - ∑ q ∈ S, w q) ≤
    prim A B b - prim A B a + f A B a * (2/10^12) := by
  have mono {b : ℝ} (x : ℝ) (hx : x ≤ b) (hu : b < e) : f A B b ≤ f A B x := by
    rw [← sub_nonpos,mono_id A B hx hu]
    exact mul_nonpos_of_nonpos_of_nonneg hsign (div_nonneg (mul_nonneg (by norm_num [e])
      (sub_nonneg.mpr hx)) (mul_nonneg (sub_nonneg.mpr hu.le) (sub_nonneg.mpr (hx.trans hu.le))))
  have slope {b : ℝ} (x : ℝ) (hl : a ≤ x) (hx : x ≤ b) (hu : b < e) :
      f A B b * (log b - log x) ≤ prim A B b - prim A B x := by
    rw [← sub_nonneg,slope_id A B _ _ _ hu]
    exact mul_nonneg_of_nonpos_of_nonpos hsign (gap (by linarith only [ha,hl]) hx hu).2
  induction S using Finset.strongInductionOn generalizing b with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl|hne
    · rw [sum_empty,sum_empty]
      linarith only [mono a hab hb,slope a le_rfl hab hb]
    obtain ⟨p,hp,hmax⟩ := S.exists_max_image (fun q => q) hne
    obtain ⟨_,_,hl,hu⟩ := mem_band.mp (hs hp)
    have ht : S.erase p ⊆ band N a (size N p) := by
      intro q hq
      obtain ⟨hne,hq⟩ := mem_erase.mp hq
      obtain ⟨h1,h2,h3,_⟩ := mem_band.mp (hs hq)
      have hqp : q < p := lt_of_le_of_ne (hmax q hq) hne
      refine mem_band.mpr ⟨h1,h2,h3,?_⟩
      exact div_lt_div_of_pos_right (log_lt_log (by exact_mod_cast (mem_filter.mp h1).2.pos)
        (by exact_mod_cast hqp)) (log_pos (by exact_mod_cast above hn))
    have hi := ih (S.erase p) (erase_ssubset hp) hl (hu.trans hb) ht
    have ht1 : S ⊆ band N a (size N p + 1/10^15) := by
      intro q hq
      obtain ⟨h1,h2,h3,_⟩ := mem_band.mp (hs hq)
      have hqp : q ≤ p := hmax q hq
      refine mem_band.mpr ⟨h1,h2,h3,?_⟩
      have hsz : size N q ≤ size N p := div_le_div_of_nonneg_right
        (log_le_log (by exact_mod_cast (mem_filter.mp h1).2.pos)
          (by exact_mod_cast hqp)) (log_natCast_nonneg _)
      linarith only [hsz]
    have h0 : 0 < size N p := by linarith only [ha,hl]
    have hlog : log (size N p + 1/10^15) - log (size N p) ≤ 1/10^12 := by
      rw [← log_div (by positivity) h0.ne']
      refine (log_le_sub_one_of_pos (by positivity)).trans ?_
      rw [sub_le_iff_le_add,div_le_iff₀ h0]
      linarith only [ha,hl]
    have hsum : ∑ q ∈ S, w q ≤ log (size N p) - log a + 2/10^12 := by
      linarith only [hlog,tail hn ha (by linarith only [hl]) ht1]
    have ht' := mul_nonneg (sub_nonneg.mpr (mono _ hu.le hb)) (sub_nonneg.mpr hsum)
    rw [← add_sum_erase S w hp] at ht' ⊢
    rw [← add_sum_erase S (fun q => f A B (size N q) * w q) hp]
    linarith only [hi,ht',slope _ hl hu.le hb]

private def integral (N : ℕ) (A B a b : ℝ) := ∑ q ∈ band N a b, f A B (size N q) * w q

private theorem integrate (hn : threshold ≤ N) (ha : 0.01 ≤ a) (hab : a ≤ b) (hb : b < e)
    (hl : 0 ≤ f A B a) (hh : 0 ≤ f A B b) (h1 : f A B a ≤ 1) (h2 : f A B b ≤ 1) :
    integral N A B a b ≤ A/e * log (b/a) + (B+A/e)*log ((e-a)/(e-b)) + 2/10^12 := by
  have h := sub_nonneg.mpr (tail hn ha hab (Subset.refl (band N a b)))
  have h0 : 0 < a := by linarith
  rw [log_div (h0.trans_le hab).ne' h0.ne',log_div (sub_pos.mpr (hab.trans_lt hb)).ne'
    (sub_pos.mpr hb).ne']
  rw [show A/e * (log b - log a) + (B+A/e)*(log (e-a)-log (e-b)) =
    prim A B b - prim A B a by unfold prim; ring]
  unfold integral
  rcases le_total 0 (B+A/e) with hs|hs
  · linarith only [inc hn hs _ ha hab hb (Subset.refl _),mul_nonneg hl h,h2]
  · have ht : 0 ≤ log b - log a + 2/10^12 - ∑ q ∈ band N a b, w q := by linarith only [h]
    linarith only [dec hn hs _ ha hab hb (Subset.refl _),mul_nonneg hh ht,h1]

private def radius (N q : ℕ) := (N:ℝ) ^ (e - size N q)
/-- Positive triples, both prime-pair sectors, and higher ranks all
share the same sifted progression. Count each row once. -/
def roughPool (N : ℕ) := (Sift.pool N).filter fun p =>
  ∀ q ∈ (N-p).primeFactors, 0.1165 < size N q

private def hits (N q : ℕ) := ∑ p ∈ roughPool N, if q ∣ N-p then (1:ℝ) else 0

private theorem pool (hp : p ∈ roughPool N) : p ∈ Sift.pool N :=
  (mem_filter.mp hp).1

private theorem count_mark (hc : c ≤ 0.1165) (q : ℕ) :
    hits N q ≤ V04.restricted N c (fun _ => 1) q := by
  rw [← V04.sift_mark,expand _ _ _ (is_prime _ _)]
  have hs : roughPool N ⊆ Sift.pool N := fun _ hp => pool hp
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs ?_)
  · refine sum_le_sum fun p hp => ?_
    have h : ∀ r ∈ small N c, ¬ r ∣ N-p := by
      intro r hr hd
      have hm := (mem_filter.mp (pool hp)).2.1
      have hq := Nat.mem_primeFactors.mpr ⟨is_prime _ _ _ hr,hd,(zero_lt_one.trans hm).ne'⟩
      exact ((mem_filter.mp hp).2 r hq).not_ge
        ((mem_filter.mp hr).2.1.le.trans hc)
    rw [indicator,ite_eq_left h,one_mul]
    exact le_rfl
  · intro p _ _
    unfold indicator V04.mark
    split_ifs <;> norm_num

private theorem scalar (hn : threshold ≤ N) (he : Even N)
    (hc : 0.01 ≤ c) (hca : c ≤ 0.1165) (pr : q.Prime)
    (hl : c ≤ e-size N q) (hu : e-size N q ≤ 3*c) :
    Ideal53.price true N q c (radius N q) (T09.X N) ≤
      (4.000506/(e-size N q) * H N) * w q := by
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have h0 : 0 < c := by linarith
  have hp := h0.trans_le hl
  have hlog := log_pos hN
  have hcn : 0 < CN N := by linarith only [Sector.cn N]
  have hs : log (Kernel53.level N c (radius N q)) / log (Core53.z N c) =
      (e-size N q)/c := by
    rw [Kernel53.level,Core53.z,radius,max_eq_right (rpow_le_rpow_of_exponent_le hN.le hl),
      log_rpow (zero_lt_one.trans hN),log_rpow (zero_lt_one.trans hN)]
    field_simp
  have hf : Kernel53.factor true N c (radius N q) ≤ 3.562591*c/(e-size N q) := by
    simp only [Kernel53.factor,ite_true,hs]
    rw [buchstabF_on_zero_three _ (div_pos hp h0) ((div_le_iff₀ h0).mpr hu),div_div_eq_mul_div]
    refine (add_le_add (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right BD07.constant_upper h0.le) hp.le) Positive54.eps_small).trans ?_
    rw [div_add',div_le_div_iff_of_pos_right] <;> first | positivity | linarith only [hu,h0]
  have hd := (le_div_iff₀ hlog).mpr (BD10.density_upper hn he hc (by linarith))
  have hd0 := (positive_density he c).le
  rw [Ideal53.price,Nat.totient_prime pr,Nat.cast_sub pr.one_le,Nat.cast_one,div_mul_eq_mul_div,w,mul_one_div]
  refine div_le_div_of_nonneg_right ?_ (sub_nonneg.mpr (by exact_mod_cast pr.one_le))
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hf hd0)
    (BL01.mass_nonneg N)).trans ?_
  refine (mul_le_mul (BL01.mass_le hn) (mul_le_mul_of_nonneg_right hd (by positivity))
    (mul_nonneg hd0 (by positivity)) (by positivity)).trans ?_
  rw [show 1.000001 * N / log N * (1.12291902 / c * CN N / log N *
      (3.562591*c/(e-size N q))) =
    (1.000001 * 1.12291902 * 3.562591)/(e-size N q) * H N by unfold H; field_simp]
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by norm_num) hp.le)
    (P13.hpos (above hn)).le

open B76N01 (ticket paid rest)
private def charge (N : ℕ) (k a b : ℝ) :=
  ∑ q ∈ band N a b, ticket k (size N q) * hits N q
private def price (N : ℕ) (k a b : ℝ) :=
  ∑ q ∈ band N a b, ticket k (size N q)/(e-size N q) * w q

private theorem split_sum (N : ℕ) (g : ℕ → ℝ) (hab : a ≤ b) (hbc : b ≤ c) :
    ∑ q ∈ band N a c, g q = (∑ q ∈ band N a b, g q) + ∑ q ∈ band N b c, g q := by
  rw [← sum_filter_add_sum_filter_not _ (fun q => size N q < b)]
  congr 1
  · refine sum_congr ?_ fun _ _ => rfl
    ext q
    simp only [mem_filter,mem_band]
    exact ⟨fun h => ⟨h.1.1,h.1.2.1,h.1.2.2.1,h.2⟩,
      fun h => ⟨⟨h.1,h.2.1,h.2.2.1,h.2.2.2.trans_le hbc⟩,h.2.2.2⟩⟩
  · refine sum_congr ?_ fun _ _ => rfl
    ext q
    simp only [mem_filter,mem_band,not_lt]
    exact ⟨fun h => ⟨h.1.1,h.1.2.1,h.2,h.1.2.2.2⟩,
      fun h => ⟨⟨h.1,h.2.1,hab.trans h.2.2.1,h.2.2.2⟩,h.2.2.1⟩⟩

private theorem charge_split (N : ℕ) (k : ℝ) (hab : a ≤ b) (hbc : b ≤ c) :
    charge N k a c = charge N k a b + charge N k b c := split_sum N _ hab hbc
private theorem price_split (N : ℕ) (k : ℝ) (hab : a ≤ b) (hbc : b ≤ c) :
    price N k a c = price N k a b + price N k b c := split_sum N _ hab hbc

private theorem panel (hn : threshold ≤ N) (he : Even N)
    {M E : ℝ} (hc : 0.01 ≤ c) (hca : c ≤ 0.1165) (hle : c ≤ a)
    (hl : c ≤ e-b) (hu : e-a ≤ 3*c)
    (hm : 0 ≤ M) (hw : ∀ x : ℝ, a ≤ x → x < b → ticket k x ≤ M)
    (he0 : 0 ≤ E) (he1 : 3 ≤ E ∨ (c = 0.1165 ∧ 0.000001 ≤ E)) :
    charge N k a b ≤ 4.000506 * H N * price N k a b + M * ((1+E)*totalErr N) := by
  have hc0 : 0 < c := by linarith only [hc]
  have err := A76N02.Triangle.shared_error_at hn hc0 he0 (band N a b) (radius N)
    (fun q _ => by
      rcases he1 with h|⟨rfl,h⟩
      · exact (Ux06.beta_abs hn hc0 true _).trans (by linarith only [h])
      · refine (BL04.beta_small hn he (by norm_num [ordinary] : ordinary ≤ 0.1165) _).trans ?_
        have hpow : (10:ℝ)^7 ≤ 10^10001 := pow_le_pow_right₀ (by norm_num) (by decide)
        exact (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hpow).trans
          (by linarith only [h]))
    (fun q hq => by
      obtain ⟨pr,cp,hq',_⟩ := Article169.BG11.facts hq
      exact ⟨pr.pos,cp,V04.coprime_small pr (hle.trans hq')⟩)
    (fun q hq => by
      obtain ⟨pr,_,_,hx⟩ := Article169.BG11.facts hq
      have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
      have h0 := zero_lt_one.trans hN
      have hd : (N:ℝ)^size N q = q := by
        rw [size,rpow_def_of_pos h0,mul_div_cancel₀ _ (log_pos hN).ne',
          exp_log (by exact_mod_cast pr.pos)]
      rw [Kernel53.level,Core53.z,radius,max_eq_right (rpow_le_rpow_of_exponent_le hN.le
        (show c ≤ e-size N q by linarith only [hl,hx]))]
      calc
        _ = (N:ℝ)^size N q * (N:ℝ)^(e-size N q) := by rw [hd]
        _ ≤ _ := by rw [← rpow_add h0,add_sub_cancel]; exact le_rfl)
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left err hm))
  unfold price charge
  rw [mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun q hq => ?_
  obtain ⟨pr,_,l,u⟩ := Article169.BG11.facts hq
  have h := (count_mark (N:=N) hca q).trans ((Test53.tests hn he hc0 q (radius N q)).2.trans
    (sub_le_iff_le_add'.mp (le_abs_self
      (Kernel53.test true N q c (radius N q) (Kernel53.realAP N) -
        Ideal53.price true N q c (radius N q) (T09.X N)))))
  have ht : 0 ≤ ticket k (size N q) := le_max_left _ _
  refine (mul_le_mul_of_nonneg_left h ht).trans ?_
  rw [mul_add]
  refine add_le_add ?_ (mul_le_mul_of_nonneg_right (hw _ l u) (abs_nonneg _))
  refine (mul_le_mul_of_nonneg_left (scalar hn he hc hca pr (by linarith only [hl,u])
    (by linarith only [hu,l])) ht).trans_eq ?_
  ring

private theorem price_line (hn : threshold ≤ N) (ha : 0.01 ≤ a) (hab : a ≤ b) (hb : b < e)
    (h : ∀ x : ℝ, a ≤ x → x < b → ticket k x = A+B*x)
    (hl : 0 ≤ f A B a) (hh : 0 ≤ f A B b) (h1 : f A B a ≤ 1) (h2 : f A B b ≤ 1) :
    price N k a b ≤ A/e * log (b/a) + (B+A/e)*log ((e-a)/(e-b)) + 2/10^12 := by
  refine le_trans (le_of_eq ?_) (integrate hn ha hab hb hl hh h1 h2)
  refine sum_congr rfl fun q hq => ?_
  obtain ⟨_,_,l,u⟩ := Article169.BG11.facts hq
  rw [h _ l u]; rfl


private theorem log_up {x z : ℝ} (hx : 0 < x) (hz : 0 ≤ z)
    (h : x ≤ ∑ i ∈ range 12, z ^ i / ↑i.factorial) : log x ≤ z :=
  (log_le_iff_le_exp hx).mpr (h.trans (Real.sum_le_exp_of_nonneg hz 12))

private theorem log_down {x z : ℝ} (hx : 0 < x) (hz : 0 ≤ z/2) (hz' : z/2 ≤ 1)
    (h : ((∑ i ∈ range 12, (z/2)^i / ↑i.factorial) +
      (z/2)^12 * (↑(12:ℕ) + 1) / (↑(12:ℕ).factorial * ↑(12:ℕ)))^2 ≤ x) : z ≤ log x := by
  rw [le_log_iff_exp_le hx,show z = (2:ℕ)*(z/2) by push_cast; ring,exp_nat_mul]
  exact (pow_le_pow_left₀ (exp_pos _).le (Real.exp_bound' hz hz'
    (by decide : 0 < 12)) 2).trans h

def lo : ℝ := (0.2945-(0.178+0.459)/3)/(1-0.459)
private def stop (k : ℝ) := ((0.178+k)/3)/k

private theorem wholeLeft (hn : threshold ≤ N) :
    price N 0.459 lo 0.2945 ≤ 0.0897582345 := by
  have hp := price_line (k:=0.459) (A:=((0.178+0.459)/3-0.2945)) (B:=(1-0.459)) (a:=lo) (b:=0.2945) hn
    (by norm_num [lo]) (by norm_num [lo,stop]) (by norm_num [e,stop]) (by
      intro x hx hy
      unfold ticket y
      rw [max_eq_right (by linarith only [hy] : (0:ℝ) ≤ 0.2945-x)]
      unfold lo at hx
      exact max_eq_right (by linarith only [hx,hy]) |>.trans (by ring))
    (by norm_num [f,e,lo]) (by norm_num [f,e,stop])
    (by norm_num [f,e,lo]) (by norm_num [f,e,stop])
  have h0 : 0.6621932980 ≤ log (0.2945/lo) := by
    apply log_down <;> norm_num [lo,stop,e,sum_range_succ,Nat.factorial]
  have h1 : log ((e-lo)/(e-0.2945)) ≤ 0.5273048425 := by
    apply log_up <;> norm_num [lo,stop,e,sum_range_succ,Nat.factorial]
  unfold e at hp h1
  linarith only [hp,h0,h1]

private theorem wholeRight (hn : threshold ≤ N) :
    price N 0.459 0.2945 (stop 0.459) ≤ 0.1333854354 := by
  have hp := price_line (k:=0.459) (A:=((0.178+0.459)/3)) (B:=(-0.459)) (a:=0.2945) (b:=(stop 0.459)) hn
    (by norm_num [lo]) (by norm_num [lo,stop]) (by norm_num [e,stop]) (by
      intro x hx hy
      unfold ticket y
      rw [max_eq_left (by linarith only [hx] : (0.2945:ℝ)-x ≤ 0)]
      unfold stop at hy
      exact max_eq_right (by linarith only [hx,hy]) |>.trans (by ring))
    (by norm_num [f,e,lo]) (by norm_num [f,e,stop])
    (by norm_num [f,e,lo]) (by norm_num [f,e,stop])
  have h0 : log ((stop 0.459)/0.2945) ≤ 0.4515834329 := by
    apply log_up <;> norm_num [lo,stop,e,sum_range_succ,Nat.factorial]
  have h1 : 1.7059840181 ≤ log ((e-0.2945)/(e-(stop 0.459))) := by
    apply log_down <;> norm_num [lo,stop,e,sum_range_succ,Nat.factorial]
  unfold e at hp h1
  linarith only [hp,h0,h1]

private theorem upperLeft (hn : threshold ≤ N) :
    price N 1.233 0.28 0.2945 ≤ 0.0258585946 := by
  have hp := price_line (k:=1.233) (A:=((0.178+1.233)/3-0.2945)) (B:=(1-1.233)) (a:=0.28) (b:=0.2945) hn
    (by norm_num [lo]) (by norm_num [lo,stop]) (by norm_num [e,stop]) (by
      intro x hx hy
      unfold ticket y
      rw [max_eq_right (by linarith only [hy] : (0:ℝ) ≤ 0.2945-x)]
      exact max_eq_right (by linarith only [hx,hy]) |>.trans (by ring))
    (by norm_num [f,e,lo]) (by norm_num [f,e,stop])
    (by norm_num [f,e,lo]) (by norm_num [f,e,stop])
  have h0 : log (0.2945/0.28) ≤ 0.0504894001 := by
    apply log_up <;> norm_num [lo,stop,e,sum_range_succ,Nat.factorial]
  have h1 : log ((e-0.28)/(e-0.2945)) ≤ 0.0682139212 := by
    apply log_up <;> norm_num [lo,stop,e,sum_range_succ,Nat.factorial]
  unfold e at hp h1
  linarith only [hp,h0,h1]

private theorem upperRight (hn : threshold ≤ N) :
    price N 1.233 0.2945 (stop 1.233) ≤ 0.0825836897 := by
  have hp := price_line (k:=1.233) (A:=((0.178+1.233)/3)) (B:=(-1.233)) (a:=0.2945) (b:=(stop 1.233)) hn
    (by norm_num [lo]) (by norm_num [lo,stop]) (by norm_num [e,stop]) (by
      intro x hx hy
      unfold ticket y
      rw [max_eq_left (by linarith only [hx] : (0.2945:ℝ)-x ≤ 0)]
      unfold stop at hy
      exact max_eq_right (by linarith only [hx,hy]) |>.trans (by ring))
    (by norm_num [f,e,lo]) (by norm_num [f,e,stop])
    (by norm_num [f,e,lo]) (by norm_num [f,e,stop])
  have h0 : log ((stop 1.233)/0.2945) ≤ 0.2587124361 := by
    apply log_up <;> norm_num [lo,stop,e,sum_range_succ,Nat.factorial]
  have h1 : 0.5505094861 ≤ log ((e-0.2945)/(e-(stop 1.233))) := by
    apply log_down <;> norm_num [lo,stop,e,sum_range_succ,Nat.factorial]
  unfold e at hp h1
  linarith only [hp,h0,h1]

private theorem peakRight (hn : threshold ≤ N) :
    price N (178/107) 0.2945 (stop (178/107)) ≤ 0.0806729002 := by
  have hp := price_line (k:=(178/107)) (A:=((0.178+(178/107))/3)) (B:=(-(178/107))) (a:=0.2945) (b:=(stop (178/107))) hn
    (by norm_num [lo]) (by norm_num [lo,stop]) (by norm_num [e,stop]) (by
      intro x hx hy
      unfold ticket y
      rw [max_eq_left (by linarith only [hx] : (0.2945:ℝ)-x ≤ 0)]
      unfold stop at hy
      exact max_eq_right (by linarith only [hx,hy]) |>.trans (by ring))
    (by norm_num [f,e,lo]) (by norm_num [f,e,stop])
    (by norm_num [f,e,lo]) (by norm_num [f,e,stop])
  have h0 : log ((stop (178/107))/0.2945) ≤ 0.2255176411 := by
    apply log_up <;> norm_num [lo,stop,e,sum_range_succ,Nat.factorial]
  have h1 : 0.4505283953 ≤ log ((e-0.2945)/(e-(stop (178/107)))) := by
    apply log_down <;> norm_num [lo,stop,e,sum_range_succ,Nat.factorial]
  unfold e at hp h1
  linarith only [hp,h0,h1]

private theorem tipRight (hn : threshold ≤ N) :
    price N 4.55 0.32 (stop 4.55) ≤ 0.0281559101 := by
  have hp := price_line (k:=4.55) (A:=((0.178+4.55)/3)) (B:=(-4.55)) (a:=0.32) (b:=(stop 4.55)) hn
    (by norm_num [lo]) (by norm_num [lo,stop]) (by norm_num [e,stop]) (by
      intro x hx hy
      unfold ticket y
      rw [max_eq_left (by linarith only [hx] : (0.2945:ℝ)-x ≤ 0)]
      unfold stop at hy
      exact max_eq_right (by linarith only [hx,hy]) |>.trans (by ring))
    (by norm_num [f,e,lo]) (by norm_num [f,e,stop])
    (by norm_num [f,e,lo]) (by norm_num [f,e,stop])
  have h0 : log ((stop 4.55)/0.32) ≤ 0.0791970418 := by
    apply log_up <;> norm_num [lo,stop,e,sum_range_succ,Nat.factorial]
  have h1 : 0.1585297283 ≤ log ((e-0.32)/(e-(stop 4.55))) := by
    apply log_down <;> norm_num [lo,stop,e,sum_range_succ,Nat.factorial]
  unfold e at hp h1
  linarith only [hp,h0,h1]

private theorem projection (N : ℕ) (a : ℝ) (hk : 0 < k) :
    (∑ p ∈ roughPool N, paid N p a k) ≤ charge N k a (stop k) := by
  unfold charge hits
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun p hp => ?_
  simp only [mul_ite,mul_one,mul_zero,← sum_filter]
  let T := (N-p).primeFactors.filter fun q => a ≤ size N q ∧ size N q < stop k
  have sub : T ⊆ (band N a (stop k)).filter fun q => q ∣ N-p := by
    intro q hq
    obtain ⟨hq,h1,h2⟩ := mem_filter.mp hq
    obtain ⟨pr,hd,_⟩ := Nat.mem_primeFactors.mp hq
    have hv := pool hp
    have hm := mem_filter.mp hv
    have hpr := (mem_filter.mp hm.1).2
    have hlt := mem_range.mp (mem_filter.mp hm.1).1
    exact mem_filter.mpr ⟨mem_band.mpr ⟨mem_filter.mpr
      ⟨mem_range.mpr ((Nat.le_of_dvd (zero_lt_one.trans hm.2.1) hd).trans_lt
        (Nat.sub_lt (hpr.pos.trans hlt) hpr.pos)),pr⟩,F11.not_dvd_of_hit hv pr hd,h1,h2⟩,hd⟩
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => le_max_left _ _)
  unfold T paid
  rw [sum_filter]
  refine sum_le_sum fun q _ => ?_
  by_cases ht : a ≤ size N q
  · rw [ite_eq_left ht]
    split
    · exact le_rfl
    · rename_i h
      have hl := (div_le_iff₀ hk).mp (show stop k ≤ size N q from
        le_of_not_gt fun hh => h ⟨ht,hh⟩)
      exact max_le le_rfl (by linarith only [hl,le_max_left (0:ℝ) (y-size N q)])
  · simp [ht]

private theorem all_marks (hn : threshold ≤ N) (he : Even N) :
    (∑ p ∈ roughPool N, paid N p lo 0.459) ≤ 0.8926876 * H N + 0.2281 * totalErr N := by
  have ha := panel (a:=lo) (b:=0.383) (k:=0.459) (c:=0.1165) (M:=0.077158) (E:=0.000001) hn he
    (by norm_num) (by norm_num) (by norm_num [lo]) (by norm_num [e]) (by norm_num [lo,e])
    (by norm_num) (by
      intro x _ _
      unfold ticket y
      refine max_le (by norm_num) ?_
      linarith only [le_max_left (0:ℝ) (0.2945-x),le_max_right (0:ℝ) (0.2945-x)])
    (by norm_num) (Or.inr ⟨rfl,le_rfl⟩)
  have hb := panel (a:=0.383) (b:=0.46) (k:=0.459) (c:=0.039) (M:=0.036537) (E:=3) hn he
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [e]) (by norm_num [e])
    (by norm_num) (by
      intro x hx _
      exact max_le (by norm_num) (by linarith only [hx,le_max_left (0:ℝ) (y-x)]))
    (by norm_num) (Or.inl le_rfl)
  have hc := panel (a:=0.46) (b:=stop 0.459) (k:=0.459) (c:=0.035) (M:=0.001194) (E:=3) hn he
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [e,stop]) (by norm_num [e])
    (by norm_num) (by
      intro x hx _
      exact max_le (by norm_num) (by linarith only [hx,le_max_left (0:ℝ) (y-x)]))
    (by norm_num) (Or.inl le_rfl)
  have hi : price N 0.459 lo (stop 0.459) ≤ 0.2231436699 := by
    rw [price_split N _ (by norm_num [lo] : lo ≤ 0.2945) (by norm_num [stop])]
    linarith only [wholeLeft hn,wholeRight hn]
  have l : lo ≤ 0.383 := by norm_num [lo]
  have r : 0.46 ≤ stop 0.459 := by norm_num [stop]
  have m : (0.383:ℝ) ≤ 0.46 := by norm_num
  rw [price_split N _ (l.trans m) r,price_split N _ l m] at hi
  refine (projection N lo (by norm_num : (0:ℝ) < 0.459)).trans ?_
  rw [charge_split N _ (l.trans m) r,charge_split N _ l m]
  have hp := (P13.hpos (above hn)).le
  linarith only [ha,hb,hc,hp,Band55.total_nonneg N,mul_le_mul_of_nonneg_left hi hp]

private theorem upper_marks (hn : threshold ≤ N) (he : Even N) :
    (∑ p ∈ roughPool N, paid N p 0.28 1.233) ≤ 0.43382401 * H N + 0.110594 * totalErr N := by
  have h := panel (a:=0.28) (b:=stop 1.233) (k:=1.233) (c:=0.1165) (M:=0.1105934)
    (E:=0.000001) hn he (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [e,stop]) (by norm_num [e]) (by norm_num) (by
      intro x hx _
      unfold ticket y
      exact max_le (by norm_num) (by linarith only [hx,le_max_right (0:ℝ) (0.2945-x)]))
    (by norm_num) (Or.inr ⟨rfl,le_rfl⟩)
  rw [price_split N _ (by norm_num : (0.28:ℝ) ≤ 0.2945) (by norm_num [stop])] at h
  refine (projection N _ (by norm_num : (0:ℝ) < 1.233)).trans ?_
  have hp := (P13.hpos (above hn)).le
  linarith only [h,hp,Band55.total_nonneg N,mul_le_mul_of_nonneg_left (upperLeft hn) hp,
    mul_le_mul_of_nonneg_left (upperRight hn) hp]

private theorem peak_marks (hn : threshold ≤ N) (he : Even N) :
    (∑ p ∈ roughPool N, paid N p 0.2945 (178/107)) ≤ 0.32273243 * H N + 0.123935 * totalErr N := by
  have h := panel (a:=0.2945) (b:=stop (178/107)) (k:=(178/107)) (c:=0.1165) (M:=0.12393458)
    (E:=0.000001) hn he (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [e,stop]) (by norm_num [e]) (by norm_num) (by
      intro x hx _
      exact max_le (by norm_num) (by linarith only [hx,le_max_left (0:ℝ) (y-x)]))
    (by norm_num) (Or.inr ⟨rfl,le_rfl⟩)
  refine (projection N _ (by norm_num : (0:ℝ) < (178/107))).trans ?_
  have hp := (P13.hpos (above hn)).le
  linarith only [h,hp,Band55.total_nonneg N,mul_le_mul_of_nonneg_left (peakRight hn) hp]


private theorem tip_marks (hn : threshold ≤ N) (he : Even N) :
    (∑ p ∈ roughPool N, paid N p 0.32 4.55) ≤ 0.11263789 * H N + 0.120001 * totalErr N := by
  have h := panel (a:=0.32) (b:=stop 4.55) (k:=4.55) (c:=0.1165) (M:=0.12)
    (E:=0.000001) hn he (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [e,stop]) (by norm_num [e]) (by norm_num) (by
      intro x hx _
      exact max_le (by norm_num) (by linarith only [hx,le_max_left (0:ℝ) (y-x)]))
    (by norm_num) (Or.inr ⟨rfl,le_rfl⟩)
  refine (projection N _ (by norm_num : (0:ℝ) < 4.55)).trans ?_
  have hp := (P13.hpos (above hn)).le
  linarith only [h,hp,Band55.total_nonneg N,mul_le_mul_of_nonneg_left (tipRight hn) hp]


/-- Marked prices on rough rows not in the positive rank-three set. -/
def outside (N : ℕ) (a k : ℝ) :=
  ∑ p ∈ roughPool N \ active N, paid N p a k

/-- Both types of overpayment are returned, including those below the cutoff. -/
def credit (N : ℕ) (a k : ℝ) :=
  outside N a k + ∑ p ∈ active N, max 0 (paid N p a k - score N p)

theorem outside_nonneg (N : ℕ) (a k : ℝ) : 0 ≤ outside N a k := by
  refine sum_nonneg fun _ _ => sum_nonneg fun _ _ => ?_
  split
  · exact le_max_left _ _
  · exact le_rfl

theorem credit_nonneg (N : ℕ) (a k : ℝ) : 0 ≤ credit N a k :=
  add_nonneg (outside_nonneg N a k) (sum_nonneg fun _ _ => le_max_left _ _)

private theorem subset (N : ℕ) : active N ⊆ roughPool N := by
  intro p hp
  exact mem_filter.mpr ⟨Article169.BG11.pool_mem hp,fun _ h => BG11.least hp h⟩

private theorem cands (N : ℕ) : active N ⊆ candidates N := by
  intro p hp
  obtain ⟨ht,hs⟩ := mem_filter.mp hp
  obtain ⟨hv,hr⟩ := mem_filter.mp ht
  exact mem_filter.mpr ⟨mem_inter.mpr ⟨F01.core_subset_survivors N (F01.live_subset_core N hv),
    (mem_filter.mp hv).1⟩,hr.le,hs⟩

theorem account (hn : threshold ≤ N) (a : ℝ) (hk : 0 ≤ k) :
    due N + credit N a k = (∑ p ∈ roughPool N, paid N p a k) + rest N a k := by
  rw [Article169.B76N01.due_eq,credit,outside,sum_sdiff_eq_sub (subset N)]
  have h : (∑ p ∈ active N, score N p) +
      (∑ p ∈ active N, max 0 (paid N p a k - score N p)) =
      (∑ p ∈ active N, paid N p a k) + rest N a k := by
    rw [rest,sum_filter,← sum_add_distrib,← sum_add_distrib]
    refine sum_congr rfl fun p hp => ?_
    split
    · rcases le_total (score N p) (paid N p a k) with h|h
      · rw [max_eq_right (sub_nonneg.mpr h),max_eq_left (sub_nonpos.mpr h)]
        ring
      · rw [max_eq_left (sub_nonpos.mpr h),max_eq_right (sub_nonneg.mpr h)]
        ring
    · rename_i h
      have hh := Article169.B76N01.above_cut hn hp hk (le_of_not_gt h)
      rw [max_eq_right (sub_nonneg.mpr hh)]
      ring
  linarith only [h]

private theorem paid_eq (N p : ℕ) :
    paid N p lo 0.459 = ∑ q ∈ (N-p).primeFactors, ticket 0.459 (size N q) := by
  refine sum_congr rfl fun q _ => ?_
  split
  · rfl
  · rename_i h
    unfold lo at h
    unfold ticket y
    exact (max_eq_left (by linarith only [h,le_max_right (0:ℝ) (0.2945-size N q)])).symm

private theorem covered (hp : p ∈ active N) : score N p ≤ paid N p lo 0.459 := by
  rw [paid_eq]
  exact Article169.B76N01.distribute hp (by norm_num)

theorem full (hn : threshold ≤ N) (he : Even N) :
    due N + credit N lo 0.459 ≤ 0.8926876 * H N + 0.2281 * totalErr N := by
  have hz : rest N lo 0.459 = 0 := by
    refine sum_eq_zero fun p hp => ?_
    exact max_eq_left (sub_nonpos.mpr (covered (mem_filter.mp hp).1))
  rw [account hn _ (by norm_num : (0:ℝ) ≤ 0.459),hz,add_zero]
  exact all_marks hn he

theorem due_upper (hn : threshold ≤ N) (he : Even N) :
    due N ≤ 0.8926876 * H N + 0.2281 * totalErr N :=
  (le_add_of_nonneg_right (credit_nonneg N _ _)).trans (full hn he)

/-- Exact surplus for each triple, retaining the lower and upper tails
of the triangular ticket as well as the logarithmic deficit. -/
def spill (x : ℝ) := max 0 (0.541 * (lo-x) + max 0 (x-0.2945))

private theorem ticket_eq (N q : ℕ) :
    ticket 0.459 (size N q) = ((0.178+0.459)/3 - 0.459*size N q - pay N q) + spill (size N q) := by
  have h : 0.541 * (lo-size N q) + max 0 (size N q-0.2945) =
      -((0.178+0.459)/3 - 0.459*size N q - pay N q) := by
    unfold lo pay y
    rcases le_total (size N q) 0.2945 with hx|hx
    · rw [max_eq_left (sub_nonpos.mpr hx),max_eq_right (sub_nonneg.mpr hx)]
      ring
    · rw [max_eq_right (sub_nonneg.mpr hx),max_eq_left (sub_nonpos.mpr hx)]
      ring
  unfold spill
  rw [h]
  change max 0 ((0.178+0.459)/3 - 0.459*size N q - pay N q) = _
  generalize (0.178+0.459)/3 - 0.459*size N q - pay N q = t
  rcases le_total 0 t with ht|ht
  · rw [max_eq_right ht,max_eq_left (neg_nonpos.mpr ht),add_zero]
  · rw [max_eq_left ht,max_eq_right (neg_nonneg.mpr ht),add_neg_cancel]

theorem surplus (hp : p ∈ active N) :
    paid N p lo 0.459 - score N p = 0.459 * (1 - size N (N-p)) +
      ∑ q ∈ (N-p).primeFactors, spill (size N q) := by
  rw [paid_eq]
  simp_rw [ticket_eq]
  rw [sum_add_distrib,sum_sub_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,
    (Article169.BG11.shape hp).1,Nat.cast_ofNat,← mul_sum,
    (BG19.clean_sizes (mem_filter.mp (cands N hp)).1).2]
  unfold score cost
  ring

/-- Uniform return on the smallest factor below the bottom of the ticket. -/
theorem least_credit (N : ℕ) :
    outside N lo 0.459 + 0.541 *
      (∑ p ∈ active N, max 0 (lo-size N (N-p).minFac)) ≤ credit N lo 0.459 := by
  rw [credit,mul_sum]
  refine add_le_add le_rfl (sum_le_sum fun p hp => ?_)
  have hm := (mem_filter.mp (pool (subset N hp))).2.1
  have hq : (N-p).minFac ∈ (N-p).primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.minFac_prime hm.ne',Nat.minFac_dvd _,(zero_lt_one.trans hm).ne'⟩
  have hs := (BG19.clean_sizes (mem_filter.mp (cands N hp)).1).2.symm.trans_lt
    (Article169.BG11.shape hp).2
  rw [surplus hp]
  refine le_trans ?_ (le_max_right _ _)
  refine le_trans ?_ (le_add_of_nonneg_of_le (mul_nonneg (by norm_num) (sub_nonneg.mpr hs.le))
    (single_le_sum (f:=fun q => spill (size N q)) (fun _ _ => le_max_left _ _) hq))
  rw [mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 0.541),mul_zero]
  exact max_le_max le_rfl (le_add_of_nonneg_right (le_max_left _ _))

theorem upper (hn : threshold ≤ N) (he : Even N) :
    due N + credit N 0.28 1.233 ≤
      0.43382401 * H N + 0.110594 * totalErr N + rest N 0.28 1.233 := by
  rw [account hn _ (by norm_num : (0:ℝ) ≤ 1.233)]
  exact add_le_add (upper_marks hn he) le_rfl

theorem peak (hn : threshold ≤ N) (he : Even N) :
    due N + credit N 0.2945 (178/107) ≤
      0.32273243 * H N + 0.123935 * totalErr N + rest N 0.2945 (178/107) := by
  rw [account hn _ (by norm_num : (0:ℝ) ≤ 178/107)]
  exact add_le_add (peak_marks hn he) le_rfl

theorem tip (hn : threshold ≤ N) (he : Even N) :
    due N + credit N 0.32 4.55 ≤
      0.11263789 * H N + 0.120001 * totalErr N + rest N 0.32 4.55 := by
  rw [account hn _ (by norm_num : (0:ℝ) ≤ 4.55)]
  exact add_le_add (tip_marks hn he) le_rfl

theorem clusters (hn : threshold ≤ N) (he : Even N) :
    B76N01.upperCost N 0.28 + credit N 0.28 1.233 ≤ 0.43382401 * H N + 0.110594 * totalErr N ∧
    B76N01.upperCost N 0.2945 + credit N 0.2945 (178/107) ≤
      0.32273243 * H N + 0.123935 * totalErr N ∧
    B76N01.upperCost N 0.32 + credit N 0.32 4.55 ≤ 0.11263789 * H N + 0.120001 * totalErr N := by
  refine ⟨?_,?_,?_⟩
  · linarith only [B76N01.rest_only N 0.28 1.233,upper hn he]
  · linarith only [B76N01.rest_only N 0.2945 (178/107),peak hn he]
  · linarith only [B76N01.rest_only N 0.32 4.55,tip hn he]

/-- The three old cutoffs retain the very same residual. This lower
bound thus improves the B76N01.best envelope uniformly in N. -/
theorem count_best (hn : threshold ≤ N) (he : Even N) :
    B76N01.best N + 0.00045156 * H N + 0.000735 * totalErr N +
      1.881 * (H N / log N) + R70A12.markedErr N - Count75.chart N < (D b170 N:ℝ) := by
  have hp := P13.hpos (above hn)
  have ht := Band55.total_nonneg N
  have h : B76N01.best N ≤ 2.57235453998515232 * H N - 55.663735 * totalErr N -
      (500/89) * due N := by
    unfold B76N01.best
    refine max_le ?_ (max_le ?_ ?_)
    · linarith only [hp,ht,upper hn he,credit_nonneg N 0.28 1.233]
    · linarith only [hp,ht,peak hn he,credit_nonneg N 0.2945 (178/107)]
    · linarith only [hp,ht,tip hn he,credit_nonneg N 0.32 4.55]
  linarith only [h,B76N01.count hn he]

/-- Net contribution in the Fusion76 combined bound after all rank-three
payments. The first alternative has no unpaid triple term. -/
def best (N : ℕ) : ℝ :=
  max (0.11606782 * H N - 70.771461 * totalErr N + (500/89) * credit N lo 0.459)
    (max (2.69395315 * H N - 70.111315 * totalErr N +
        (500/89) * (credit N 0.28 1.233 - rest N 0.28 1.233))
      (max (3.31806315 * H N - 70.186265 * totalErr N +
          (500/89) * (credit N 0.2945 (178/107) - rest N 0.2945 (178/107)))
        (4.49836956 * H N - 70.164163 * totalErr N +
          (500/89) * (credit N 0.32 4.55 - rest N 0.32 4.55))))

theorem best_le (hn : threshold ≤ N) (he : Even N) :
    best N ≤ 5.1311666966050163 * H N - 69.49 * totalErr N - (500/89) * due N := by
  have hp := P13.hpos (above hn)
  have ht := Band55.total_nonneg N
  unfold best
  refine max_le ?_ (max_le ?_ (max_le ?_ ?_))
  · linarith only [full hn he,hp,ht]
  · linarith only [upper hn he,hp,ht]
  · linarith only [peak hn he,hp,ht]
  · linarith only [tip hn he,hp,ht]

def other (N : ℕ) : ℝ :=
  Short76.cost N + (OffDiagonal.count N:ℝ) + (80/89) * (A76N18.long N).card

theorem combined (hn : threshold ≤ N) (he : Even N) :
    best N + 3.32 * (H N / log N) - other N < (D b170 N:ℝ) := by
  have h := Fusion76.combined hn he
  unfold Short76.combined Clip76.burden at h
  unfold other
  linarith only [best_le hn he,h]

theorem joined (hn : threshold ≤ N) (he : Even N) :
    best N - 1.766868735280898 * H N + 19.421 * totalErr N +
      3.32 * (H N / log N) - Short76.cost N - (OffDiagonal.count N:ℝ) < (D b170 N:ℝ) := by
  have h := Fusion76.count hn he
  unfold Clip76.burden at h
  linarith only [best_le hn he,h,P13.hpos (above hn)]

theorem return_bound (hn : threshold ≤ N) (he : Even N) :
    0.11606782 * H N + 3.32 * (H N / log N) - 70.771461 * totalErr N +
      (500/89) * credit N lo 0.459 - other N < (D b170 N:ℝ) := by
  have h : 0.11606782 * H N - 70.771461 * totalErr N + (500/89) * credit N lo 0.459 ≤
      best N := le_max_left _ _
  linarith only [combined hn he,h]

theorem no_trio (hn : threshold ≤ N) (he : Even N) :
    0.11606782 * H N + 3.32 * (H N / log N) - 70.771461 * totalErr N -
      other N < (D b170 N:ℝ) := by
  linarith only [return_bound hn he,credit_nonneg N lo 0.459]

theorem eventual : ∀ᶠ N : ℕ in atTop, Even N →
    due N + credit N lo 0.459 < 0.892687601 * H N ∧
    0.116067819 * H N - other N < (D b170 N:ℝ) := by
  filter_upwards [Ux17.bv_l1,eventually_ge_atTop threshold] with N hb hn he
  change totalErr N ≤ H N / 10^149 at hb
  have hp := P13.hpos (above hn)
  constructor
  · linarith only [full hn he,hb,hp]
  · linarith only [no_trio hn he,hb,hp,div_nonneg hp.le (log_natCast_nonneg N)]

private theorem dead_floor (hp : p ∈ Cut.dead N) (hq : q ∈ (N-p).primeFactors) :
    0.41175 < size N q := by
  obtain ⟨hpool,r,s,hr,hs,hrs,heq,_,hlog⟩ := mem_filter.mp hp
  have hN := (mem_filter.mp hpool).2.1.trans_le (Nat.sub_le N p)
  obtain ⟨hpr,hd,_⟩ := Nat.mem_primeFactors.mp hq
  rw [heq] at hd
  have hrq : r ≤ q := by
    rcases hpr.dvd_mul.mp hd with h|h
    · exact ((Nat.prime_dvd_prime_iff_eq hpr hr).mp h).symm.le
    · exact hrs.trans ((Nat.prime_dvd_prime_iff_eq hpr hs).mp h).symm.le
  exact (lt_div_iff₀ (log_pos (by exact_mod_cast hN : (1:ℝ) < N))).mpr
    (hlog.trans_le (log_le_log (by exact_mod_cast hr.pos) (by exact_mod_cast hrq)))

private theorem dead_sub (N : ℕ) : Cut.dead N ⊆ roughPool N \ active N := by
  intro p hp
  refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp hp).1,fun _ hq =>
    lt_trans (by norm_num) (dead_floor hp hq)⟩,?_⟩
  intro h
  obtain ⟨r,q,hr,hq,hl,hm,_⟩ := (mem_filter.mp hp).2
  exact (mem_filter.mp (mem_filter.mp (mem_filter.mp h).1).1).2.2
    (Or.inr ⟨r,q,hr,hq,hl,hm⟩)

def rebate (x : ℝ) := max 0 ((0.178+0.459)/3 - 0.459*x)

theorem dead_credit (N : ℕ) :
    (∑ p ∈ Cut.dead N, rebate (size N (N-p).minFac)) ≤ outside N lo 0.459 := by
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (dead_sub N) ?_)
  · refine sum_le_sum fun p hp => ?_
    have hm := (mem_filter.mp (mem_filter.mp hp).1).2.1
    have hq : (N-p).minFac ∈ (N-p).primeFactors := Nat.mem_primeFactors.mpr
      ⟨Nat.minFac_prime hm.ne',Nat.minFac_dvd _,(zero_lt_one.trans hm).ne'⟩
    rw [paid_eq]
    refine le_trans ?_ (single_le_sum (fun _ _ => le_max_left _ _) hq)
    unfold rebate y
    rw [max_eq_left (sub_nonpos.mpr (show 0.2945 ≤ size N (N-p).minFac by
      linarith only [dead_floor hp hq])),sub_zero]
  · intro p _ _
    rw [paid_eq]
    exact sum_nonneg fun _ _ => le_max_left _ _

def weightedDead (N : ℕ) :=
  ∑ p ∈ Cut.dead N, (1 - (500/89) * rebate (size N (N-p).minFac))

def smallLoss (N : ℕ) := ∑ p ∈ active N, max 0 (lo-size N (N-p).minFac)

theorem weighted (hn : threshold ≤ N) (he : Even N) :
    0.1160678199 * H N + 3.32 * (H N / log N) - 70.771461 * totalErr N + (541/178) * smallLoss N -
      Short76.cost N - weightedDead N - (80/89) * (A76N18.long N).card < (D b170 N:ℝ) := by
  have hd := (abs_le.mp (BE16.pair hn)).2
  have h := return_bound hn he
  unfold other at h
  rw [weightedDead,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,← mul_sum]
  unfold smallLoss
  linarith only [h,hd,least_credit N,dead_credit N,P13.hpos (above hn)]

def first (N : ℕ) (t : ℝ) :=
  (active N).filter fun p => size N (N-p).minFac ≤ t

def border (N : ℕ) (t : ℝ) :=
  (Cut.dead N).filter fun p => size N (N-p).minFac ≤ t

/-- Nested smallest-factor strips. Rows on the two left endpoints earn
both discounts. The same mark is never used on two different rows. -/
theorem first_return (N : ℕ) :
    0.0528 * (first N 0.1345).card + 0.0456 * (first N 0.1195).card ≤
      (541/178) * smallLoss N := by
  unfold first smallLoss
  rw [← sum_boole,← sum_boole,mul_sum,mul_sum,← sum_add_distrib,mul_sum]
  refine sum_le_sum fun p _ => ?_
  unfold lo
  split_ifs <;> simp only [max_def] <;> split <;> linarith

theorem border_return (N : ℕ) :
    weightedDead N + 0.05 * (border N 0.4238).card + 0.05 * (border N 0.4432).card ≤
      ((Cut.dead N).card:ℝ) := by
  unfold weightedDead border
  rw [← sum_boole,← sum_boole,mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
  refine le_trans (sum_le_sum (g:=fun _ => (1:ℝ)) fun p _ => ?_) (by simp)
  unfold rebate
  split_ifs <;> simp only [max_def] <;> split <;> linarith

theorem strips (hn : threshold ≤ N) (he : Even N) :
    0.1160678199 * H N + 3.32 * (H N / log N) - 70.771461 * totalErr N +
      0.0528 * (first N 0.1345).card + 0.0456 * (first N 0.1195).card +
      0.05 * (border N 0.4238).card + 0.05 * (border N 0.4432).card -
      Short76.cost N - (Cut.dead N).card - (80/89) * (A76N18.long N).card < (D b170 N:ℝ) := by
  linarith only [weighted hn he,first_return N,border_return N]

#print axioms full
#print axioms due_upper
#print axioms clusters
#print axioms least_credit
#print axioms count_best
#print axioms combined
#print axioms joined
#print axioms eventual
#print axioms weighted
#print axioms strips
end Article169.A77N01
