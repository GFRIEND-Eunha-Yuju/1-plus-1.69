import Overlap93

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
open scoped Classical
namespace Article169.A94N09
open Finset Real Sift Charge55 Duo55 GoldbachBelowTwo.Sieve
variable {N p q : ℕ} {t : Finset ℕ}
open private Article169.R66A14.level Article169.R66A14.ps from R66A14
open private Article169.BP17.size_bounds from Route59.P17
open private Article169.BM17.in_early from Route57.M17
open private Article169.R70A08.c_lower from R70A08
open private Article169.R70A12.pre_bound from R70A12
open private Article169.B90N11.transport from B90N11
open private Article169.BQ16.diag_eq from Route60.Q16
attribute [local irreducible] Mertens52.eps

/- A one-sided change of the sieve radius, with the old and new errors
kept separate. No pointwise monotonicity of the AP tests is assumed. -/
def step : ℝ := 0.00001148998851

/-- Three tangents to the logarithm. Divide by the variable s before
taking the upper endpoint, so the negative intercept is retained. -/
def envelope (u : ℝ) := min (4/11 - 0.3516/u)
  (min (1/2 - 0.8068/u) (2/3 - 1.2612/u))

private theorem log_slope {s u : ℝ} (hl : 2 ≤ s) (hu : s ≤ u) :
    log (s-1) / s ≤ envelope u := by
  have hs : 0 < s := by linarith
  have h0 : 0 < s-1 := by linarith
  have ht {a b m : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hm : m*a = 1)
      (h : log a ≤ 1 + m - b) : log (s-1)/s ≤ m - b/u := by
    have hh := log_le_sub_one_of_pos (div_pos h0 ha)
    rw [log_div h0.ne' ha.ne'] at hh
    have hi : (s-1) / a = m * (s-1) := by
      rw [div_eq_iff ha.ne',mul_right_comm,hm,one_mul]
    rw [hi] at hh
    refine le_trans ?_ (sub_le_sub le_rfl (div_le_div_of_nonneg_left hb hs hu))
    rw [show m - b / s = (m * s - b) / s by field_simp]
    rw [div_le_iff₀ hs,div_mul_cancel₀ _ hs.ne']
    linarith only [h,hh]
  have hc : log 2.75 ≤ 1.012 := by
    have hx := Real.sum_range_sub_log_div_le (x := 7/15) (by norm_num) 7
    rw [show (1+7/15:ℝ)/(1-7/15) = 2.75 by norm_num] at hx
    norm_num [sum_range_succ] at hx
    linarith only [(abs_le.mp hx).2]
  have hd : log 1.5 ≤ 0.405466 := by
    have hx := Real.sum_range_sub_log_div_le (x := 1/5) (by norm_num) 5
    rw [show (1+1/5:ℝ)/(1-1/5) = 1.5 by norm_num] at hx
    norm_num [sum_range_succ] at hx
    linarith only [(abs_le.mp hx).2]
  unfold envelope
  exact le_min (ht (a:=2.75) (by norm_num) (by norm_num) (by norm_num) (by linarith only [hc]))
    (le_min (ht (a:=2) (by norm_num) (by norm_num) (by norm_num) (by linarith only [log_two_lt_d9]))
      (ht (a:=1.5) (by norm_num) (by norm_num) (by norm_num) (by linarith only [hd])))

/-- The wider level produces a uniform increment on each strip with
upper endpoint u. The lower sieve is explicit here. -/
theorem slope {s u k : ℝ} (hl : 2 ≤ s) (hb : s + step ≤ u) (hu : u ≤ 3.75)
    (hk : 0 ≤ k) (hc : k * u ≤ 3.5621448359457 * (step / (u-1) - envelope u * step)) :
    buchstabf cBuchstab s + k ≤ buchstabf cBuchstab (s + step) := by
  have hd : 0 < step := by norm_num [step]
  have hs : 0 < s := by linarith
  have ht : 0 < s + step := by linarith
  have ha : 0 < s - 1 := by linarith
  have hb' : 0 < s + step - 1 := by linarith
  have he := one_sub_inv_le_log_of_pos (div_pos hb' ha)
  rw [log_div hb'.ne' ha.ne',inv_div,
    show 1 - (s-1)/(s+step-1) = step/(s+step-1) by field_simp; ring] at he
  have hf : step / (u-1) ≤ log (s+step-1) - log (s-1) :=
    (div_le_div_of_nonneg_left hd.le hb' (sub_le_sub hb le_rfl)).trans he
  have hx : step / (u-1) - envelope u * step ≤
      log (s+step-1) - log (s-1) - log (s-1) / s * step :=
    sub_le_sub hf (mul_le_mul_of_nonneg_right (log_slope hl (show s ≤ u by linarith)) hd.le)
  have hp : 0 ≤ step / (u-1) - envelope u * step := by
    have hku := mul_nonneg hk (show 0 ≤ u by linarith only [ht,hb])
    linarith only [hc,hku]
  have hc' := (mul_le_mul_of_nonneg_left hb hk).trans
    (hc.trans (mul_le_mul Article169.R70A08.c_lower hx hp
      (by linarith only [Article169.R70A08.c_lower])))
  rw [buchstabf_eq_on_2_4 _ hl (by linarith),
      buchstabf_eq_on_2_4 _ (by linarith) (by linarith),le_div_iff₀ ht]
  rw [show (cBuchstab * log (s-1) / s + k) * (s + step) =
      cBuchstab * log (s-1) + cBuchstab * (log (s-1) / s * step) + k * (s+step)
        by field_simp]
  linarith only [hc']

open A92N11 (rad)
theorem wide_level {v : ℝ} (hn : threshold ≤ N)
    (hm : (N:ℝ)^v = modulus t) (hv : v ≤ 0.325) :
    Kernel53.level N ordinary (rad N t) = rad N t ∧
    log (Kernel53.level N ordinary (rad N t)) / log (Core53.z N ordinary) =
      (0.499899 - v)*11.49 + step := by
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have h0 := zero_lt_one.trans hN
  have hd : ordinary ≤ 0.499899999999 - v := by unfold ordinary; linarith only [hv]
  rw [Kernel53.level,rad,R70A12.wide,← hm,← rpow_sub h0,Core53.z,
    max_eq_right (rpow_le_rpow_of_exponent_le hN.le hd),log_rpow h0,log_rpow h0]
  refine ⟨rfl,?_⟩
  rw [div_eq_iff (mul_pos (by norm_num [ordinary]) (log_pos hN)).ne',ordinary,step]
  ring

theorem increment {v u k : ℝ} (hn : threshold ≤ N) (hm : (N:ℝ)^v = modulus t)
    (hv : v ≤ 0.325) (hb : (0.499899 - v)*11.49 + step ≤ u) (hu : u ≤ 3.75)
    (hk : 0 ≤ k) (hc : k * u ≤ 3.5621448359457 * (step / (u-1) - envelope u * step)) :
    Kernel53.factor false N ordinary (BE07.radius N t) + k ≤
      Kernel53.factor false N ordinary (rad N t) := by
  have hl : 2 ≤ (0.499899-v)*11.49 := by linarith only [hv]
  have h := (Article169.R66A14.level hn hm rfl (one_le_two.trans hl)).2
  simp only [Kernel53.factor,Bool.false_eq_true,ite_false,h,(wide_level hn hm hv).2]
  linarith only [slope hl hb hu hk hc]

#print axioms increment

def old (N : ℕ) (t : Finset ℕ) :=
  Ideal53.price false N (modulus t) ordinary (BE07.radius N t) (T09.X N)
def actual (N : ℕ) (t : Finset ℕ) :=
  V04.restricted N ordinary (fun _ => 1) (modulus t)
def rho (t : Finset ℕ) := 1 / ((modulus t).totient:ℝ)

def Admissible (N : ℕ) (u : ℝ) (t : Finset ℕ) : Prop :=
  t.card = 2 ∧ (∃ l, t ∈ Scheme53.eligible N l) ∧
    ∃ v : ℝ, (N:ℝ)^v = modulus t ∧ v ≤ 0.325 ∧ (0.499899-v)*11.49 + step ≤ u

theorem support {u : ℝ} (hn : threshold ≤ N) (ht : Admissible N u t) :
    (modulus t:ℝ) * T04.width N ordinary (rad N t) ≤ (N:ℝ)^(0.4999:ℝ) ∧
    (modulus t:ℝ) ≤ (N:ℝ)^(0.4999:ℝ) := by
  obtain ⟨_,_,v,hm,hv,_⟩ := ht
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have hp : 0 < (modulus t:ℝ) := hm ▸ rpow_pos_of_pos (zero_lt_one.trans hN) v
  refine ⟨?_,hm.ge.trans (rpow_le_rpow_of_exponent_le hN.le (by linarith only [hv]))⟩
  change (modulus t:ℝ) * (T17.pre N ordinary * Kernel53.level N ordinary (rad N t)) ≤ _
  rw [(wide_level hn hm hv).1,rad,R70A12.wide,mul_left_comm,mul_div_cancel₀ _ hp.ne']
  refine (mul_le_mul_of_nonneg_right (Article169.R70A12.pre_bound hn) (by positivity)).trans_eq ?_
  rw [← rpow_add (zero_lt_one.trans hN)]
  norm_num

theorem transfer {u : ℝ} {S : Finset (Finset ℕ)}
    (hn : threshold ≤ N) (he : Even N) (hs : ∀ t ∈ S, Admissible N u t) :
    (∑ t ∈ S, BG08.loss N (rad N) t) ≤ 4.902e-12 * H N := by
  obtain ⟨a,ha⟩ := A88N12.full_account hn he
  have hb (t : Finset ℕ) (_ : t ∈ S) :
      |T04.beta false N ordinary (rad N t)| ≤ 0.00000000000001 := by
    have hv := (T10.density_le hn he (le_refl ordinary)).trans
      (one_div_le_one_div_of_le (by positivity : (0:ℝ) < 10^16)
        (pow_le_pow_right₀ (by norm_num) (by decide : 16 ≤ 10001)))
    exact (Ux06.beta_density hn (by norm_num [ordinary] : 0 < ordinary) _ _).trans
      ((mul_le_mul_of_nonneg_left hv (by norm_num : (0:ℝ) ≤ 2.9)).trans (by norm_num))
  have hh := Article169.B90N11.transport (s := S) (D := rad N)
    a hn he (fun t ht => (support hn (hs t ht)).1)
    (fun t ht => by rw [(hs t ht).1]; decide)
    (fun t ht => (hs t ht).2.1)
    (fun t ht => (support hn (hs t ht)).2)
    (fun _ => false) hb
  have hm : A85N12.hard a ≤ Bias79.error N (modulus a.B) a.Y := by
    unfold A85N12.hard Bias79.hard Bias79.error
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => abs_nonneg _
  refine hh.trans ?_
  linarith only [ha,hm,P13.hpos (above hn)]

theorem lift {u k : ℝ} {S : Finset (Finset ℕ)}
    (hn : threshold ≤ N) (he : Even N) (hs : ∀ t ∈ S, Admissible N u t)
    (hu : u ≤ 3.75) (hk : 0 ≤ k)
    (hc : k * u ≤ 3.5621448359457 * (step / (u-1) - envelope u * step)) :
    (∑ t ∈ S, old N t) + k * BE11.base N * (∑ t ∈ S, rho t) ≤
      (∑ t ∈ S, actual N t) + 4.902e-12 * H N := by
  refine le_trans ?_ (add_le_add le_rfl (transfer hn he hs))
  rw [mul_sum,← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun t ht => ?_
  obtain ⟨_,_,v,hm,hv,hb⟩ := hs t ht
  have hp : 0 ≤ BE11.base N :=
    mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  have h := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (increment hn hm hv hb hu hk hc) hp)
    (show 0 ≤ rho t by unfold rho; positivity)
  have hx : old N t + k * BE11.base N * rho t ≤
      Ideal53.price false N (modulus t) ordinary (rad N t) (T09.X N) := by
    unfold old Ideal53.price BE11.base rho
    unfold BE11.base rho at h
    convert h using 1 <;> ring
  refine hx.trans (le_trans ?_ (add_le_add
    (Test53.tests hn he (by norm_num [ordinary] : 0 < ordinary) (modulus t) (rad N t)).1 le_rfl))
  rw [BG08.loss,← sub_le_iff_le_add',abs_sub_comm]
  exact le_abs_self _

def diagonal (N : ℕ) := (J12a.band N 0).powersetCard 2
private theorem diag_mem (hn : threshold ≤ N) (ht : t ∈ diagonal N) :
    Admissible N 3.744 t := by
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp ht
  have hd : t ∈ duo N := mem_powersetCard.mpr
    ⟨fun _ h => Article169.BM17.in_early (hs h),hc⟩
  refine ⟨hc,BD08.fits_some hn hd,?_⟩
  obtain ⟨p,q,hpq,rfl⟩ := card_eq_two.mp hc
  have hp := hs (mem_insert_self _ _)
  have hq := hs (mem_insert_of_mem (mem_singleton_self _))
  obtain ⟨pl,pu⟩ := BM19.band_size hp
  obtain ⟨ql,qu⟩ := BM19.band_size hq
  have hN : (0:ℝ) < N := by exact_mod_cast zero_lt_one.trans (above hn)
  refine ⟨V04.size N p + V04.size N q,?_,by linarith only [pu,qu],?_⟩
  · rw [rpow_add hN,Article169.R66A14.ps hn hp,Article169.R66A14.ps hn hq,
      modulus,prod_pair hpq,Nat.cast_mul]
  unfold ordinary at pl ql
  unfold step
  linarith only [pl,ql]

#print axioms lift
#print axioms diag_mem

open private Article169.Next75A17.fee from Next75A17
open A93N09 (benchmark actualPlus variation)
def scale (N : ℕ) := H N + H N / log N
theorem scale_ge (hn : threshold ≤ N) : H N ≤ scale N :=
  le_add_of_nonneg_right (div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N))

theorem diag_lift (hn : threshold ≤ N) (he : Even N) :
    (∑ t ∈ diagonal N, old N t) + 2.3518e-7 * scale N < BQ16.diag N 0 := by
  have hp := P13.hpos (above hn)
  have hb := A93N16.base_two hn he
  change 12.902338932367021202558811075889 * scale N < BE11.base N at hb
  have ht := lift (k:=1.035e-6) hn he (fun _ ht => diag_mem hn ht)
    (by norm_num) (by norm_num) (by norm_num [step,envelope,min_def])
  have hm : 0.01761229716056047 ≤ ∑ t ∈ diagonal N, rho t := R66A08.pair_mass hn
  have hc : 0 ≤ BE11.base N :=
    mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  have hx : (∑ t ∈ diagonal N, actual N t) = BQ16.diag N 0 :=
    (Article169.BQ16.diag_eq N (by decide : 0 < 3)).symm
  linarith only [ht,mul_le_mul_of_nonneg_left hm hc,hx,hb,hp,scale_ge hn]

theorem positive_variation (hn : threshold ≤ N) (he : Even N) :
    2.3518e-7 * scale N < actualPlus N ∧ actualPlus N ≤ variation N := by
  have hx : (∑ t ∈ diagonal N, actual N t) = BQ16.diag N 0 :=
    (Article169.BQ16.diag_eq N (by decide : 0 < 3)).symm
  have hv : BQ16.diag N 0 - (∑ t ∈ diagonal N, old N t) ≤ actualPlus N := by
    rw [← hx,← sum_sub_distrib]
    exact sum_le_sum fun _ _ => le_max_right _ _
  exact ⟨by linarith only [hv,diag_lift hn he],
    sum_le_sum fun _ _ => max_le (abs_nonneg _) (le_abs_self _)⟩

theorem diagonal_gain (hn : threshold ≤ N) (he : Even N) :
    2.35175e-7 * scale N < A93N09.excess N ∧
      2.7419e-6 * scale N < A93N09.gain N := by
  have h := A93N09.sandwich hn he
  have hp := P13.hpos (above hn)
  have hx : 2.35175e-7 * scale N < A93N09.excess N := by
    linarith only [h.1,(le_min_iff.mp h.2).2,(positive_variation hn he).1,scale_ge hn,hp]
  have hw : 0 ≤ A80N17.wideErr N := sum_nonneg fun _ _ => abs_nonneg _
  unfold A93N09.gain
  exact ⟨hx,by linarith only [hx,hw,scale_ge hn,hp]⟩

#print axioms positive_variation
#print axioms diagonal_gain

section Mixed
open private Article169.BQ16.keys Article169.BQ16.inject Article169.BQ16.apart from Route60.Q16
open private Article169.B76N06.cross_eq from B76N06
open private Article169.BQ11.product_eq from Route60.Q11
open private Article169.A81N17.upper from A81N17
open private Article169.R66A14.edge from R66A14
local notation "keys" => Article169.BQ16.keys
local notation "ed" => Article169.R66A14.edge
variable {j : ℕ}

def endpoint (j : ℕ) : ℚ := (0.499899999999 - (100/1149 + ed j)) * 11.49
def envelopeQ (u : ℚ) := min (4/11 - 0.3516/u)
  (min (1/2 - 0.8068/u) (2/3 - 1.2612/u))
def delta (j : ℕ) : ℚ :=
  3.5621448359457 * (0.00001148998851 / (endpoint j - 1) - envelopeQ (endpoint j) * 0.00001148998851) / endpoint j
def wt (j : ℕ) : ℚ := BL09.width j - 2/10^9
def extra (j : ℕ) : ℚ := delta j * (wt 0 * wt j)

private theorem checked : ∀ i ∈ Ico 1 11,
    0.105 + ed (i+1) ≤ 0.325 ∧ endpoint i ≤ 3.75 ∧ 0 ≤ delta i ∧ 0 ≤ wt i ∧
    delta i * endpoint i ≤ 3.5621448359457 *
      (0.00001148998851 / (endpoint i - 1) - envelopeQ (endpoint i) * 0.00001148998851) := by decide +kernel

private theorem cross_mem (hn : threshold ≤ N) (hj : j ∈ Ico 1 11) (ht : t ∈ keys N 0 j) :
    Admissible N (endpoint j) t := by
  obtain ⟨hl,hu⟩ := mem_Ico.mp hj
  have he : t ∈ Anchor57.bag N j := by
    rw [Anchor57.bag,Article169.BQ11.product_eq N hl]
    exact ht
  have hfit := BM06.eligible hn (by omega : j < 16) he
  obtain ⟨⟨p,q⟩,hx,rfl⟩ := mem_image.mp ht
  obtain ⟨hp,hq⟩ := mem_product.mp hx
  have hpq := Article169.BQ16.apart (by omega : 0 ≠ j) hp hq
  have hN : (0:ℝ) < N := by exact_mod_cast zero_lt_one.trans (above hn)
  refine ⟨card_eq_two.mpr ⟨p,q,hpq,rfl⟩,⟨_,hfit⟩,V04.size N p + V04.size N q,?_,?_,?_⟩
  · change (N:ℝ) ^ _ = (modulus {p,q}:ℝ)
    rw [rpow_add hN,Article169.R66A14.ps hn hp,Article169.R66A14.ps hn hq,
      modulus,prod_pair hpq,Nat.cast_mul]
  · have h := (Rat.cast_le (K:=ℝ)).mpr (checked j hj).1
    norm_num only [Rat.cast_add,Rat.cast_ofScientific] at h
    linarith only [h,(BM19.band_size hp).2,Article169.A81N17.upper hu hq]
  · have hq' : (ed j:ℝ) ≤ V04.size N q :=
      (V18.le_level_iff hl (by omega)).mp (mem_filter.mp hq).2.ge
    have hp' := (BM19.band_size hp).1
    unfold endpoint step
    unfold ordinary at hp'
    push_cast
    linarith only [hp',hq']

#print axioms cross_mem

private theorem mass (hn : threshold ≤ N) (hj : j ∈ Ico 1 11) :
    (wt 0:ℝ) * wt j ≤ ∑ t ∈ keys N 0 j, rho t := by
  have hz : 0 ≠ j := by have := (mem_Ico.mp hj).1; omega
  have hu : j < 16 := (mem_Ico.mp hj).2.trans (by decide)
  have h (i : ℕ) (hi : i < 16) : (wt i:ℝ) ≤ ∑ p ∈ J12a.band N i, Z13.a p := by
    unfold wt
    push_cast
    exact BD11.band_numeric hn hi
  have h0 : 0 ≤ (wt 0:ℝ) := Rat.cast_nonneg.mpr (by decide +kernel)
  have h1 : 0 ≤ (wt j:ℝ) := Rat.cast_nonneg.mpr (checked j hj).2.2.2.1
  refine (mul_le_mul (h 0 (by decide)) (h j hu) h1 (h0.trans (h 0 (by decide)))).trans_eq ?_
  rw [Article169.BQ16.keys,sum_image (Article169.BQ16.inject hz N),sum_product,sum_mul]
  refine sum_congr rfl fun p hp => ?_
  rw [mul_sum]
  refine sum_congr rfl fun q hq => ?_
  have hpq := Article169.BQ16.apart hz hp hq
  have ht' : ∀ r ∈ ({p,q} : Finset ℕ), r.Prime := by
    simp [(Prime55.facts hn (mem_filter.mp hp).1).1,(Prime55.facts hn (mem_filter.mp hq).1).1]
  change _ = 1 / ((modulus {p,q}).totient:ℝ)
  rw [← Z13.rho_eq ht',Y05.rho,prod_pair hpq]

theorem cross_gain (hn : threshold ≤ N) (he : Even N) (hj : j ∈ Ico 1 11) :
    (∑ t ∈ keys N 0 j, old N t) + (extra j:ℝ) * BE11.base N ≤
      BQ16.cross N 0 j + 4.902e-12 * H N := by
  obtain ⟨_,ht,ha,_,hb⟩ := checked j hj
  have hu := (Rat.cast_le (K:=ℝ)).mpr ht
  have hc := (Rat.cast_le (K:=ℝ)).mpr hb
  have eq : (envelopeQ (endpoint j):ℝ) = envelope (endpoint j) := by
    unfold envelopeQ envelope
    simp only [Rat.cast_min]
    push_cast
    norm_num
  rw [Rat.cast_mul,Rat.cast_mul,Rat.cast_sub,Rat.cast_mul,eq] at hc
  push_cast at hc hu
  have hw := lift (k:=(delta j:ℝ)) hn he (fun _ h => cross_mem hn hj h)
    (by linarith only [hu]) (Rat.cast_nonneg.mpr ha) (by unfold step; linarith only [hc])
  have hp : 0 ≤ BE11.base N :=
    mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  obtain ⟨hj₁,hj₂⟩ := mem_Ico.mp hj
  rw [Article169.B76N06.cross_eq (by decide : 0 < 12) (by omega : j < 12) (by omega)]
  refine le_trans (add_le_add le_rfl ?_) hw
  unfold extra
  push_cast
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_left (mass hn hj) (mul_nonneg (Rat.cast_nonneg.mpr ha) hp)

open private Article169.A77N17.rectangle Article169.A77N17.rate Article169.A77N17.pair
  Article169.A77N17.pairMass Article169.A77N17.num01 Article169.A77N17.num02
  Article169.A77N17.num04 Article169.A77N17.num05 Article169.A77N17.num06
  Article169.A77N17.num07 from A77N17
open private Article169.A92N06.finer from A92N06
open private Article169.A81N17.rectangle Article169.A81N17.rate Article169.A81N17.pair
  Article169.A81N17.pairMass Article169.A81N17.num08 Article169.A81N17.num09
  Article169.A81N17.num010 from A81N17
open private Article169.Next75A17.base Article169.Next75A17.base_id
  Article169.Next75A17.base_pos from Next75A17
open private Article169.R66A14.x0 from R66A14

private def price (j : ℕ) : ℚ :=
  ([0,0.28464320248783,0.25006780387123,0.12077446645,0.11933442287124,
    0.17173678805133,0.15505466140255,0.08126499582242,0.01741343064722,
    0.01769182752442,0.06661479561751] : List ℚ).getD j 0

private theorem first_price (hj : j ∈ Ico 1 8) :
    price j ≤ Article169.A77N17.rate 0 j := by
  obtain ⟨l,r⟩ := mem_Ico.mp hj
  interval_cases j
  · exact Article169.A77N17.num01
  · exact Article169.A77N17.num02
  · exact Article169.A92N06.finer
  · exact Article169.A77N17.num04
  · exact Article169.A77N17.num05
  · exact Article169.A77N17.num06
  · exact Article169.A77N17.num07

private theorem last_price (hj : j ∈ Ico 8 11) :
    price j ≤ Article169.A81N17.rate 0 j := by
  obtain ⟨l,r⟩ := mem_Ico.mp hj
  interval_cases j
  · exact Article169.A81N17.num08
  · exact Article169.A81N17.num09
  · exact Article169.A81N17.num010

/- Reuse the old quadratures at the ideal-price stage, before charging any
old-radius discrepancy. Each cell below is transferred only at the new radius. -/
private theorem price_le (hn : threshold ≤ N) (he : Even N) (hj : j ∈ Ico 1 11) :
    (price j:ℝ) * Article169.Next75A17.base N ≤ ∑ t ∈ keys N 0 j, old N t := by
  obtain ⟨hl,hr⟩ := mem_Ico.mp hj
  have hne : 0 ≠ j := by omega
  unfold old
  by_cases e : j < 8
  · have hB := first_price (mem_Ico.mpr ⟨hl,e⟩)
    have hu := (show ∀ k ∈ Ico 1 8, ed (0+1) + ed (k+1) ≤ 0.31 by decide +kernel) j (mem_Ico.mpr ⟨hl,e⟩)
    have hi : 0 < 8 := by decide
    have hj' := e
    have h := (Rat.cast_le (K:=ℝ)).mpr hB
    unfold Article169.A77N17.rate at h
    rw [Rat.cast_mul,show ((12.9023388:ℚ):ℝ) = 12.9023388 by norm_num] at h
    refine (mul_le_mul_of_nonneg_right h (Article169.Next75A17.base_pos N he)).trans ?_
    rw [mul_right_comm,Article169.Next75A17.base_id,Article169.BQ16.keys,
      sum_image (Article169.BQ16.inject hne N),sum_product]
    refine (mul_le_mul_of_nonneg_left (Article169.A77N17.rectangle hn hi hj' hu) (Article169.R66A14.x0 he)).trans ?_
    unfold Article169.A77N17.pairMass
    rw [mul_sum]
    refine sum_le_sum fun p hp ↦ ?_
    rw [mul_sum]
    exact sum_le_sum fun q hq ↦ Article169.A77N17.pair hn he hi hj' hu hne hp hq
  · have hB := last_price (mem_Ico.mpr ⟨by omega,hr⟩)
    have hu := (show ∀ k ∈ Ico 8 11, ed (0+1) + ed (k+1) ≤ 0.325 by decide +kernel) j (mem_Ico.mpr ⟨by omega,hr⟩)
    have hi : 0 < 11 := by decide
    have hj' := hr
    have h := (Rat.cast_le (K:=ℝ)).mpr hB
    unfold Article169.A81N17.rate at h
    rw [Rat.cast_mul,show ((12.9023388:ℚ):ℝ) = 12.9023388 by norm_num] at h
    refine (mul_le_mul_of_nonneg_right h (Article169.Next75A17.base_pos N he)).trans ?_
    rw [mul_right_comm,Article169.Next75A17.base_id,Article169.BQ16.keys,
      sum_image (Article169.BQ16.inject hne N),sum_product]
    refine (mul_le_mul_of_nonneg_left (Article169.A81N17.rectangle hn hi hj' hu) (Article169.R66A14.x0 he)).trans ?_
    unfold Article169.A81N17.pairMass
    rw [mul_sum]
    refine sum_le_sum fun p hp ↦ ?_
    rw [mul_sum]
    exact sum_le_sum fun q hq ↦ Article169.A81N17.pair hn he hi hj' hu hne hp hq
#print axioms cross_gain
#print axioms price_le

private theorem price_total : (∑ i ∈ range 10, price (i+1)) = 1.28459639474575 := by decide +kernel
private theorem extra_total : 0.000000575072 ≤ (∑ i ∈ range 10, extra (i+1)) := by decide +kernel

/-- The old ten ideal prices are all retained. The increase is net of
ten full transfer charges, so disjointness of the new tests is unnecessary. -/
theorem ten (hn : threshold ≤ N) (he : Even N) :
    0.09956306485656305971 * BE11.base N + 0.00000741972 * scale N <
      ∑ i ∈ range 10, BQ16.cross N 0 (i+1) := by
  have h : (∑ i ∈ range 10, ((price (i+1):ℝ) * Article169.Next75A17.base N +
      (extra (i+1):ℝ) * BE11.base N)) ≤
      ∑ i ∈ range 10, (BQ16.cross N 0 (i+1) + 4.902e-12 * H N) := by
    refine sum_le_sum fun i hi => ?_
    have hj : i+1 ∈ Ico 1 11 := mem_Ico.mpr ⟨by omega,by have := mem_range.mp hi; omega⟩
    exact (add_le_add (price_le hn he hj) le_rfl).trans (cross_gain hn he hj)
  rw [sum_add_distrib,← sum_mul,← sum_mul,← Rat.cast_sum,← Rat.cast_sum,price_total,
    show ((1.28459639474575:ℚ):ℝ) = 1.28459639474575 by norm_num,
    sum_add_distrib,sum_const,card_range,nsmul_eq_mul,Nat.cast_ofNat] at h
  have hb : 0 ≤ BE11.base N := mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  have hc := (Rat.cast_le (K:=ℝ)).mpr extra_total
  rw [show ((0.000000575072:ℚ):ℝ) = 0.000000575072 by norm_num] at hc
  have hd : 12.902338932367021202558811075889 * scale N < BE11.base N := A93N16.base_two hn he
  have hx : 12.9023388 * Article169.Next75A17.base N = BE11.base N := Article169.Next75A17.base_id N
  linarith only [h,hx,mul_le_mul_of_nonneg_right hc hb,hb,hd,scale_ge hn,P13.hpos (above hn)]

end Mixed

def bonus (N : ℕ) := 0.00000741972 * scale N / 6

theorem bonus_pos (hn : threshold ≤ N) : 0 < bonus N := by
  unfold bonus
  linarith only [scale_ge hn,P13.hpos (above hn)]

/-- Same signed 00 term and same error as Best93.pairs_joint. All six
copies of the new bonus come exclusively from the ten off-diagonal cells. -/
theorem pairs_joint (hn : threshold ≤ N) (he : Even N) :
    (0.13259251258216753219 + 0.00091171513405933245) * BE11.base N +
      4 * A78N17.plus00 N + 2 * A93N09.excess N - 3 * A80N17.wideErr N + 6 * bonus N <
      A90N08.pairs N + BQ16.cross N 0 11 := by
  have h00 : 0.01651472386280223624 * BE11.base N +
      2 * A78N17.plus00 N + A93N09.excess N - Article169.Next75A17.fee N 0 = BQ16.diag N 0 := by
    unfold A93N09.excess A93N09.benchmark BE11.base
    ring
  unfold A90N08.pairs bonus
  linarith only [ten hn he,A93N06.mix011 hn he,A92N06.cell_le (N:=N) 11 (by decide),
    h00,A93N09.fee_le N]

#print axioms ten
#print axioms pairs_joint

/- Propagation follows Best93 and Overlap93 with the new term left
separate from credit so that the diagonal cannot be counted twice. -/
open Best93 (anchorCredit reserve credit)
open A90N18 (Y Y_lt joint_product)
open A92N18 (scored)
open Reverse92 (score)
open B90N05 (paid)
open B90N07 (cleanTwo)
open B90N16 (spare)
theorem anchor (hn : threshold ≤ N) (he : Even N) :
    6.526453129903112892255 * H N + 6.526453129908516893255 * (H N / log N) +
      4/3 * A78N17.plus00 N + anchorCredit N + 2 * bonus N < scored N + BQ16.cross N 0 11 / 3 := by
  have hb : 0 ≤ BE11.base N :=
    mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  have hp := P13.hpos (above hn)
  unfold scored anchorCredit
  linarith only [joint_product hn he Y_lt.le,mul_le_mul_of_nonneg_right (A93N17.grid hn) hb,
    A93N17.first hn he,pairs_joint hn he,B90N06.corrected hn he,
    A93N16.base_two hn he,hp,div_nonneg hp.le (log_natCast_nonneg N)]
theorem lower (hn : threshold ≤ N) (he : Even N) :
    2 * (0.76655270598552022697 * H N + reserve N + bonus N) + 2 * H N / 10^107 < score N := by
  unfold score reserve Best92.reserve
  have h := anchor hn he
  unfold scored at h
  have hc := A93N12.core_credit hn he
  unfold A92N05.coeff at hc
  linarith only [h,Union92.combined hn,A93N15.short_bound hn he,B90N08.cross_lower hn he,
    A93N20.wing_signed hn he,hc,A93N20.tail_bound hn he,Quartic93.fourth hn he,P13.hpos (above hn)]

theorem clean (hn : threshold ≤ N) (he : Even N) :
    0.76655270598552022697 * H N + reserve N + bonus N + paid N Y / 2 < ((cleanTwo N).card:ℝ) := by
  have hs := lower hn he
  unfold score at hs
  linarith only [hs,A92N11.chen_cut hn Y,Clip90.split N Y]

theorem signed (hn : threshold ≤ N) (he : Even N) :
    0.76655270598552022697 * H N + credit N + bonus N < (D12 N:ℝ) := by
  have h := congrArg (Nat.cast (R:=ℝ)) (B90N16.two_split N)
  rw [Nat.cast_add] at h
  change ((spare N).card:ℝ) + ((cleanTwo N).card:ℝ) = _ at h
  unfold credit
  linarith only [h,clean hn he]

open A90N09.Coupled (pairWave)
open Close86 (gap)
open Overlap93 (recovered rest combine bound)
open B90N09 (box)
theorem wave (hn : threshold ≤ N) (he : Even N) :
    Close93.fourth N + rest N + 8 * bonus N < pairWave N 4 + 8 * gap N := by
  have hr := Frontier92.evaluate hn
  unfold Frontier92.obstruction at hr
  unfold Close93.fourth gap
  linarith only [hr,signed hn he,A93N10.gap_identity hn,
    (A93N10.defect_bounds hn).2,A93N08.mass_bound hn he,combine hn he,P13.hpos (above hn)]
theorem margin (hn : threshold ≤ N) (he : Even N) :
    0.76655270598552022696999999999999999999 * H N + Best93.credit N + bonus N +
      (A93N10.hits N).card + (recovered N - A90N09.Joint.mass N * (box N).card) / 2 <
      (D b170 N:ℝ) := by
  linarith only [bound hn he,signed hn he,A93N10.gap_identity hn,
    (A93N10.defect_bounds hn).2,P13.hpos (above hn)]

theorem required (hn : threshold ≤ N) (he : Even N)
    (hd : (D b170 N:ℝ) ≤ (3439258:ℝ)/10^12 * H N) :
    Overlap93.limit N + 2 * bonus N < A90N09.Joint.mass N * (box N).card ∧
    Close93.fourth N + Overlap93.rest N + 8 * bonus N < pairWave N 4 := by
  have hw := wave hn he
  unfold gap at hw
  unfold Overlap93.limit
  constructor <;> linarith only [margin hn he,hd,hw]

#print axioms signed
#print axioms margin
#print axioms required

/- A second application, with the coefficients of the original signed
pooled row. This branch is an alternative to the Overlap93 bound. -/
namespace Pool
open private Article169.Next75A17.base Article169.Next75A17.base_id from Next75A17
private def unit (j : ℕ) : ℚ :=
  (([0,470657,564877,382057,459427,837158,1130895,976289,298698,344360,1955301] :
    List ℕ).getD j 0 : ℚ) / 10^12

private theorem units : ∀ j ∈ Ico 1 11, 0 ≤ extra j ∧
    unit j + 4.902e-12 ≤ extra j * 12.902338932367021202558811075889 := by decide +kernel

private theorem cell (hn : threshold ≤ N) (he : Even N) (j : ℕ) (hj : j ∈ Ico 1 11) :
    (price j:ℝ) * Article169.Next75A17.base N + (unit j:ℝ) * scale N ≤ BQ16.cross N 0 j := by
  obtain ⟨hx,hy⟩ := units j hj
  have h := (Rat.cast_le (K:=ℝ)).mpr hy
  rw [Rat.cast_add,Rat.cast_mul,show ((4.902e-12:ℚ):ℝ) = 4.902e-12 by norm_num,
    show ((12.902338932367021202558811075889:ℚ):ℝ) = 12.902338932367021202558811075889
      by norm_num] at h
  have hb : 12.902338932367021202558811075889 * scale N < BE11.base N := A93N16.base_two hn he
  have hp := (P13.hpos (above hn)).le.trans (scale_ge hn)
  linarith only [price_le hn he hj,cross_gain hn he hj,mul_le_mul_of_nonneg_right h hp,
    mul_le_mul_of_nonneg_left hb.le (Rat.cast_nonneg (K:=ℝ) |>.mpr hx),scale_ge hn]

open private Article169.A81N17.mix17 Article169.A81N17.mix26 Article169.A81N17.mix08 Article169.A81N17.mix18 Article169.A81N17.mix13 Article169.A81N17.mix23 Article169.A81N17.mix09 Article169.A81N17.mix19 Article169.A81N17.mix010 Article169.A81N17.cells_le Article169.A81N17.cell_nn from A81N17
open private Article169.A80N17.cellErr Article169.A80N17.mix14 Article169.A80N17.mix15
  Article169.A80N17.mix16 Article169.A80N17.mix24 Article169.A80N17.mix25 from A80N17
local notation "cellErr" => Article169.A80N17.cellErr
private theorem fee_nn (N i : ℕ) : 0 ≤ Article169.Next75A17.fee N i :=
  sum_nonneg fun _ _ => abs_nonneg _

/- Reprice the seven first-band cross terms in A86N17.reserve_price.
Their old fees are left available in the same accounting convention. -/
private theorem reserve_price (hn : threshold ≤ N) (he : Even N) :
    0.000024654940 * scale N + 4.114341569402919058249 * Article169.Next75A17.base N -
      (1.5609229 * Article169.Next75A17.fee N 14 +
       2.9750086 * Article169.Next75A17.fee N 15 +
       5.0943396 * Article169.Next75A17.fee N 16 +
       4.8490566 * Article169.Next75A17.fee N 17 +
       1.3895848 * cellErr N 1 4 +
       4.3663348 * cellErr N 1 5 +
       3.9708548 * cellErr N 1 6 +
       2.0632148 * cellErr N 2 4 +
       3.6584648 * cellErr N 2 5 +
       4.4536701 * cellErr N 1 7 +
       3.4953048 * cellErr N 2 6 +
       4.449647 * cellErr N 0 8 +
       4.2512648 * cellErr N 1 8 +
       0.2912108 * cellErr N 1 3 +
       0.7495548 * cellErr N 2 3 +
       4.2441534 * cellErr N 0 9 +
       4.5622648 * cellErr N 1 9 +
       4.1739848 * cellErr N 0 10) ≤ A86N17.reserve N := by
  unfold A86N17.reserve
  have h4 := cell hn he 4 (by decide)
  have h5 := cell hn he 5 (by decide)
  have h6 := cell hn he 6 (by decide)
  have h7 := cell hn he 7 (by decide)
  have h8 := cell hn he 8 (by decide)
  have h9 := cell hn he 9 (by decide)
  have h10 := cell hn he 10 (by decide)
  norm_num [unit,price,List.getD] at h4 h5 h6 h7 h8 h9 h10
  have hf := Article169.A81N17.cell_nn N
  linarith only [h4,h5,h6,h7,h8,h9,h10,hf 0 8,hf 0 9,hf 0 10,
    fee_nn N 14,fee_nn N 15,fee_nn N 16,fee_nn N 17,scale_ge hn,P13.hpos (above hn),
    Article169.A80N17.mix14 hn he,Article169.A80N17.mix15 hn he,
    Article169.A80N17.mix16 hn he,Article169.A80N17.mix24 hn he,Article169.A80N17.mix25 hn he,
    Article169.A81N17.mix17 hn he,Article169.A81N17.mix26 hn he,
    Article169.A81N17.mix18 hn he,Article169.A81N17.mix13 hn he,
    Article169.A81N17.mix23 hn he,Article169.A81N17.mix19 hn he]

#print axioms reserve_price

/- Carry both remaining cells through A93N09's mixed account, retaining
all the pre-existing credits and without summing alternative count bounds. -/
open A85N12 (Account)
open B90N11 (root singleton_price joint_error)
open A86N17 (pairCredit splitSaving saved)
open private Article169.A86N17.local_loss from A86N17
open A78N17 (price00 plus00 plus_nonneg)
open private Article169.Next75A17.base Article169.Next75A17.base_id Article169.Next75A17.full
  Article169.Next75A17.together from Next75A17
open private
  Article169.A77N17.new11 Article169.A77N17.new12 Article169.A77N17.new22 from A77N17
open Next75A17 (pairErr tripleErr pureErr cap)
open B76N17 (singleErr)
set_option maxHeartbeats 70000000
open private Article169.Side75A17.side_explicit_local Article169.Side75A17.tri01_local
  Article169.Side75A17.tri10_local Article169.Side75A17.cube1_local Article169.Side75A17.tri12_local
  Article169.Side75A17.tri20_local Article169.Side75A17.tri21_local from Side75A17

open A79N17 (singleCredit singleCredit_nonneg single_price)
open A80N17 (wideErr)

def gain (N : ℕ) := 0.000035461406 * scale N

private theorem biasedCore (a : Account N) (hn : threshold ≤ N) (he : Even N) :
    12.758180248258189173989400000 * Article169.Next75A17.base N +
      (12.575244644392431390981935312 / 3) * (T09.X N * Q11.density (small N ordinary)) +
      A86N17.rest N + singleCredit N + pairCredit N +
      5.8856815 * A78N06.tripleSlack N + 23.3191542 * plus00 N + 11.6595771 * A93N09.excess N + gain N + 18 * A85N12.hard a - 14.8301887 * singleErr N +
      15.5470187 * (Next75A17.cap N - Base58.triples N) + 12.7028799 * pureErr N -
      18.00000000000018 * A85N12.full a - 11.6603773 * wideErr N - 18.5885614 * tripleErr N ≤ Budget64.S N := by
  have h00 : 0.01651472386280223624 * (T09.X N * Q11.density (small N ordinary)) + 2 * plus00 N + A93N09.excess N -
      Article169.Next75A17.fee N 0 ≤ ∑ p ∈ V20.survivors N, ((Anchor57.start N p).card.choose 2 : ℝ) :=
    by change _ ≤ BQ16.diag N 0; unfold A93N09.excess benchmark; exact le_of_eq (by ring)
  have h1 := cell hn he 1 (by decide)
  have h2 := cell hn he 2 (by decide)
  norm_num [unit,price,List.getD] at h1 h2
  unfold gain
  unfold Next75A17.cap Budget64.S pairCredit A78N06.tripleSlack A86N17.rest
  rw [← BP16.ledger hn, R64A01.price hn]
  linarith only [reserve_price hn he, h00,
    h1,h2,fee_nn N 1,fee_nn N 4,scale_ge hn,P13.hpos (above hn),
    Article169.A77N17.new11 hn he, Article169.A77N17.new12 hn he, Article169.A77N17.new22 hn he,
    Article169.Side75A17.side_explicit_local hn he, Article169.Side75A17.tri01_local hn he, Article169.Side75A17.tri10_local hn he,
    Article169.Side75A17.cube1_local hn he, Article169.Side75A17.tri12_local hn he, Article169.Side75A17.tri20_local hn he, Article169.Side75A17.tri21_local hn he,
    root a hn he, singleton_price hn he, Article169.Next75A17.full hn he,
    Article169.A86N17.local_loss N]

/-- The separate charges expose both actual errors and the pure-triple credit. -/
theorem biased (a : Account N) (hn : threshold ≤ N) (he : Even N) :
    66.841536565607714400 * (H N + 0.999999999999 * (H N / log N)) +
      A86N17.rest N + singleCredit N + pairCredit N +
      5.8856815 * A78N06.tripleSlack N + 23.3191542 * plus00 N + 11.6595771 * A93N09.excess N + gain N + 18 * A85N12.hard a - 14.8301887 * singleErr N +
      15.5470187 * (Next75A17.cap N - Base58.triples N) + 12.7028799 * pureErr N -
      18.00000000000018 * A85N12.full a - 11.6603773 * wideErr N - 18.5885614 * tripleErr N ≤ Budget64.S N := by
  have h := biasedCore a hn he
  have hid := Article169.Next75A17.base_id N
  linarith only [h, hid, D89N01.Density.base_tight hn he, P13.hpos (above hn),
    div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)]


theorem settled (a : Account N) (hn : threshold ≤ N) (he : Even N) :
    66.841536565607714400 * (H N + 0.999999999999 * (H N / log N)) + saved N + 11.6595771 * A93N09.excess N + gain N -
      1.050416636802e-10 * H N - 18.00000000000018 * A85N12.full a -
      3.432700200000214327002 * A85N12.hard a ≤ Budget64.S N := by
  unfold saved splitSaving
  linarith only [biased a hn he,joint_error a hn he,P13.hpos (above hn)]

theorem signed (hn : threshold ≤ N) (he : Even N) :
    66.841536565495886736 * H N + 66.841536565540872863 * (H N / log N) +
      saved N + 11.6595771 * A93N09.excess N + gain N < Budget64.S N := by
  obtain ⟨a,ha⟩ := A88N12.full_account hn he
  have ht := settled a hn he
  have hm : A85N12.hard a ≤ Bias79.error N (modulus a.B) a.Y := by
    unfold A85N12.hard Bias79.hard Bias79.error
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => abs_nonneg _
  unfold A85N12.full at ht
  have hp := P13.hpos (above hn)
  linarith only [ht,ha,hm,hp,div_nonneg hp.le (log_natCast_nonneg N)]

open Angle Tables Pricing
open Budget64 (rowFee edgeFee)
open A93N10 (defect hits)
theorem pooled (hn : threshold ≤ N) (he : Even N) :
    66.841549769099939179 * H N + 66.841549769249988389 * (H N / log N) +
      23.3191542 * A78N17.plus00 N + A93N09.gain N + gain N < Budget64.S N := by
  have hs : 0 ≤ B76N17.singleErr N := sum_nonneg fun _ _ => abs_nonneg _
  have h := signed hn he
  unfold A86N17.saved at h
  unfold A93N09.gain
  linarith only [h,A86N17.rest_nn hn,hs,A79N17.singleCredit_nonneg N,
    A86N17.pairCredit_nonneg N,A93N03.slack hn he,A93N03.pure_slack hn he,
    P13.hpos (above hn),div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)]
theorem floor (hn : threshold ≤ N) (he : Even N) :
    (R - 18 * Pooled92.fee N) * H N + Rows93.gain N + gain N < Budget64.S N := by
  have hp := P13.hpos (above hn)
  have h : (R - 18 * Pooled92.fee N) * H N =
      (R - 18 * 1.528047395792079529) * H N + Pooled92.saved N := by
    unfold Pooled92.fee
    field_simp [hp.ne']
    ring
  rw [h]
  unfold R Pooled92.saved Rows93.gain A93N03.gain
  linarith only [pooled hn he,hp]

theorem rows (hn : threshold ≤ N) (he : Even N) :
    Joint.Pooled N (Rows93.fee N - gain N / H N / 18) ∧
    rowFee N < Rows93.fee N - gain N / H N / 18 := by
  have hp := P13.hpos (above hn)
  have hx : R - 18 * Pooled92.fee N < (Budget64.S N - Rows93.gain N - gain N) / H N := by
    rw [lt_div_iff₀ hp]
    linarith only [floor hn he]
  rw [sub_div,sub_div] at hx
  have ht : rowFee N < Rows93.fee N - gain N / H N / 18 := by
    unfold rowFee Rows93.fee
    linarith only [hx]
  exact ⟨(Budget64.exact_rows hn _).mpr ht.le,ht⟩

theorem margin (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N + (Rows93.cap N + gain N - Top.total N) / 18 < (D b170 N:ℝ) := by
  have hp := P13.hpos (above hn)
  have ht := Ledger65.invariant N false
  unfold Sharp54.bill at ht
  have hu := Pricing.to_upper hn ((Budget64.exact_edge hn _).mpr (le_refl (edgeFee N)))
  have heq : edgeFee N * H N = Pooled92.estimate N * H N + defect N - (hits N).card := by
    rw [A93N10.edge_exact hn,add_mul,div_mul_cancel₀ _ hp.ne',add_sub_assoc]
  unfold Rows93.cap Pooled92.cap Pooled92.room
  linarith only [ht,floor hn he,hu,heq,Ledger65.balance hn false,hp]

#print axioms pooled
#print axioms rows
#print axioms margin
end Pool
open Angle Tables Pricing

/-- The numerical form uses only the proved part of the diagonal credit. -/
theorem credit_floor (hn : threshold ≤ N) :
    A93N09.excess N / 3 ≤ Best93.credit N := by
  have hs : 0 ≤ B76N17.singleErr N := sum_nonneg fun _ _ => abs_nonneg _
  have ht : 0 ≤ Next75A17.tripleErr N := sum_nonneg fun _ _ => abs_nonneg _
  have hw : 0 ≤ A93N20.wingGain N := add_nonneg (A92N16.recovery_nn hn _ _) (A93N20.gain_nn _ _)
  have hx : 0 ≤ A93N20.tailGain N := A93N20.gain_nn _ _
  unfold Best93.credit Best93.reserve Best93.anchorCredit
  linarith only [Best92.reserve_nn hn,hs,ht,
    div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N),Union92.crowded_le hn,hx,hw,
    A92N05.credit_nn hn (E90N02.S N),B90N05.paid_nn N Y,Nat.cast_nonneg (α:=ℝ) (spare N).card]

theorem chen (hn : threshold ≤ N) (he : Even N) :
    0.76655402099718 * H N < (D12 N:ℝ) := by
  have h := signed hn he
  unfold bonus at h
  linarith only [h,credit_floor hn,(diagonal_gain hn he).1,scale_ge hn,P13.hpos (above hn)]

theorem fixed_rows (hn : threshold ≤ N) (he : Even N) :
    Joint.Pooled N 1.528045072081927 ∧
      Budget64.rowFee N < 1.528045072081927 ∧
      66.841587972405939179 * H N < Budget64.S N := by
  have hp := P13.hpos (above hn)
  have hx := Pool.pooled hn he
  unfold Pool.gain at hx
  have hu : 66.841587972405939179 * H N < Budget64.S N := by
    linarith only [hx,(diagonal_gain hn he).2,A78N17.plus_nonneg N,scale_ge hn,
      div_nonneg hp.le (log_natCast_nonneg N)]
  have hf : Budget64.rowFee N < 1.528045072081927 := by
    unfold Budget64.rowFee R
    linarith only [(lt_div_iff₀ hp).mpr hu]
  exact ⟨(Budget64.exact_rows hn _).mpr hf.le,hf,hu⟩

/-- Three compatible alternatives. The maximum avoids using any cell
twice in a single count. -/
theorem joint (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N +
      max ((Rows93.cap N + Pool.gain N - Top.total N) / 18)
        (max ((Overlap93.limit N + 2 * bonus N - A90N09.Joint.mass N * (box N).card) / 2)
          ((Close93.fourth N + rest N + 8 * bonus N - pairWave N 4) / 8)) <
      (D b170 N:ℝ) := by
  rw [add_max,add_max,max_lt_iff,max_lt_iff]
  refine ⟨Pool.margin hn he,?_,?_⟩
  · unfold Overlap93.limit
    linarith only [margin hn he]
  · have hw := wave hn he
    unfold gap at hw
    linarith only [hw]

#print axioms bonus_pos
#print axioms chen
#print axioms fixed_rows
#print axioms joint
end Article169.A94N09
