import Close88
import A88N12
import A88N17
import A88N04

/-! Retain the actual pair fee. For the four-prime peak, specialize
the completed switch of A88N04 to a second-coordinate mask: a peak
forces each of the three large factors to have exponent at least
.29265. This restriction is imposed before summing the volume.
The spectral calculations below adapt A88N04 to this mask, keeping
the original anchor interval and the original non-unit correction. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 6000000
open scoped Classical
namespace Article169.B89N17
namespace Peak
open Finset Real Base59 Sift Charge55 Wider51
open A86N09 (z cutPrimes radius weight support transfer mass response)
open Product85 (payment moduli w U largeMod)
open GoldbachBelowTwo.Sieve GoldbachBelowTwo.Sieve.Linear
  GoldbachBelowTwo.Lower170 GoldbachBelowTwo.Lower170.Wire
attribute [local irreducible] Mertens52.start Mertens52.eps
variable {N p q r m : ℕ} {x : ℕ × ℕ}
open A85N11 (adjusted)
open V04 (size)
open LeanLab.PNTPort BV
open A80N05 (Pair atMod)

open C86N04 (peak)
open A88N04 (base top anchors outer region big_anchor big_outer anchor_prime
  atom kernel hit test test_eq test_nn payment_eq prime_eq completed major scale scale_pos
  pref short_sum)
def tailCost (N : ℕ) := ∑ p ∈ peak N, adjusted N p
def price (N m : ℕ) : ℝ :=
  if 0.17615 ≤ A88N04.price N m then A88N04.price N m else 0

theorem price_bounds (N m : ℕ) : 0 ≤ price N m ∧ price N m ≤ 1 := by
  unfold price
  split
  · exact A88N04.price_bounds N m
  exact ⟨le_rfl,zero_le_one⟩

theorem factor (hn : threshold ≤ N) (hp : p ∈ peak N) :
    p.Prime ∧ ∃ x ∈ region N, N - x.1*x.2 = p ∧ adjusted N p ≤ price N x.2 := by
  obtain ⟨ht,hp'⟩ := mem_filter.mp hp
  obtain ⟨h,x,hx,heq,hw⟩ := A88N04.factor hn ht
  exact ⟨h,x,hx,heq,by rw [price,ite_eq_left (hp'.trans hw)]; exact hw⟩

def leftMask (N r : ℕ) : ℂ := if r ∈ anchors N then 1 else 0
def rightMask (N m : ℕ) : ℂ := if m ∈ outer N then price N m else 0
def twist (N : ℕ) {q : ℕ} (χ : DirichletCharacter ℂ q) :=
  ∑ x ∈ region N, (price N x.2:ℂ) * χ ((x.1*x.2:ℕ):ZMod q)

theorem exact_twist (hn : threshold ≤ N) {q : ℕ} (χ : DirichletCharacter ℂ q) :
    Product85.cut (leftMask N) (rightMask N) N (w N) χ = twist N χ := by
  have sub : anchors N ⊆ Ioc (w N) N := by
    intro r h
    have hN : (1:ℝ)<N := by exact_mod_cast (show 1<N from above hn)
    refine mem_Ioc.mpr ⟨big_anchor hn h, (mem_Ioc.mp (mem_filter.mp h).1).2.trans ?_⟩
    exact Nat.floor_le_of_le (rpow_le_self_of_one_le hN.le (by norm_num))
  have sub' : outer N ⊆ Ioc (w N) (w N+N) := fun _ h =>
    mem_Ioc.mpr ⟨big_outer hn h,(mem_Icc.mp (mem_filter.mp h).1).2.trans (Nat.le_add_left _ _)⟩
  unfold Product85.cut twist region
  rw [Nat.floor_natCast, sum_filter]
  let F (p : ℕ × ℕ) := Product85.term (leftMask N) (rightMask N) N χ p.1 p.2
  have eq : (∑ p ∈ Ioc (w N) N ×ˢ Ioc (w N) (w N+N), F p) =
      ∑ t ∈ Ioc (w N) N, ∑ r ∈ Ioc (w N) (w N+N), Product85.term (leftMask N) (rightMask N) N χ t r := by
    rw [sum_product]
  rw [← eq]
  have h := sum_subset (product_subset_product sub sub') (f := F) (by
    rintro ⟨r,t⟩ _ h
    simp only [mem_product] at h
    by_cases hr : r ∈ anchors N
    · have ht : t ∉ outer N := fun ht => h ⟨hr,ht⟩
      simp [F,Product85.term,rightMask,ht]
    · simp [F,Product85.term,leftMask,hr])
  refine h.symm.trans (sum_congr rfl ?_)
  rintro ⟨r,t⟩ hp
  obtain ⟨hr,ht⟩ := mem_product.mp hp
  simp [F,Product85.term,leftMask,rightMask,hr,ht]
  rw [← Nat.cast_mul]
  simp only [Nat.cast_le]

theorem tail (hn : threshold ≤ N) (he : Even N) :
    largeMod N (fun p => ‖twist N p.2‖) ≤ (N:ℝ) / (10^25 * log N ^ 4) := by
  have hf : ∀ r, ‖leftMask N r‖ ≤ 1 := by intro r; unfold leftMask; split <;> simp
  have hg : ∀ m, ‖rightMask N m‖ ≤ 1 := by
    intro m
    unfold rightMask
    split
    · simpa [Complex.norm_real,Real.norm_eq_abs, abs_of_nonneg (price_bounds N m).1] using
        (price_bounds N m).2
    · simp
  have h := Product85.weight hn he _ _ hf hg
  simp_rw [exact_twist hn] at h
  exact h

def total (N : ℕ) := ∑ x ∈ region N, price N x.2 * completed N x

theorem switched (hn : threshold ≤ N) :
    scale * tailCost N ≤ (z N:ℝ) + 1 + total N := by
  let S := (peak N).filter fun p => z N < p
  have hs : S ⊆ peak N := filter_subset _ _
  let f (p : ℕ) := scale * adjusted N p
  have ht : ∑ p ∈ peak N \ S, f p ≤ (z N:ℝ) + 1 := by
    have hsub : peak N \ S ⊆ range (z N + 1) := by
      intro p hp
      obtain ⟨hp,h⟩ := mem_sdiff.mp hp
      exact mem_range.mpr (Nat.lt_succ_of_le (le_of_not_gt (fun h' => h (mem_filter.mpr ⟨hp,h'⟩))))
    have h1 : ∑ p ∈ peak N \ S, f p ≤ ∑ _p ∈ peak N \ S, (1:ℝ) := by
      refine sum_le_sum fun p hp => ?_
      obtain ⟨_,x,hx,_,hb⟩ := factor hn (mem_sdiff.mp hp).1
      exact (mul_le_of_le_one_left (show 0 ≤ adjusted N p by linarith only [(mem_filter.mp (mem_sdiff.mp hp).1).2])
        (show scale ≤ 1 by norm_num [scale])).trans (hb.trans (price_bounds _ _).2)
    refine h1.trans ?_
    simpa only [sum_const,nsmul_eq_mul,mul_one,card_range,Nat.cast_add,Nat.cast_one] using
      (Nat.cast_le (α:=ℝ)).mpr (card_le_card hsub)
  rw [tailCost,mul_sum]
  change ∑ p ∈ peak N, f p ≤ _
  rw [← sum_sdiff hs]
  refine add_le_add ht ?_
  have hex (p : ℕ) (hp : p ∈ S) := (factor hn (hs hp)).2
  choose! g hmem hback hprice using hex
  have hinj : Set.InjOn g S := by
    intro p hp t ht heq
    exact (hback p hp).symm.trans (by rw [heq,hback t ht])
  have hsub : S.image g ⊆ region N := by
    intro x hx
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    exact hmem p hp
  unfold total
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub fun x hx _ =>
    mul_nonneg (price_bounds _ _).1 ((mul_nonneg scale_pos.le (test_nn hn _)).trans (major hn hx)))
  rw [sum_image hinj]
  refine sum_le_sum fun p hp => ?_
  have hx := hmem p hp
  have hh := (mem_filter.mp hx).2
  have he : test N (N-(g p).1*(g p).2) = 1 := by
    rw [test_eq hn,← payment_eq hn (x:=g p) hh]
    exact prime_eq hn hh (by rw [hback p hp]; exact (factor hn (hs hp)).1)
      (by rw [hback p hp]; exact (mem_filter.mp hp).2)
  have hv := major hn hx
  rw [he,mul_one] at hv
  rw [show f p = adjusted N p * scale from mul_comm _ _]
  exact mul_le_mul (hprice p hp) hv scale_pos.le (price_bounds _ _).1
def volume (N : ℕ) := ∑ x ∈ region N, price N x.2
def proj (N : ℕ) (t : Pair) := ((starRingEnd ℂ) (t.2 N) * twist N t.2).re
def low (N q : ℕ) := ∑ t ∈ atMod (capN N) q, if U N < t.1 then 0 else proj N t
def bias (N : ℕ) := ∑ q ∈ moduli N, weight N q / (q.totient:ℝ) * low N q

theorem proj_eq (N : ℕ) (t : Pair) :
    proj N t = ∑ x ∈ region N, price N x.2 * atom N (x.1*x.2) t := by
  unfold proj twist atom
  rw [mul_sum,Complex.re_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_left_comm,Complex.re_ofReal_mul]

theorem spectral (N : ℕ) :
    total N = ∑ q ∈ moduli N, weight N q / (q.totient:ℝ) *
      (volume N + ∑ t ∈ atMod (capN N) q, proj N t) := by
  unfold total completed
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun q _ => ?_
  have h : volume N + ∑ t ∈ atMod (capN N) q, proj N t =
      ∑ x ∈ region N, price N x.2 * kernel N (x.1*x.2) q := by
    simp_rw [proj_eq]
    rw [sum_comm,volume,← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [kernel,mul_add,mul_one,mul_sum]
  rw [h,mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem proj_le (N : ℕ) (t : Pair) : |proj N t| ≤ ‖twist N t.2‖ := by
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul,Complex.norm_conj]
  exact mul_le_of_le_one_left (norm_nonneg _) (t.2.norm_le_one _)

theorem truncate (hn : threshold ≤ N) (he : Even N) :
    total N ≤ mass N * volume N + bias N + (N:ℝ) / (10^25 * log N ^ 4) := by
  refine le_trans ?_ (add_le_add le_rfl (tail hn he))
  have hsub : ∑ q ∈ moduli N, (q.totient:ℝ)⁻¹ *
        ∑ t ∈ atMod (capN N) q, (if U N < t.1 then ‖twist N t.2‖ else 0) ≤
        largeMod N (fun t => ‖twist N t.2‖) := by
    apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    intro q _ _
    exact mul_nonneg (by positivity) (sum_nonneg fun t _ => by split <;> positivity)
  refine le_trans ?_ (add_le_add le_rfl hsub)
  rw [spectral,mass,bias,sum_mul,← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun q _ => ?_
  rw [mul_add,add_assoc]
  refine add_le_add le_rfl ?_
  rw [low,mul_sum,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun t _ => ?_
  by_cases ht : U N < t.1
  · simp only [ht,ite_true,mul_zero,zero_add]
    refine (le_abs_self _).trans ?_
    rw [abs_mul,abs_div,abs_of_nonneg (Nat.cast_nonneg q.totient : (0:ℝ) ≤ q.totient),div_eq_mul_inv]
    exact mul_le_mul (mul_le_of_le_one_left (by positivity) (A86N09.unit N q))
      (proj_le N t) (abs_nonneg _) (by positivity)
  simp [ht]

theorem regroup (N : ℕ) :
    bias N = ∑ x ∈ A86N09.conductors N, response N x.1 * proj N x := by
  unfold bias low atMod
  simp only [sum_filter,mul_sum]
  rw [sum_comm,A86N09.conductors,sum_filter]
  refine sum_congr rfl fun x _ ↦ ?_
  by_cases hc : (x.1:ℝ) ≤ Product85.U N
  · have eq : (∑ q ∈ moduli N, weight N q / (q.totient:ℝ) *
        (if x.1 ∣ q then (if Product85.U N < x.1 then 0 else proj N x) else 0)) =
        response N x.1 * proj N x := by
      rw [response,sum_mul]
      refine sum_congr rfl fun q _ ↦ ?_
      by_cases hd : x.1 ∣ q <;> simp [hd,not_lt.mpr hc]
    rw [eq]
    by_cases hd : x.1 ∈ A86N09.factors N
    · rw [ite_eq_left ⟨hc,hd⟩]
    simp [hd,A86N09.response_zero hd]
  simp [hc,not_le.mp hc]

theorem estimate (hn : threshold ≤ N) (he : Even N) :
    scale * tailCost N ≤ 8.001617521 * CN N / log N * volume N +
      (∑ t ∈ A86N09.conductors N, response N t.1 * proj N t) + H N / 10^24 := by
  have hv : 0 ≤ volume N := sum_nonneg fun _ _ => (price_bounds _ _).1
  rw [← regroup]
  linarith only [switched hn,truncate hn he,A86N09.endpoints hn,A86N09.distribution_cost hn,
    P13.hpos (above hn),mul_le_mul_of_nonneg_right (A86N09.mass_bound hn he) hv]
open Product86 (exceptionSet)
variable {t : Pair}
theorem split_twist (N : ℕ) (χ : DirichletCharacter ℂ q) :
    twist N χ = ∑ m ∈ outer N, (price N m:ℂ) * χ m * pref N χ (N/m) := by
  unfold twist region
  rw [sum_filter,sum_product,sum_comm]
  apply sum_congr rfl
  intro m hm
  have h0 : 0 < m := (mem_Icc.mp (mem_filter.mp hm).1).1
  rw [pref,sum_filter,mul_sum]
  refine sum_congr rfl fun r _ => ?_
  simp only [Nat.le_div_iff_mul_le h0,Nat.cast_mul,map_mul,mul_ite,mul_zero]
  split <;> ring

theorem character (hn : threshold ≤ N) (ht : t ∈ A80N05.low N N)
    (he : t ∉ exceptionSet N) :
    ‖twist N t.2‖ ≤ 10^8 * (N:ℝ) / log N ^ 12 := by
  have hL := Sector.at_tower hn
  have hl : 0 < log N := by linarith only [hL]
  have hs : ∑ m ∈ outer N, (m:ℝ)⁻¹ ≤ 1 + log N := by
    have h := harmonic_le_one_add_log N
    rw [harmonic_eq_sum_Icc] at h
    simp only [Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] at h
    exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)).trans h
  rw [split_twist]
  refine (norm_sum_le _ _).trans (le_trans ?_
    ((mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 10^7 * (N:ℝ) / log N ^ 13)).trans ?_))
  · rw [mul_sum]
    apply sum_le_sum
    intro m hm
    have hm0 : (0:ℝ) < m := Nat.cast_pos.mpr (mem_Icc.mp (mem_filter.mp hm).1).1
    rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (price_bounds _ _).1]
    have hp : price N m * ‖t.2 m‖ ≤ 1 :=
      (mul_le_of_le_one_right (price_bounds _ _).1 (t.2.norm_le_one _)).trans (price_bounds _ _).2
    refine (mul_le_of_le_one_left (norm_nonneg _) hp).trans ((short_sum hn ht he _).trans ?_)
    have hd : ((N/m:ℕ):ℝ) ≤ N / (m:ℝ) := (le_div_iff₀ hm0).mpr (by exact_mod_cast Nat.div_mul_le_self N m)
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hd (by norm_num)) (by positivity)).trans_eq
      (by ring)
  · have hne : (0:ℝ) < N := Nat.cast_pos.mpr (zero_lt_one.trans (above hn))
    field_simp
    linarith only [hL]
/- Apply A86N20's primitive count to the new weighted twist. -/
namespace Short
open A80N05 (active)
variable {T : Finset Pair}
def ordinary (N : ℕ) (T : Finset Pair) (p : Pair) : ℝ :=
  if U N < p.1 then 0 else if p ∈ T then 0 else ‖twist N p.2‖

def fee (N : ℕ) (T : Finset Pair) (q : ℕ) :=
  (q.totient:ℝ)⁻¹ * ∑ p ∈ atMod (capN N) q, ordinary N T p

lemma ordinary_nn (N : ℕ) (T : Finset Pair) (p : Pair) : 0 ≤ ordinary N T p := by
  unfold ordinary
  split_ifs <;> positivity

lemma fee_nn (N : ℕ) (T : Finset Pair) (q : ℕ) : 0 ≤ fee N T q :=
  mul_nonneg (by positivity) (sum_nonneg fun p _ => ordinary_nn N T p)

/-- The primitive weight is at most one half of the *linear* cutoff.
In particular there is no second factor of U from counting characters. -/
theorem primitive (he : Even N)
    (h : ∀ p ∈ A80N05.low N N, p ∉ T → ‖twist N p.2‖ ≤ 10^8 * (N:ℝ) / log N ^ 12) :
    ∑ p ∈ active N, ordinary N T p / p.1.totient ≤
      (10^8 * (N:ℝ) / log N ^ 12) * (U N / 2) := by
  have hu : 0 ≤ U N := (by unfold U; have := log_natCast_nonneg N; positivity)
  have hw : ∑ p ∈ A80N05.low N N, (p.1.totient:ℝ)⁻¹ ≤ U N / 2 :=
    (A80N05.low_weight he N).trans (div_le_div_of_nonneg_right
      (Nat.floor_le hu) (by norm_num))
  have hlow : A80N05.low N N ⊆ active N := filter_subset _ _
  rw [← sum_subset hlow (f := fun p : Pair => ordinary N T p / p.1.totient)
    (fun p hp hnot => by
      have hhi : U N < p.1 := lt_of_not_ge fun hc => hnot (mem_filter.mpr ⟨hp,hc⟩)
      simp [ordinary,hhi])]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hw (by positivity))
  rw [mul_sum]
  refine sum_le_sum fun p hp => ?_
  rw [div_eq_mul_inv]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  unfold ordinary
  split_ifs with _ ht
  · positivity
  · positivity
  exact h p hp ht

/-- All moduli of the original slice, including those later excluded
by the smoothness restriction. -/
theorem ordinary_sharp (hn : threshold ≤ N) (he : Even N)
    (h : ∀ p ∈ A80N05.low N N, p ∉ T → ‖twist N p.2‖ ≤ 10^8 * (N:ℝ) / log N ^ 12) :
    ∑ q ∈ slice N, fee N T q ≤ 0.1620105 * 10^38 * (N:ℝ) / log N ^ 4 := by
  have hl : 0 < log N := by linarith only [Grid80.tall hn]
  refine (A80N05.weight_sum hn he (ordinary N T) (ordinary_nn N T)).trans
    ((mul_le_mul_of_nonneg_left (primitive he h) (by positivity)).trans_eq ?_)
  unfold U
  field_simp
  ring

private theorem log_large (hn : threshold ≤ N) : 10^140 ≤ log N := by
  have h : 10^140 ≤ E 6 14000 := by
    refine le_trans ?_ ((P20.steps 14000 (by decide)).monotone (show 1 ≤ 6 by decide))
    change 10^140 ≤ E (0+1) 14000
    rw [E_step]
    exact Nat.pow_le_pow_right (by decide) (show 140 ≤ 14000 by decide)
  exact (show (10:ℝ)^140 ≤ E 6 14000 by exact_mod_cast h).trans (Level79.tower hn)

theorem ordinary_total (hn : threshold ≤ N) (he : Even N)
    (h : ∀ p ∈ A80N05.low N N, p ∉ T → ‖twist N p.2‖ ≤ 10^8 * (N:ℝ) / log N ^ 12) :
    ∑ q ∈ slice N, fee N T q ≤ (N:ℝ) / (10^102 * log N ^ 3) := by
  have hl : 0 < log N := by linarith only [Grid80.tall hn]
  refine (ordinary_sharp hn he h).trans ?_
  field_simp
  linarith only [mul_le_mul_of_nonneg_right (log_large hn) (Nat.cast_nonneg (α:=ℝ) N),
    Nat.cast_nonneg (α:=ℝ) N]

/-- Only the exact projections from the prescribed exceptional set remain. -/
def exrow (N : ℕ) (T : Finset Pair) (q : ℕ) :=
  ∑ p ∈ A80N05.low N N ∩ T, if p.1 ∣ q then proj N p else 0
theorem row_eq (hq : q ∈ slice N) (T : Finset Pair) :
    exrow N T q = ∑ p ∈ atMod (capN N) q,
      if U N < p.1 then 0 else if p ∈ T then proj N p else 0 := by
  have hs : ((A80N05.low N N ∩ T).filter fun p => p.1 ∣ q) =
      (atMod (capN N) q).filter fun p => ¬ U N < p.1 ∧ p ∈ T := by
    ext p
    simp only [mem_filter,mem_inter,atMod,A80N05.low,A80N05.active,not_lt,U]
    exact ⟨fun ⟨⟨⟨⟨hp,_⟩,hs⟩,ht⟩,hd⟩ => ⟨⟨hp,hd⟩,hs,ht⟩,
      fun ⟨⟨hp,hd⟩,hs,ht⟩ => ⟨⟨⟨⟨hp,Nat.Coprime.of_dvd_left hd
        (mem_filter.mp hq).2⟩,hs⟩,ht⟩,hd⟩⟩
  rw [exrow,← sum_filter,hs,sum_filter]
  refine sum_congr rfl fun p _ => ?_
  by_cases hp : U N < p.1 <;> simp [hp]


theorem remove_regular (hn : threshold ≤ N) (he : Even N) :
    bias N ≤ (∑ t ∈ exceptionSet N, response N t.1 * proj N t) + H N / 10^241 := by
  have hoff := ordinary_total hn he (T:=exceptionSet N) (fun _ ht hx => character hn ht hx)
  have hfee : ∑ q ∈ moduli N, fee N (exceptionSet N) q ≤ H N / 10^241 :=
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => fee_nn _ _ _)).trans
      (hoff.trans (A86N20.error_H hn))
  have hsub : exceptionSet N ⊆ A80N05.low N N := filter_subset _ _
  rw [← inter_eq_right.mpr hsub]
  refine le_trans ?_ (add_le_add le_rfl hfee)
  unfold bias response
  simp only [sum_mul]
  rw [sum_comm (s:=A80N05.low N N ∩ exceptionSet N), ← sum_add_distrib]
  refine sum_le_sum fun q hq => ?_
  have hsum : (∑ t ∈ A80N05.low N N ∩ exceptionSet N,
      (if t.1 ∣ q then weight N q / (q.totient:ℝ) else 0) * proj N t) =
      weight N q / (q.totient:ℝ) * exrow N (exceptionSet N) q := by
    rw [exrow,mul_sum]
    exact sum_congr rfl fun t _ => by split <;> simp
  rw [hsum,row_eq (mem_filter.mp hq).1,low,fee,mul_sum,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun t _ => ?_
  by_cases ht : U N < t.1
  · simp [ordinary,ht]
  by_cases he' : t ∈ exceptionSet N
  · simp [ordinary,ht,he']
  simp only [ordinary,ht,he',ite_false,mul_zero,zero_add]
  refine (le_abs_self _).trans ?_
  rw [abs_mul,abs_div,abs_of_nonneg (Nat.cast_nonneg q.totient : (0:ℝ) ≤ q.totient),div_eq_mul_inv]
  exact mul_le_mul (mul_le_of_le_one_left (by positivity) (A86N09.unit N q))
    (proj_le N t) (abs_nonneg _) (by positivity)
end Short

theorem volume_nn (N : ℕ) : 0 ≤ volume N := sum_nonneg fun _ _ => (price_bounds _ _).1

theorem norm_le_volume (N : ℕ) (t : Pair) : |proj N t| ≤ volume N := by
  refine (proj_le N t).trans ((norm_sum_le _ _).trans (sum_le_sum fun x _ => ?_))
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (price_bounds _ _).1]
  exact mul_le_of_le_one_right (price_bounds _ _).1 (t.2.norm_le_one _)

theorem exceptional (hn : threshold ≤ N) (he : Even N) :
    (∑ t ∈ exceptionSet N, response N t.1 * proj N t) ≤
      (8.001617521 * (1 / 10^40)) * CN N / log N * volume N := by
  have hc : 0 ≤ CN N := by linarith only [Sector.cn N]
  have hl := log_natCast_nonneg N
  rcases (exceptionSet N).eq_empty_or_nonempty with h|⟨t,h⟩
  · rw [h,sum_empty]
    exact mul_nonneg (by positivity) (volume_nn _)
  obtain ⟨_,z,hz⟩ := mem_filter.mp h
  rw [Product86.single hn hz,sum_singleton]
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_mul (Product86.exceptional_mass hn he (Page81.large hn hz))
    (norm_le_volume N t) (abs_nonneg _) (by positivity)

theorem tail_bound (hn : threshold ≤ N) (he : Even N) :
    tailCost N ≤ 8.001617522 * CN N / log N * volume N + H N / 10^23 := by
  have hc : 0 ≤ CN N := by linarith only [Sector.cn N]
  have hl := log_natCast_nonneg N
  have hp := mul_nonneg (div_nonneg hc hl) (volume_nn N)
  have h := estimate hn he
  rw [← regroup,scale] at h
  have hexc := exceptional hn he
  simp only [mul_div_assoc, mul_assoc] at hexc h ⊢
  linarith only [h,Short.remove_regular hn he,hexc,hp,P13.hpos (above hn)]

#print axioms tail_bound

open C86N05 (strip W)
open private Article169.BG06.large from Route57.G06
variable {i j k : ℕ} {a b c d s u v t l : ℝ}

open A88N04 (L V P lastSet first second triples Tri val K den fiber Cert cost runway
  splitAt eps area)
open private Article169.A88N04.index Article169.A88N04.P_nn Article169.A88N04.step
  Article169.A88N04.finish Article169.A88N04.massW from A88N04

def sectionCost (N r : ℕ) := ∑ m ∈ outer N with r*m ≤ N, price N m
def selected (N r : ℕ) :=
  ((first N r).filter fun i => 0.29265 ≤ size N i).sigma fun i =>
    (second N r i).sigma (lastSet N r i)

/-- The smallest complementary factor must pay at most .00185.
Impose this filter before bounding the last-prime fibers. -/
private theorem start_row (hn : threshold ≤ N) (hr : r ∈ anchors N) :
    sectionCost N r ≤ runway N r 0.29265 := by
  let S := (outer N).filter fun m => r*m ≤ N ∧ 0 < price N m
  let f (x : Tri) := A88N04.P (size N x.1) (size N x.2.1)
  have he : sectionCost N r = ∑ m ∈ S, price N m := by
    symm
    refine sum_subset (fun m h => mem_filter.mpr ⟨(mem_filter.mp h).1,(mem_filter.mp h).2.1⟩) ?_
    intro m hm h
    exact le_antisymm (le_of_not_gt fun hp => h (mem_filter.mpr
      ⟨(mem_filter.mp hm).1,(mem_filter.mp hm).2,hp⟩)) (price_bounds _ _).1
  have ex (m : ℕ) (hm : m ∈ S) :
      ∃ x ∈ selected N r, val x = m ∧ price N m ≤ f x := by
    have hh := (mem_filter.mp hm).2.2
    have hcut : 0.17615 ≤ A88N04.price N m := by
      by_contra h
      rw [price,ite_eq_right h] at hh
      exact lt_irrefl _ hh
    rw [price,ite_eq_left hcut] at hh ⊢
    obtain ⟨x,hx,heq,hp⟩ := Article169.A88N04.index hn hr (mem_filter.mp hm).1
      (mem_filter.mp hm).2.1 hh
    have hl : 0.29265 ≤ size N x.1 := by
      have ht : A88N04.price N m ≤ size N x.1 - 0.1165 :=
        hp.trans (min_le_left _ _)
      linarith only [ht,hcut]
    exact ⟨x,mem_sigma.mpr ⟨mem_filter.mpr ⟨(mem_sigma.mp hx).1,hl⟩,
      (mem_sigma.mp hx).2⟩,heq,hp⟩
  choose! g hg hg' hf using ex
  have hi : Set.InjOn g S := fun m hm n hn h => (hg' m hm).symm.trans (by rw [h,hg' n hn])
  have hs : S.image g ⊆ selected N r := by
    intro x hx
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hx
    exact hg m hm
  rw [he]
  refine le_trans (b:=∑ x ∈ selected N r, f x) ?_ ?_
  · refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs (f:=f) ?_)
    · rw [sum_image hi]
      exact sum_le_sum hf
    intro x hx _
    obtain ⟨hi,h⟩ := mem_sigma.mp hx
    exact Article169.A88N04.P_nn (mem_filter.mp (mem_filter.mp hi).1).2.1 (mem_filter.mp (mem_sigma.mp h).1).2.1
  simp only [selected,runway,fiber,sum_sigma,f,sum_const,nsmul_eq_mul,le_refl]

/-- A single linear majorant works after clipping at .29265. -/
private theorem certificate (hu : u ≤ 0.134503)
    (hb : b ≤ 0.298335) (hs : 1-s+0.000000001 ≤ 3*b) :
    Cert s u 0.29265 b 0 1 12 0 := by
  intro x hx hy
  refine ⟨by norm_num,Or.inl rfl,?_⟩
  have hx' := hy.trans hb
  have hden : 0.023 ≤ x*x*(1-u-x-x) := by
    have hd : 0.268827 ≤ 1-u-x-x := by linarith only [hu,hx']
    exact le_trans (by norm_num) (mul_le_mul (mul_self_le_mul_self (by norm_num) hx)
      hd (by norm_num) (mul_nonneg (by linarith only [hx]) (by linarith only [hx])))
  unfold L
  rw [max_eq_left (by linarith only [hx])]
  unfold splitAt area den V eps
  linarith only [mul_le_mul_of_nonneg_right hden (sub_nonneg.mpr hy),
    mul_le_mul_of_nonneg_right hx' (sub_nonneg.mpr hy),
    mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr (by linarith only [hx] : 0.1165 ≤ x)),hx,hx',hy]

private theorem row_cap (hn : threshold ≤ N) (hr : r ∈ anchors N)
    (hs : s ≤ size N r) (hu : size N r ≤ u) (hub : u ≤ 0.134503)
    (ha : 0.29265 ≤ b) (hb : b ≤ 0.298335)
    (he : 1-s+0.000000001 ≤ 3*b) :
    runway N r 0.29265 ≤ K N r * (6*(b-0.29265+eps)^2) := by
  refine Article169.A88N04.step hn hr hs hu (by linarith only [hub]) (T:=0)
    (certificate hub hb he) (by norm_num) ha (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by linarith only []) ?_
  exact Article169.A88N04.finish hs (by linarith only [he])

def block (N : ℕ) (s : ℝ) := ∑ r ∈ anchors N with s ≤ size N r, sectionCost N r
private theorem advance (hn : threshold ≤ N) {R T F : ℝ} (hs : 0.1 ≤ s) (hu : s ≤ u)
    (hF : 0 ≤ F) (hh : ∀ r ∈ anchors N, s ≤ size N r → size N r ≤ u →
      runway N r 0.29265 ≤ K N r * F)
    (hc : cost s u * F + T ≤ R) (ht : block N u ≤ 1.00002 * ((N:ℝ)/log N) * T) :
    block N s ≤ 1.00002 * ((N:ℝ)/log N) * R := by
  let D := (anchors N).filter fun r => s ≤ size N r ∧ size N r < u
  have he : block N s = (∑ r ∈ D, sectionCost N r) + block N u := by
    have hd : Disjoint D ((anchors N).filter fun i => u ≤ size N i) :=
      disjoint_left.mpr fun i hi hj => (mem_filter.mp hi).2.2.not_ge (mem_filter.mp hj).2
    have eq : ((anchors N).filter fun i => s ≤ size N i) =
        D ∪ ((anchors N).filter fun i => u ≤ size N i) := by
      ext i
      simp only [mem_filter,mem_union,D]
      constructor
      · rintro ⟨hi,h⟩
        exact (lt_or_ge (size N i) u).imp (fun h' => ⟨hi,h,h'⟩) (fun h' => ⟨hi,h'⟩)
      rintro (⟨hi,h,_⟩|⟨hi,h⟩)
      · exact ⟨hi,h⟩
      exact ⟨hi,hu.trans h⟩
    rw [block,eq,sum_union hd]
    rfl
  have h0 : 0 < u := by linarith
  have hsub : D ⊆ strip N s u := by
    intro r hr
    obtain ⟨hr,h1,h2⟩ := mem_filter.mp hr
    have pr := anchor_prime hr
    have hl := log_pos (Article169.BG06.large hn)
    have hlt : r < N := by
      have h := Nat.le_floor_iff (by unfold top; positivity : 0 ≤ top N) |>.mp
        (mem_Ioc.mp (mem_filter.mp hr).1).2
      have h1 := log_le_log (Nat.cast_pos.mpr pr.pos) h
      rw [top,log_rpow (zero_lt_one.trans (Article169.BG06.large hn))] at h1
      exact_mod_cast (log_lt_log_iff (Nat.cast_pos.mpr pr.pos) (zero_lt_one.trans
        (Article169.BG06.large hn))).mp (by linarith only [h1,hl])
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr hlt,pr⟩,h1,h2.le⟩
  have hw : (∑ r ∈ D, (r:ℝ)⁻¹) ≤ cost s u := by
    have hj := C86N10.triangle (S:=D) hn (le_trans (by norm_num) hs) hu (fun r hr =>
      ⟨anchor_prime (mem_filter.mp hr).1,(mem_filter.mp hr).2.1,(mem_filter.mp hr).2.2.le⟩)
    refine le_trans ?_ (add_le_add (div_le_div_of_nonneg_right (Article169.A88N04.massW hn hs hu hsub) h0.le)
      (div_le_div_of_nonneg_right hj h0.le))
    rw [sum_div,sum_div,← sum_add_distrib]
    refine le_of_eq (sum_congr rfl fun r _ => ?_)
    unfold W
    field_simp
    ring
  have hl := log_natCast_nonneg N
  have hpos : 0 ≤ 1.00002 * ((N:ℝ)/log N) := by positivity
  rw [he]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hc hpos)
  rw [mul_add]
  refine add_le_add (le_trans ?_ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hw hF) hpos)) ht
  rw [sum_mul,mul_sum]
  refine sum_le_sum fun r hr => ?_
  obtain ⟨hr,h1,h2⟩ := mem_filter.mp hr
  rw [← mul_assoc]
  exact (start_row hn hr).trans (hh r hr h1 h2.le)


private theorem piece (hn : threshold ≤ N) {R T : ℝ} (hs : 0.1 ≤ s) (hu : s ≤ u)
    (hub : u ≤ 0.134503) (ha : 0.29265 ≤ b) (hb : b ≤ 0.298335)
    (he : 1-s+0.000000001 ≤ 3*b)
    (hc : cost s u * (6*(b-0.29265+eps)^2) + T ≤ R)
    (ht : block N u ≤ 1.00002 * ((N:ℝ)/log N) * T) :
    block N s ≤ 1.00002 * ((N:ℝ)/log N) * R :=
  advance hn hs hu (by positivity) (fun _ hr h1 h2 => row_cap hn hr h1 h2 hub ha hb he) hc ht

theorem volume_bound (hn : threshold ≤ N) :
    volume N ≤ 1.00002 * ((N:ℝ)/log N) * 0.00001224 := by
  have ha (r : ℕ) (hr : r ∈ anchors N) : 0.104998 ≤ size N r ∧ size N r < 0.134503 := by
    have hL := log_pos (Article169.BG06.large hn)
    have h0 := zero_lt_one.trans (Article169.BG06.large hn)
    have hr' : (0:ℝ) < r := Nat.cast_pos.mpr (anchor_prime hr).pos
    obtain ⟨h1,h2⟩ := mem_Ioc.mp (mem_filter.mp hr).1
    have h1' := log_lt_log (by unfold base; positivity : 0 < base N)
      ((Nat.floor_lt (by unfold base; positivity)).mp h1)
    have h2' := log_le_log hr' ((Nat.le_floor_iff (by unfold top; positivity)).mp h2)
    rw [base,log_rpow h0] at h1'
    rw [top,log_rpow h0] at h2'
    unfold size
    rw [le_div_iff₀ hL,div_lt_iff₀ hL]
    constructor <;> linarith only [h1',h2',hL]
  have he : ((anchors N).filter fun r => 0.134503 ≤ size N r) = ∅ := by
    exact eq_empty_iff_forall_notMem.mpr fun r hr =>
      (ha r (mem_filter.mp hr).1).2.not_ge (mem_filter.mp hr).2
  have hv : volume N = block N 0.104998 := by
    rw [volume,region,sum_filter,sum_product,block,filter_true_of_mem (fun r hr => (ha r hr).1)]
    simp only [sectionCost,sum_filter]
  rw [hv]
  refine piece hn (u:=0.107129625) (b:=0.2983340007) (T:=0.000008136198) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [cost,eps]) ?_
  refine piece hn (u:=0.10926125) (b:=0.2976234590) (T:=0.000005211962) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [cost,eps]) ?_
  refine piece hn (u:=0.111392875) (b:=0.2969129174) (T:=0.000003105108) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [cost,eps]) ?_
  refine piece hn (u:=0.1135245) (b:=0.2962023757) (T:=0.000001669797) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [cost,eps]) ?_
  refine piece hn (u:=0.115656125) (b:=0.2954918340) (T:=0.000000768331) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [cost,eps]) ?_
  refine piece hn (u:=0.11778775) (b:=0.2947812924) (T:=0.000000270557) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [cost,eps]) ?_
  refine piece hn (u:=0.119919375) (b:=0.2940707507) (T:=0.000000053326) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [cost,eps]) ?_
  refine piece hn (u:=0.122051) (b:=0.2933602090) (T:=0) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [cost,eps]) ?_
  refine advance hn (u:=0.134503) (F:=0) (T:=0) (by norm_num) (by norm_num)
    (by norm_num) (fun r hr h1 _ => Article169.A88N04.finish h1 (by norm_num))
    (by norm_num) ?_
  rw [block,he,sum_empty,mul_zero]

theorem peak_bill (hn : threshold ≤ N) (he : Even N) :
    Cut87.bill N (C86N04.peak N) ≤ 0.000098 * H N := by
  have hc : 0 ≤ CN N := by linarith only [Sector.cn N]
  have hl := log_natCast_nonneg N
  have h := mul_le_mul_of_nonneg_left (volume_bound hn)
    (by positivity : 0 ≤ 8.001617522 * CN N / log N)
  refine (tail_bound hn he).trans ((add_le_add h le_rfl).trans ?_)
  have hp := (P13.hpos (above hn)).le
  unfold H at hp ⊢
  rw [show 8.001617522 * CN N / log N * (1.00002 * ((N:ℝ)/log N) * 0.00001224) =
    (8.001617522 * 1.00002 * 0.00001224) * (CN N * N / (log N)^2) by ring]
  linarith only [hp]


#print axioms peak_bill
end Peak

open Finset Real Charge55
open Cut87 (bill)
open Close86 (gap)
open V04 (size)
open A88N04 (three)
open C86N04 (four peak)
open A88N11 (index tab running)
open private Article169.A88N11.floor_facts from A88N11
open private Article169.C86N01.least from C86N01
variable {N p : ℕ}

/-- Only charge the first-prime window on rows which survived the
small-product cut, so the other two exponents are also restricted. -/
def fringe (N : ℕ) :=
  Cut87.tailRows N 39000 ∩ C86N01.first N 0.16675 0.16935

set_option maxHeartbeats 18000000 in
private theorem fringe_sum : running (tab true) 300 5 = 55002351 := by decide +kernel

theorem fringe_bill (hn : threshold ≤ N) (he : Even N) :
    bill N (fringe N) ≤ 0.0055002351 * H N := by
  have hs : fringe N ⊆ C86N01.blank N :=
    fun _ hp => (mem_filter.mp (mem_inter.mp hp).2).1
  have hl : ∀ p ∈ fringe N, ∀ q ∈ (N-p).primeFactors, size N q < 0.55 := by
    intro p hp q hq
    have h := (Cut87.support hn (mem_inter.mp hp).1).2.2.1
    obtain ⟨ht,hb,hu⟩ := mem_filter.mp (hs hp)
    by_contra! hh
    apply h
    apply C86N05.long_sub hn
    exact mem_filter.mpr ⟨ht,by omega,q,hq,by norm_num [C86N05.node]; linarith only [hh]⟩
  have hr : ∀ p ∈ fringe N, ∀ r ∈ (N-p).primeFactors,
      (∀ t ∈ (N-p).primeFactors, size N r ≤ size N t) →
        300 ≤ index N r ∧ index N r < 305 := by
    intro p hp r hr hm
    obtain ⟨hmin,_⟩ := Article169.C86N01.least hn (hs hp)
    have hu := (mem_filter.mp (mem_inter.mp hp).2).2.2
    have hlo := ((C86N01.geometry hn (hs hp)).2 r hr).2.2
    obtain ⟨h1,h2⟩ := Article169.A88N11.floor_facts (show 0 ≤ size N r by linarith only [hlo])
    have h3 : (299:ℝ) < index N r := by linarith only [hlo,h2]
    have h4 : (index N r:ℝ) < 305 := by linarith only [h1,hm _ hmin,hu]
    have h3' : 299 < index N r := by exact_mod_cast h3
    exact ⟨by omega,by exact_mod_cast h4⟩
  have h := A88N11.mesh (a:=300) (b:=305) hn he true (fun _ => hl) le_rfl
    (by decide) (by decide) hs hr
  change bill N (fringe N) ≤ (running (tab true) 300 5:ℝ)/10^10 * H N at h
  rw [fringe_sum] at h
  norm_num at h ⊢
  exact h

/-- Leave the actual peak payment visible so the all-quartic version
below does not pay for it again. -/
theorem split_peak (hn : threshold ≤ N) (he : Even N) :
    Close87.left N ≤ Close87.net N + bill N (peak N) + 0.0620103169864 * H N := by
  have hs : fringe N ⊆ B86N11.thin N :=
    fun _ hp => (mem_filter.mp (mem_filter.mp (mem_inter.mp hp).2).1).1
  have hx : bill N (Cut87.tailRows N 39000) ≤ bill N (Panel87.middle N) + bill N (fringe N) := by
    have h := Cut87.cut N (Cut87.tailRows N 39000) _ hs
    rw [show Cut87.tailRows N 39000 \ fringe N = Panel87.middle N by
      ext p; simp [fringe,Panel87.middle]] at h
    exact h
  have hi : bill N (Panel87.middle N) ≤ bill N (Panel87.remaining N) +
      bill N (C86N10.core N 0.2945) := Cut87.cut N _ _ (filter_subset _ _)
  have hr : C86N02.rest N ≤ bill N (Cut87.strip N 39000) + C86N05.total N 0.45 := by
    have ht := Cut87.cut N (Cut87.plain N) (C86N05.part N (C86N05.node 39000)) (filter_subset _ _)
    change C86N02.rest N ≤ bill N (Cut87.strip N 39000) + C86N05.total N (C86N05.node 39000) at ht
    rwa [show C86N05.node 39000 = 0.45 by norm_num [C86N05.node]] at ht
  have h := C86N05.sweep hn he 39000 (k:=600) (by decide) (Or.inr ⟨rfl,le_rfl⟩)
  norm_num [C86N05.node,C86N05.billRate] at h
  have h2 : C86N05.total N 0.45 ≤ 0.0125428218864 * H N := by norm_num; exact h
  have hp' : bill N (Cut87.strip N 39000) ≤ bill N (Cut87.tailRows N 39000) +
      bill N (C86N04.peak N) := Cut87.cut N _ _
        (Subset.trans (filter_subset _ _) (filter_subset _ _))
  unfold Close87.left Close87.net
  linarith only [fringe_bill hn he,h2,hx,hi,hr,hp',A88N10.central hn he]

theorem paid (hn : threshold ≤ N) (he : Even N) :
    Close87.left N ≤ Close87.net N + 0.0621083169864 * H N := by
  linarith only [split_peak hn he,Peak.peak_bill hn he]

theorem panel (hn : threshold ≤ N) (he : Even N) :
    0.247415990670805341 * H N + A88N14.unusedError N <
      Close87.net N + 0.178 * gap N := by
  linarith only [Bill88.left hn he,paid hn he]

theorem separate (hn : threshold ≤ N) :
    bill N (Panel87.remaining N) + bill N (peak N) ≤
      bill N (three N) + bill N (four N) := by
  have hr : three N ⊆ Panel87.remaining N := filter_subset _ _
  have hp : peak N ⊆ four N := filter_subset _ _
  have hs : Panel87.remaining N \ three N ⊆ four N \ peak N := by
    intro p ht
    obtain ⟨h,h3⟩ := mem_sdiff.mp ht
    have hne : (N-p).primeFactorsList.length ≠ 3 :=
      fun hh => h3 (mem_filter.mpr ⟨h,hh⟩)
    have hnp := (mem_sdiff.mp (mem_sdiff.mp (mem_sdiff.mp h).1).1).2
    apply mem_sdiff.mpr
    refine ⟨?_,hnp⟩
    obtain ⟨hl,hu,hb⟩ := Panel87.shape hn h
    have hx : Base60.b N p = 1 := by rcases hb with h|h <;> omega
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hl,by omega⟩,hx,(A85N11.ranks hn hl).resolve_left hne⟩
  have h : bill N (Panel87.remaining N \ three N) ≤ bill N (four N \ peak N) :=
    sum_le_sum_of_subset_of_nonneg hs (fun p hp _ =>
      (mem_filter.mp (mem_filter.mp (mem_filter.mp (mem_sdiff.mp hp).1).1).1).2.le)
  unfold bill at h ⊢
  rw [sum_sdiff_eq_sub hr,sum_sdiff_eq_sub hp] at h
  linarith only [h]

theorem triples (hn : threshold ≤ N) (he : Even N) :
    0.173322495670805341 * H N < Bill88.net N (three N) + 0.178 * gap N := by
  have h := split_peak hn he
  unfold Close87.net at h
  unfold Bill88.net Bill88.reserve
  linarith only [Bill88.left hn he,h,separate hn,A88N04.quartic hn he]

theorem residual (hn : threshold ≤ N) (he : Even N) :
    0.096033626886103125 * H N < Bill88.net N (Reduce88.survivor N) + 0.178 * gap N := by
  have h := triples hn he
  unfold Bill88.net at h ⊢
  linarith only [h,Reduce88.remove_prefix hn he]

theorem count (hn : threshold ≤ N) (he : Even N)
    (h : Close87.net N ≤ 0.247415990670805341 * H N + A88N14.unusedError N ∨
         Bill88.net N (Reduce88.survivor N) ≤ 0.096033626886103125 * H N) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  apply sub_pos.mp
  change 0 < gap N
  rcases h with h|h
  · linarith only [panel hn he,h]
  linarith only [residual hn he,h]

#print axioms fringe_bill
#print axioms panel
#print axioms triples
#print axioms residual
#print axioms count

open A86N11 (countPairs)
open BQ16 Base57 Duo55
open private Article169.BQ16.diag_eq Article169.BQ16.cross_eq from Route60.Q16
open private Article169.A78N13.pair_debits Article169.A78N13.debit Article169.A78N13.nn
  Article169.A78N13.same Article169.A78N13.mixed Article169.A78N13.sieve from A78N13
open private Article169.A88N12.layer_two from A88N12
open private Article169.A88N17.fee_cap from A88N17
open private Article169.A77N17.new11 Article169.A77N17.new12 from A77N17
open private Article169.Next75A17.base_id from Next75A17

private theorem pair_caps (hn : threshold ≤ N) (he : Even N) :
    BQ16.diag N 2 ≤ 0.11365986 * H N ∧ BQ16.cross N 1 2 ≤ 0.234711286 * H N := by
  have hd : BQ16.diag N 2 ≤
      (∑ t ∈ Article169.A78N13.same N 2, BG17.main N t) +
      Article169.A78N13.debit N (Article169.A78N13.same N 2) := by
    rw [Article169.BQ16.diag_eq N (by decide : 2 < 3)]
    exact Article169.A78N13.sieve hn he _
  have hm : BQ16.cross N 1 2 ≤ (∑ t ∈ Article169.A78N13.mixed N, BG17.main N t) +
      Article169.A78N13.debit N (Article169.A78N13.mixed N) := by
    rw [Article169.BQ16.cross_eq (by decide : 1 < 3) (by decide : 2 < 3) (by decide)]
    exact Article169.A78N13.sieve hn he _
  obtain ⟨_,v,w⟩ := A81N13.values hn he
  obtain ⟨a,ha⟩ := A88N12.full_account hn he
  have hb := A86N14.debit_upper a hn he
  unfold A86N14.pad at hb
  constructor <;> linarith only [hd,hm,v,w,P13.hpos (above hn),hb,
    Article169.A88N12.layer_two a ha,Article169.A78N13.pair_debits N,
    Article169.A78N13.nn N (Article169.A78N13.same N 1),
    Article169.A78N13.nn N (Article169.A78N13.same N 2),
    Article169.A78N13.nn N (Article169.A78N13.mixed N)]

/-- Lower envelope for the side fee at fixed actual pair mass.
The first line fills the cheapest diagonal first. The last line
uses the saturation of both cheap cells. -/
def feeFloor (N : ℕ) :=
  max (0.0555 * countPairs N + 0.00506286 * H N)
    (max (0.070 * countPairs N - 0.000290372976 * H N)
         (0.0845 * countPairs N - 0.006699449587 * H N))

theorem fee_floor (hn : threshold ≤ N) (he : Even N) :
    feeFloor N + 0.0115 * Fine66.cube N 2 ≤ Balance78.spent N := by
  obtain ⟨hd,hm⟩ := pair_caps hn he
  have hp := P13.hpos (above hn)
  rw [Balance78.spent_eq,← le_sub_iff_add_le,feeFloor]
  unfold countPairs
  refine max_le ?_ (max_le ?_ ?_) <;>
    linarith only [hd,hm,hp,Article169.A77N17.new11 hn he,Article169.A77N17.new12 hn he,
      Article169.A88N17.fee_cap hn he 2,Article169.A88N17.fee_cap hn he 5,
      Article169.Next75A17.base_id N,R71A08.base_tight hn he,
      div_nonneg hp.le (log_natCast_nonneg N)]

/-- The cube occurs in both accounts and cancels. -/
theorem net_margin (hn : threshold ≤ N) (he : Even N) :
    0.29818900515447078 * H N + feeFloor N <
      Close87.net N + 0.178 * countPairs N + 0.178 * gap N := by
  have hs := C86N02.signed_identity hn
  unfold A79N08.higher at hs
  have hp := paid hn he
  unfold Close87.left at hp
  unfold Panel87.credit at hp
  linarith only [hs,hp,C86N02.net_identity hn,A88N17.sum_fee N,fee_floor hn he,
    A88N12.direct hn he,A88N14.stage_price hn he]

theorem net_bound (hn : threshold ≤ N) (he : Even N) :
    0.24748221627 * H N + 0.0935 * (0.470666730429 * H N - countPairs N) <
      Close87.net N + 0.178 * gap N := by
  have h := net_margin hn he
  unfold feeFloor at h
  linarith only [h,P13.hpos (above hn),le_max_right
      (0.0555 * countPairs N + 0.00506286 * H N)
      (max (0.070 * countPairs N - 0.000290372976 * H N)
           (0.0845 * countPairs N - 0.006699449587 * H N)),
    le_max_right (0.070 * countPairs N - 0.000290372976 * H N)
         (0.0845 * countPairs N - 0.006699449587 * H N)]

theorem net_count (hn : threshold ≤ N) (he : Even N)
    (h : Close87.net N ≤ 0.24748221627 * H N) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  apply sub_pos.mp
  change 0 < gap N
  linarith only [h,net_bound hn he,A88N12.pair_count hn he]

#print axioms fee_floor
#print axioms net_margin
#print axioms net_bound
#print axioms net_count

open A88N17 (liability heavySide)
open A88N11 (keep signedSaving inner)
open A81N07 (stage u)
open A85N11 (adjusted)
open C86N01 (blank)
open private Article169.A81N07.free_sub from A81N07
open private Article169.BQ16.side_eq from Route60.Q16

/-- These two tariffs are alternatives on a row. The second can use
only the actual side pairs in this row, never the outside pairs. -/
def jointAt (N p : ℕ) : ℝ :=
  max (0.57081 * liability N p + 0.04132 * A81N07.hits N p)
      (0.76108 * liability N p + 0.05933 * A81N07.hits N p -
        0.059334 * (Base60.b N p).choose 2)

def joint (N : ℕ) := ∑ p ∈ Unified77.free N, jointAt N p

private theorem table : ∀ b ∈ range 12, ∀ t ∈ range 12, b+t ≤ 11 → 0 < b → 2 ≤ b+t →
    178000 + 89000 * b + 41320 * (b*t) ≤ 178000 * b + 178000 * t ∧
    178000 + 118667 * b + 59330 * (b*t) ≤
      178000 * b + 178000 * t + 59334 * b.choose 2 := by decide +kernel

private theorem row (hn : threshold ≤ N) (hf : p ∈ Unified77.free N) :
    C86N02.row N p + A88N11.fee N p + keep N p + jointAt N p ≤
      (if p ∈ blank N then adjusted N p else 0) + 0.178 * Base60.b N p := by
  have hs := (mem_inter.mp (Support77.clean hn hf)).1
  have hv := Article169.BQ16.side_eq hs
  have hb : Base60.b N p + u N p ≤ 11 := by
    unfold u
    have := Clip76.cap hs
    omega
  by_cases hz : Base60.b N p = 0
  · have h := A88N11.signed_row hn hf
    have h0 : liability N p = 0 := by unfold liability; split <;> simp [hz]
    simpa [jointAt,h0,A81N07.hits,hz,A88N11.cap,Nat.choose] using h
  have hnot : p ∉ blank N := fun h => hz (mem_filter.mp h).2.1
  rw [ite_eq_right hnot,zero_add,keep,ite_eq_right (fun h => hz h.1)]
  by_cases ht : A88N17.heavy N p
  · have h := table (Base60.b N p) (mem_range.mpr (by omega)) (u N p)
      (mem_range.mpr (by omega)) hb (by omega) ht
    have hu := (Nat.cast_le (α:=ℝ)).mpr h.1
    have hl := (Nat.cast_le (α:=ℝ)).mpr h.2
    push_cast at hu hl
    rw [jointAt,liability,ite_eq_left ht,A81N07.hits,C86N02.row,A88N11.fee,
      ← le_sub_iff_add_le',max_le_iff]
    constructor <;> linarith only [hu,hl,Nat.cast_nonneg (α:=ℝ) (Base60.b N p)]
  unfold A88N17.heavy at ht
  have h1 : Base60.b N p = 1 := by omega
  have h0 : u N p = 0 := by omega
  norm_num [C86N02.row,A88N11.fee,jointAt,liability,A88N17.heavy,
    A81N07.hits,h1,h0,Nat.choose]

theorem joint_floor (hn : threshold ≤ N) :
    max (0.57081 * heavySide N + 0.04132 * A88N17.freeHits N)
        (0.76108 * heavySide N + 0.05933 * A88N17.freeHits N -
          0.059334 * countPairs N) ≤ joint N := by
  have h : (∑ p ∈ Unified77.free N, ((Base60.b N p).choose 2:ℝ)) ≤ countPairs N := by
    rw [A86N11.pair_count]
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Nat.cast_nonneg _)
    intro p hp
    exact (mem_inter.mp (Support77.clean hn hp)).1
  unfold joint heavySide A88N17.freeHits
  refine max_le ?_ (le_trans (sub_le_sub_left (mul_le_mul_of_nonneg_left h
    (by norm_num : (0:ℝ) ≤ 0.059334)) _) ?_)
  · rw [mul_sum,mul_sum,← sum_add_distrib]
    exact sum_le_sum fun _ _ => le_max_left _ _
  rw [mul_sum,mul_sum,mul_sum,← sum_add_distrib,← sum_sub_distrib]
  exact sum_le_sum fun _ _ => le_max_right _ _

private theorem clearing (hn : threshold ≤ N) :
    Close87.left N + signedSaving N + 0.178 * A86N11.countPairs N +
      joint N ≤
      Cut87.bill N (blank N) + 0.178 * C86N08.singles N := by
  have hs : Unified77.free N ⊆ stage N :=
    fun _ hf => (mem_inter.mp (Article169.A81N07.free_sub hn hf)).1
  have ht : Unified77.free N ⊆ V20.survivors N :=
    fun _ hf => (mem_inter.mp (Support77.clean hn hf)).1
  have hc : (∑ p ∈ Unified77.free N, (Base60.b N p:ℝ)) ≤ C86N08.singles N :=
    sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => Nat.cast_nonneg _)
  have hb : (Unified77.free N).filter (fun p => p ∈ blank N) = blank N := by
    ext p
    rw [mem_filter,and_iff_right_of_imp]
    intro h
    exact (mem_filter.mp (mem_filter.mp (mem_filter.mp h).1).1).1
  have h := sum_le_sum fun p (hp : p ∈ Unified77.free N) => row hn hp
  simp only [sum_add_distrib,← mul_sum,← sum_filter,hb] at h
  have hp : (∑ p ∈ V20.survivors N \ Unified77.free N, (Balance78.fee N p + A85N11.pair N p +
      0.0221 * (Base60.b N p).choose 2)) =
        ∑ p ∈ V20.survivors N \ Unified77.free N, A88N11.fee N p := by
    refine sum_congr rfl fun p h => ?_
    unfold A88N11.fee
    linarith only [A85N11.paid_pair (mem_sdiff.mp h).1]
  have hx := C86N02.net_identity hn
  rw [C86N02.outside,hp,sum_sdiff_eq_sub ht] at hx
  have heq : (∑ p ∈ V20.survivors N, A88N11.fee N p) =
      0.178 * A86N11.countPairs N + 0.0115 * Fine66.cube N 2 := by
    rw [A86N11.pair_count,Fine66.cube]
    simp only [A88N11.fee,sum_add_distrib,← mul_sum]
  unfold Close87.left Panel87.credit signedSaving Cut87.bill joint
  linarith only [h,hc,hx,heq]


private theorem cancel_blank (hn : threshold ≤ N) (he : Even N) :
    Close87.net N + Bill88.saved N + bill N (blank N) ≤
      Close87.left N + signedSaving N + 0.3975012 * H N := by
  have hs : blank N ⊆ Cut87.plain N := by
    intro p hp
    obtain ⟨ht,_,hu⟩ := mem_filter.mp hp
    exact mem_sdiff.mpr ⟨ht,fun h => by have := (mem_filter.mp h).2.2; omega⟩
  have hi : inner N ⊆ A88N10.target N :=
    fun _ h => mem_filter.mpr ⟨(mem_inter.mp h).1,(mem_filter.mp (mem_inter.mp h).2).2.1⟩
  have ht : bill N (inner N) ≤ bill N (A88N10.target N) :=
    sum_le_sum_of_subset_of_nonneg hi fun _ hp _ =>
      (mem_filter.mp (Panel87.shape hn (mem_filter.mp hp).1).1).2.le
  have hx : bill N (Cut87.plain N \ blank N) = C86N02.rest N - bill N (blank N) :=
    sum_sdiff_eq_sub hs
  unfold Close87.left Bill88.saved
  linarith only [hx,ht,A88N11.panel_split N,A88N10.zero_bill hn he]

theorem joint_price (hn : threshold ≤ N) (he : Even N) :
    Close87.net N + Bill88.saved N + 0.178 * countPairs N + joint N ≤
      0.8928629536 * H N := by
  linarith only [clearing hn,cancel_blank hn he,C86N08.singles_upper hn he]

theorem tradeoff (hn : threshold ≤ N) (he : Even N) :
    Close87.net N + Bill88.saved N + 0.178 * countPairs N + 0.57081 * heavySide N ≤
      0.886556535 * H N ∧
    Close87.net N + Bill88.saved N + 0.118666 * countPairs N + 0.76108 * heavySide N ≤
      0.883807779 * H N := by
  have ha : 0.152623892813 * H N ≤ A88N17.freeHits N := A86N11.incidence hn he
  obtain ⟨h1,h2⟩ := max_le_iff.mp (joint_floor hn)
  constructor <;> linarith only [joint_price hn he,h1,h2,ha,P13.hpos (above hn)]

#print axioms joint_price
#print axioms tradeoff

open private Article169.C86N08.excluded from C86N08
open private Article169.A88N11.paid from A88N11
open private Article169.R70A16.loss from R70A16
open private Article169.Side75A17.side_explicit_local from Side75A17

/-- Control the deficit of stage-pairs by paying only the incidences
with an anchor. Keep the actual global pair count on both ledgers. -/
theorem stage_deficit (hn : threshold ≤ N) (he : Even N) :
    countPairs N ≤ C86N08.stagePairs N + 0.13980338 * H N := by
  have hl : Article169.R70A16.loss N (fun k => 4 ≤ k ∧ k ≤ 6) ≤ Next75A17.tripleErr N := by
    unfold Article169.R70A16.loss Next75A17.tripleErr
    refine sum_le_sum fun t _ => ?_
    split
    · exact le_rfl
    exact abs_nonneg _
  have hs : 0 ≤ B76N17.singleErr N := sum_nonneg fun _ _ => abs_nonneg _
  have ht : 0 ≤ A80N17.wideErr N := sum_nonneg fun _ _ => abs_nonneg _
  linarith only [hl,hs,ht,A85N04.error_budget hn he,
    Article169.C86N08.excluded N,Article169.Side75A17.side_explicit_local hn he,
    R71A10.scale_sharp hn he,P13.hpos (above hn)]

theorem doubled (hn : threshold ≤ N) (he : Even N) :
    Close87.net N + Bill88.saved N + 0.356 * countPairs N ≤ 0.922803921 * H N := by
  have h3 := (sum_le_sum_of_subset_of_nonneg (s:=stage N) (t:=V20.survivors N)
    (f:=fun p => ((Base60.b N p).choose 3:ℝ)) (filter_subset _ _) (fun _ _ _ => Nat.cast_nonneg _)).trans
    (C86N03.cube_upper hn he)
  have h := Article169.A88N11.paid hn
  simp only [A88N11.cap,← mul_sum,sum_add_distrib,sum_sub_distrib] at h
  have hu := C86N08.singles_upper hn he
  have hl := stage_deficit hn he
  unfold C86N08.singles at hu
  unfold C86N08.stagePairs at hl
  linarith only [h,hu,hl,h3,cancel_blank hn he,A86N11.incidence hn he,P13.hpos (above hn)]

/-- The high-pair and heavy regimes are excluded by distinct facets.
All three bounds are simultaneous, not additive. -/
theorem obstruction (hn : threshold ≤ N) (he : Even N)
    (hd : (D b170 N:ℝ) ≤ (3439258:ℝ)/10^12 * H N) :
    Bill88.saved N + 0.2625 * countPairs N < 0.631314365435 * H N ∧
    Bill88.saved N + 0.0845 * countPairs N + 0.57081 * heavySide N < 0.595066979435 * H N ∧
    Bill88.saved N + 0.025166 * countPairs N + 0.76108 * heavySide N < 0.592318223435 * H N := by
  have hg : gap N ≤ 0 := sub_nonpos.mpr hd
  obtain ⟨h1,h2⟩ := tradeoff hn he
  refine ⟨?_,?_,?_⟩ <;>
    linarith only [hg,h1,h2,net_bound hn he,doubled hn he,P13.hpos (above hn)]

theorem quarter (hn : threshold ≤ N) (he : Even N) (hnet : Close87.net N ≤ 0.25 * H N)
    (h : countPairs N ≤ 0.44373856 * H N ∨ 0.51484 * H N ≤ Bill88.saved N ∨
      0.581152 * H N ≤ Bill88.saved N + 0.76108 * heavySide N) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  by_contra! hd
  have hg : gap N ≤ 0 := sub_nonpos.mpr hd
  have hc : 0.44373856 * H N < countPairs N := by
    linarith only [hg,hnet,net_bound hn he,P13.hpos (above hn)]
  obtain ⟨h1,_,h2⟩ := obstruction hn he hd
  rcases h with h|h|h <;> linarith only [h,hc,h1,h2,P13.hpos (above hn)]

#print axioms doubled
#print axioms obstruction
#print axioms quarter

end Article169.B89N17
