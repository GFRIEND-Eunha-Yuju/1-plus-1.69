import Sieve76

/-! The no-low-label contribution at its actual R76 tariff.
The modulus used by a large singleton is absent from the joint degree 1-3
error of B76N17. The support arguments below refine A76N01 and B76N17.
The price uses a continuous partial summation at R70A12.wide. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 65536
open scoped Classical
namespace Article169.A77N10
open Finset Real Sift Charge55 GoldbachBelowTwo.Sieve
open B76N10 (window wt major)
open B76N17 (singleErr)
open Next75A17 (rows pairErr tripleErr cap pureErr)
open private Article169.Next75A17.two from Next75A17
open private Article169.BE15.level_lt from Route56.E15
open private Article169.R70A12.pre_bound from R70A12
attribute [local irreducible] Mertens52.eps
variable {N q : ℕ}

private theorem facts (hq : q ∈ window N) :
    q.Prime ∧ q.Coprime N ∧ 0.2945 ≤ V04.size N q ∧ V04.size N q < 0.36935 := by
  obtain ⟨hm,hd,hl,hu⟩ := V04.mem_band.mp hq
  have h := (mem_filter.mp hm).2
  exact ⟨h,h.coprime_iff_not_dvd.mpr hd,hl,hu⟩


def used (N : ℕ) := (R70A12.marked N).filter fun m ↦ ∃ q ∈ window N, q ∣ m
def windowErr (N : ℕ) := ∑ m ∈ used N, |Ux17.E N m|
def rest (N : ℕ) := R70A12.marked N \ used N
def restErr (N : ℕ) := ∑ m ∈ rest N, |Ux17.E N m|

theorem partition (N : ℕ) : restErr N + windowErr N = R70A12.markedErr N :=
  sum_sdiff (show used N ⊆ R70A12.marked N from filter_subset _ _)

theorem window_nonneg (N : ℕ) : 0 ≤ windowErr N :=
  sum_nonneg fun _ _ ↦ abs_nonneg _

theorem window_le (N : ℕ) : windowErr N ≤ totalErr N :=
  (sum_le_sum_of_subset_of_nonneg (show used N ⊆ R70A12.marked N from filter_subset _ _)
    (fun _ _ _ ↦ abs_nonneg _)).trans (R70A12.marked_le N)

private theorem sep {q : ℕ} (hq : q ∈ window N) :
    Nat.Coprime q (modulus (small N ordinary)) :=
  Nat.coprime_prod_right_iff.mpr (V04.coprime_small (facts hq).1
    ((by norm_num [ordinary] : ordinary ≤ 0.2945).trans (facts hq).2.2.1))

private theorem in_used {m q : ℕ} (hq : q ∈ window N) (hd : q ∣ m)
    (hm : m ∈ Wider51.slice N) : m ∈ used N := by
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨hm,?_⟩,q,hq,hd⟩
  intro h
  exact (facts hq).1.ne_one (by simpa using
    (Nat.Coprime.of_dvd_right (dvd_trans hd h) (sep hq)).gcd_eq_one)

private theorem sep_low {k : List ℕ} {t : Finset ℕ} (ht : t ∈ Scheme53.eligible N k)
    {m : ℕ} (hm : m ∣ modulus (small N ordinary)) :
    modulus t * m ∉ used N := by
  intro h
  obtain ⟨r,hr,hd⟩ := (mem_filter.mp h).2
  obtain ⟨hp,_,hl,_⟩ := facts hr
  have hrt := (Nat.Coprime.of_dvd_right hm (sep hr)).dvd_of_dvd_mul_right hd
  have hc := (mem_filter.mp (mem_filter.mp ht).1).1
  have hr' : r ∈ t := by
    rw [← S06.primeFactors_modulus hc]
    exact Nat.mem_primeFactors.mpr ⟨hp,hrt,(S06.modulus_pos hc).ne'⟩
  have hN : (1:ℝ) < N := by
    exact_mod_cast hp.one_lt.trans (mem_range.mp (mem_filter.mp (V04.mem_band.mp hr).1).1)
  have hb := log_lt_log (by exact_mod_cast hp.pos : (0:ℝ) < r) (S06.prime_lt hc hr')
  rw [log_rpow (zero_lt_one.trans hN)] at hb
  exact hb.not_ge ((le_div_iff₀ (log_pos hN)).mp hl)

section Mixed
open Duo55
open Kernel53 Scheme53 Ideal53 Ux17
open private Article169.BG17.fits from Route57.G17
variable {t : Finset ℕ} {s : Finset (Finset ℕ)} {D : Finset ℕ → ℝ}

private theorem outside {k : List ℕ} (ht : t ∈ eligible N k) (hc : 0 < t.card) :
    ¬ modulus t ∣ modulus (small N ordinary) := by
  intro hd
  have h := (T02.coprime_of_dvd ht hd).gcd_eq_one
  rw [Nat.gcd_self] at h
  obtain ⟨p,hp⟩ := card_pos.mp hc
  have hp' := S06.prime (mem_filter.mp (mem_filter.mp ht).1).1 hp
  have hd' : p ∣ modulus t := dvd_prod_of_mem (fun q : ℕ ↦ q) hp
  exact hp'.not_dvd_one (h ▸ hd')

private theorem mixed_tail (hn : threshold ≤ N) (hne : ∀ t ∈ s, 0 < t.card) (hs : ∀ t ∈ s, ∃ l, t ∈ eligible N l)
    (D : Finset ℕ → ℝ) (hu : ∀ t ∈ s, (modulus t:ℝ) * T04.width N ordinary (D t) ≤
      (N:ℝ)^(0.4999:ℝ)) (up : Finset ℕ → Bool) :
    (∑ t ∈ s, |test (up t) N (modulus t) ordinary (D t) (realAP N) -
      center (up t) N (modulus t) ordinary (D t)|) ≤ ∑ m ∈ rest N, |Ux17.E N m| := by
  let P := (modulus (small N ordinary)).divisors
  let w (x : Finset ℕ × ℕ) := Kernel53.coeff (up x.1) N ordinary (D x.1) x.2
  let F := fun x : Finset ℕ × ℕ => Nat.lcm (modulus x.1) x.2
  let R := (s ×ˢ P).filter fun x => w x ≠ 0
  have hinj : Set.InjOn F (↑R : Set (Finset ℕ × ℕ)) := by
    rintro ⟨t,q⟩ hx ⟨u,r⟩ hy h
    obtain ⟨ht,hq⟩ := mem_product.mp (mem_filter.mp (show (t,q) ∈ R from hx)).1
    obtain ⟨hu',hr⟩ := mem_product.mp (mem_filter.mp (show (u,r) ∈ R from hy)).1
    obtain ⟨_,hm⟩ := hs t ht
    obtain ⟨_,hn'⟩ := hs u hu'
    have hd := (Nat.mem_divisors.mp hq).1
    have hd' := (Nat.mem_divisors.mp hr).1
    change Nat.lcm (modulus t) q = Nat.lcm (modulus u) r at h
    rw [(T02.coprime_of_dvd hm hd).lcm_eq_mul,(T02.coprime_of_dvd hn' hd').lcm_eq_mul] at h
    obtain ⟨rfl,rfl⟩ := (T02.modulus_mul_eq_iff hm hn' hd hd').mp h
    rfl
  have ho : 0 < ordinary := by norm_num [ordinary]
  have hsub : R.image F ⊆ rest N := by
    intro m hm
    obtain ⟨⟨t,q⟩,hx,rfl⟩ := mem_image.mp hm
    obtain ⟨htq,hw⟩ := mem_filter.mp hx
    obtain ⟨ht,hq⟩ := mem_product.mp htq
    have hq' := (Nat.mem_divisors.mp hq).1
    obtain ⟨_,hte⟩ := hs t ht
    change Nat.lcm (modulus t) q ∈ _
    rw [(T02.coprime_of_dvd hte hq').lcm_eq_mul]
    refine mem_sdiff.mpr ⟨?_,sep_low hte hq'⟩
    refine mem_filter.mpr ⟨?_,fun h ↦ outside hte (hne t ht)
      (dvd_trans (dvd_mul_right _ _) h)⟩
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨T02.modulus_mul_pos hte hq',Nat.le_floor ?_⟩,
      (T02.coprime_mul hte hq').symm⟩
    rw [Nat.cast_mul]
    have hqle := (T17.coeff_bounds (D := D t) hn ho (up t) hq).2 hw
    exact (mul_le_mul_of_nonneg_left hqle.le (Nat.cast_nonneg _)).trans (hu t ht)
  calc
    _ ≤ ∑ x ∈ s ×ˢ P, |w x * Ux17.E N (F x)| := by
      rw [sum_product]
      refine sum_le_sum fun t ht => ?_
      obtain ⟨_,hte⟩ := hs t ht
      rw [test_eq (T02.eligible_separated hte)]
      exact abs_sum_le_sum_abs _ _
    _ = ∑ x ∈ R, |w x * Ux17.E N (F x)| := by
      symm
      refine sum_subset (filter_subset _ _) fun x h hx => ?_
      rw [show w x = 0 from not_ne_iff.mp (fun ne => hx (mem_filter.mpr ⟨h,ne⟩)),zero_mul,abs_zero]
    _ ≤ ∑ m ∈ R.image F, |Ux17.E N m| := by
      rw [sum_image hinj]
      refine sum_le_sum fun x hx => ?_
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (T17.coeff_bounds (D := D x.1) hn ho (up x.1)
        (mem_product.mp (mem_filter.mp hx).1).2).1
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => abs_nonneg _

variable {B : ℝ}

private theorem mixed_base (hne : ∀ t ∈ s, 0 < t.card) (hs : ∀ t ∈ s, ∃ l, t ∈ eligible N l)
    (hu : ∀ t ∈ s, (modulus t:ℝ) ≤ (N:ℝ)^(0.4999:ℝ)) :
    (∑ t ∈ s, |Ux17.E N (modulus t)|) ≤ ∑ m ∈ rest N, |Ux17.E N m| := by
  have hsub : s.image modulus ⊆ rest N := by
    intro m hm
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hm
    obtain ⟨_,he⟩ := hs t ht
    refine mem_sdiff.mpr ⟨?_,by simpa only [mul_one] using sep_low he (one_dvd _)⟩
    refine mem_filter.mpr ⟨?_,outside he (hne t ht)⟩
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨T02.modulus_pos he, Nat.le_floor ?_⟩,
      (mem_filter.mp he).2.symm⟩
    exact hu t ht
  have hi : Set.InjOn modulus ↑s := by
    refine V11.modulus_injOn ?_
    intro t ht p hp
    obtain ⟨_,he⟩ := hs t ht
    exact S06.prime (mem_filter.mp (mem_filter.mp he).1).1 hp
  calc
    _ = ∑ m ∈ s.image modulus, |Ux17.E N m| := (sum_image hi).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => abs_nonneg _

/-- Bound the absolute corrections before summing, even for varying levels. -/
private theorem mixed_center (hne : ∀ t ∈ s, 0 < t.card) (hs : ∀ t ∈ s, ∃ l, t ∈ eligible N l)
    (hu : ∀ t ∈ s, (modulus t:ℝ) ≤ (N:ℝ)^(0.4999:ℝ))
    (up : Finset ℕ → Bool) (hB : 0 ≤ B) (hb : ∀ t ∈ s, |T04.beta (up t) N ordinary (D t)| ≤ B) :
    (∑ t ∈ s, |Ux17.center (up t) N (modulus t) ordinary (D t) -
      price (up t) N (modulus t) ordinary (D t) (T09.X N)|) ≤
      B * ∑ m ∈ rest N, |Ux17.E N m| := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (mixed_base hne hs hu) hB)
  rw [mul_sum]
  refine sum_le_sum fun t ht => ?_
  rw [Ux17.center, T04.center, add_sub_cancel_left, abs_mul]
  exact mul_le_mul_of_nonneg_right (hb t ht) (abs_nonneg _)

/-- The tail and the base give a single absolute error estimate for the ideal prices. -/
private theorem mixed_abs_sum (hn : threshold ≤ N)
    (hw : ∀ t ∈ s, (modulus t:ℝ) * T04.width N ordinary (D t) ≤ (N:ℝ)^(0.4999:ℝ)) (hne : ∀ t ∈ s, 0 < t.card) (hs : ∀ t ∈ s, ∃ l, t ∈ eligible N l)
    (hu : ∀ t ∈ s, (modulus t:ℝ) ≤ (N:ℝ)^(0.4999:ℝ))
    (up : Finset ℕ → Bool) (hB : 0 ≤ B) (hb : ∀ t ∈ s, |T04.beta (up t) N ordinary (D t)| ≤ B) :
    (∑ t ∈ s, |test (up t) N (modulus t) ordinary (D t) (realAP N) -
      price (up t) N (modulus t) ordinary (D t) (T09.X N)|) ≤
      (1 + B) * ∑ m ∈ rest N, |Ux17.E N m| := by
  rw [add_mul, one_mul]
  refine le_trans ?_ (add_le_add (mixed_tail hn hne hs D hw up)
    (mixed_center hne hs hu up hB hb))
  rw [← sum_add_distrib]
  exact sum_le_sum fun _ _ => abs_sub_le _ _ _


/-- No supported progression modulus is charged at more than one degree. -/
theorem joint_error (hn : threshold ≤ N) (he : Even N) :
    singleErr N + (pairErr N + tripleErr N) ≤ 1.00000000000001 * restErr N := by
  let T := (early N).powersetCard 3
  let U := rows N ∪ T
  let A := (G19.late N).image fun q ↦ ({q} : Finset ℕ)
  let D := fun t : Finset ℕ ↦ if t.card = 1 then R70A12.wide N (modulus t) else BE07.radius N t
  let up := fun t : Finset ℕ ↦ decide (t.card ≠ 2)
  have hd : Disjoint (rows N) T := disjoint_left.mpr fun _ hp ht ↦ by
    have h := Article169.Next75A17.two hp
    have h' := (mem_powersetCard.mp ht).2
    omega
  have info (t : Finset ℕ) (ht : t ∈ U) :
      0 < t.card ∧ (∃ l, t ∈ eligible N l) ∧
      (modulus t:ℝ) * level N ordinary (BE07.radius N t) ≤ (N:ℝ)^(0.499899:ℝ) := by
    rcases mem_union.mp ht with h|h
    · refine ⟨by rw [Article169.Next75A17.two h]; decide,?_⟩
      rcases mem_union.mp h with h|h
      · exact ⟨BD08.fits_some hn h, BE07.support hn h⟩
      obtain ⟨i,hi,hi'⟩ := mem_biUnion.mp h
      have hu : i < 16 := (mem_Ico.mp hi).2.trans (by decide)
      exact ⟨⟨[0,i], BM06.eligible hn hu hi'⟩, BM15.support hn hu hi'⟩
    · obtain ⟨l,_,hl⟩ := Article169.BG17.fits hn h
      exact ⟨by rw [(mem_powersetCard.mp h).2]; decide, ⟨l,hl⟩, BG17.support hn h⟩
  have nd (t : Finset ℕ) (ht : t ∈ U) : t.card ≠ 1 := by
    rcases mem_union.mp ht with h|h
    · rw [Article169.Next75A17.two h]; decide
    · rw [(mem_powersetCard.mp h).2]; decide
  have ha : Disjoint A U := disjoint_left.mpr fun t h h' ↦ by
    obtain ⟨q,_,rfl⟩ := mem_image.mp h
    exact nd _ h' (card_singleton _)
  have allInfo (t : Finset ℕ) (ht : t ∈ A ∪ U) :
      0 < t.card ∧ (∃ l, t ∈ eligible N l) ∧
      (modulus t:ℝ) * T04.width N ordinary (D t) ≤ (N:ℝ)^(0.4999:ℝ) ∧
      (modulus t:ℝ) ≤ (N:ℝ)^(0.4999:ℝ) := by
    have hN : (1:ℝ) ≤ N := by exact_mod_cast (show 1 < N from above hn).le
    rcases mem_union.mp ht with h|h
    · obtain ⟨q,hq,rfl⟩ := mem_image.mp h
      refine ⟨by simp, ⟨[Tables.level N q], (BL03.singleton_mem hn (Article169.BE15.level_lt hn hq)).mpr
        (mem_filter.mpr ⟨hq,rfl⟩)⟩, ?_, ?_⟩
      · simpa [D,modulus] using R70A12.supported hn hq
      · rw [show modulus {q} = q by simp [modulus]]
        exact (Prime55.facts hn hq).2.2.2.le.trans (rpow_le_rpow_of_exponent_le hN (by norm_num))
    obtain ⟨hc,he',hu⟩ := info t h
    rw [show D t = BE07.radius N t by simp [D, nd t h]]
    refine ⟨hc,he',width_le hn hu,?_⟩
    have hl : 1 ≤ level N ordinary (BE07.radius N t) :=
      (one_le_rpow hN (by norm_num [ordinary] : 0 ≤ ordinary)).trans (le_max_left _ _)
    exact (le_mul_of_one_le_right (Nat.cast_nonneg _) hl).trans
      (hu.trans (rpow_le_rpow_of_exponent_le hN (by norm_num)))
  have hb (t : Finset ℕ) (_ : t ∈ A ∪ U) :
      |T04.beta (up t) N ordinary (D t)| ≤ 0.00000000000001 := by
    have hv := (T10.density_le hn he (le_refl ordinary)).trans
      (one_div_le_one_div_of_le (by positivity : (0:ℝ) < 10^16)
        (pow_le_pow_right₀ (by norm_num) (by decide : 16 ≤ 10001)))
    exact (Ux06.beta_density hn (by norm_num [ordinary] : 0 < ordinary) _ _).trans
      ((mul_le_mul_of_nonneg_left hv (by norm_num : (0:ℝ) ≤ 2.9)).trans (by norm_num))
  have h := mixed_abs_sum (s := A ∪ U) (D := D) hn (fun t ht ↦ (allInfo t ht).2.2.1)
    (fun t ht ↦ (allInfo t ht).1) (fun t ht ↦ (allInfo t ht).2.1)
    (fun t ht ↦ (allInfo t ht).2.2.2) up (by norm_num) hb
  rw [sum_union ha] at h
  unfold U A at h
  rw [sum_union hd, sum_image (by intro a _ b _ hab; simpa using hab)] at h
  refine le_trans ?_ (h.trans_eq ?_)
  · refine add_le_add (sum_le_sum fun q _ ↦ ?_)
      (add_le_add (sum_le_sum fun t ht ↦ ?_) (sum_le_sum fun t ht ↦ ?_))
    · rw [show up {q} = true by simp [up],show D {q} = R70A12.wide N q by simp [D,modulus],
        show modulus {q} = q by simp [modulus]]
      exact le_rfl
    · rw [show up t = false by simp [up,Article169.Next75A17.two ht],
        show D t = BE07.radius N t by simp [D,Article169.Next75A17.two ht]]
      exact le_rfl
    · rw [show up t = true by simp [up,(mem_powersetCard.mp ht).2],
        show D t = BE07.radius N t by simp [D,(mem_powersetCard.mp ht).2]]
      exact le_rfl
  · unfold restErr
    ring

end Mixed

private theorem support (hn : threshold ≤ N) (hq : q ∈ window N) :
    (q:ℝ) * T04.width N ordinary (R70A12.wide N q) ≤ (N:ℝ)^(0.4999:ℝ) := by
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have h0 := zero_lt_one.trans hN
  have hp : (0:ℝ) < q := by exact_mod_cast (facts hq).1.pos
  have hz : Kernel53.level N ordinary (R70A12.wide N q) = R70A12.wide N q := by
    apply max_eq_right
    rw [Core53.z,R70A12.wide,le_div_iff₀ hp]
    conv_lhs =>
      rhs
      rw [← exp_log hp,← mul_div_cancel₀ (log (q:ℝ)) (log_pos hN).ne',← rpow_def_of_pos h0]
    rw [← rpow_add h0]
    exact rpow_le_rpow_of_exponent_le hN.le (by
      have h := (facts hq).2.2.2
      unfold V04.size at h
      unfold ordinary
      linarith only [h])
  change (q:ℝ) * (T17.pre N ordinary * Kernel53.level N ordinary (R70A12.wide N q)) ≤ _
  rw [hz,R70A12.wide,mul_left_comm,mul_div_cancel₀ _ hp.ne']
  refine (mul_le_mul_of_nonneg_right (Article169.R70A12.pre_bound hn) (by positivity)).trans_eq ?_
  rw [← rpow_add h0]
  norm_num

open Kernel53 in
private theorem window_error (hn : threshold ≤ N) {c B : ℝ} (hc : 0 < c) (hB : 0 ≤ B) (S : Finset ℕ) (L : ℕ → ℝ) (hw : S ⊆ window N)
    (hβ : ∀ d ∈ S, |T04.beta true N c (L d)| ≤ B)
    (hf : ∀ d ∈ S, 0 < d ∧ d.Coprime N ∧ Ideal53.separated N d c)
    (hs : ∀ d ∈ S, (d:ℝ) * T04.width N c (L d) ≤ (N:ℝ)^(0.4999:ℝ)) :
    (∑ d ∈ S, |test true N d c (L d) (realAP N) -
      Ideal53.price true N d c (L d) (T09.X N)|) ≤ (1+B) * windowErr N := by
  let P := (modulus (small N c)).divisors
  let w (x : ℕ × ℕ) := Kernel53.coeff true N c (L x.1) x.2
  let F := fun x : ℕ × ℕ => Nat.lcm x.1 x.2
  let R := (S ×ˢ P).filter fun x => w x ≠ 0
  have cop {d r : ℕ} (hd : d ∈ S) (hr : r ∈ P) : d.Coprime r :=
    Nat.Coprime.of_dvd_right (Nat.mem_divisors.mp hr).1
      (Nat.coprime_prod_right_iff.mpr (hf d hd).2.2)
  have hi : Set.InjOn F (↑R : Set (ℕ × ℕ)) := by
    rintro ⟨d,q⟩ hx ⟨e,r⟩ hy h
    obtain ⟨hd,hq⟩ := mem_product.mp (mem_filter.mp (show (d,q) ∈ R from hx)).1
    obtain ⟨he',hr⟩ := mem_product.mp (mem_filter.mp (show (e,r) ∈ R from hy)).1
    change Nat.lcm d q = Nat.lcm e r at h
    rw [(cop hd hq).lcm_eq_mul,(cop he' hr).lcm_eq_mul] at h
    have de : d = e := Nat.dvd_antisymm
      ((cop hd hr).dvd_of_dvd_mul_right (show d ∣ e*r by rw [← h]; exact dvd_mul_right _ _))
      ((cop he' hq).dvd_of_dvd_mul_right (show e ∣ d*q by rw [h]; exact dvd_mul_right _ _))
    change d*q = e*r at h
    rw [← de] at h ⊢
    rw [Nat.mul_left_cancel (hf d hd).1 h]
  have hsub : R.image F ⊆ used N := by
    intro m hm
    obtain ⟨⟨d,q⟩,hx,rfl⟩ := mem_image.mp hm
    obtain ⟨htq,hwc⟩ := mem_filter.mp hx
    obtain ⟨ht,hq⟩ := mem_product.mp htq
    obtain ⟨hd,hdn,_⟩ := hf d ht
    have hpc : (modulus (small N c)).Coprime N :=
      (Sift.coprime (mem_powerset.mpr (Subset.refl _))).symm
    have hqc := Nat.Coprime.of_dvd_left (Nat.mem_divisors.mp hq).1 hpc
    change Nat.lcm d q ∈ _
    rw [(cop ht hq).lcm_eq_mul]
    apply in_used (hw ht) (dvd_mul_right _ _)
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hd (Nat.pos_of_mem_divisors hq),
      Nat.le_floor ?_⟩,hdn.mul_left hqc⟩
    rw [Nat.cast_mul]
    have hu := (T17.coeff_bounds (D := L d) hn hc true hq).2 hwc
    exact (mul_le_mul_of_nonneg_left hu.le (Nat.cast_nonneg _)).trans (hs d ht)
  have ht : (∑ d ∈ S, |test true N d c (L d) (realAP N) -
      Ux17.center true N d c (L d)|) ≤ windowErr N := by
    calc
      _ ≤ ∑ x ∈ S ×ˢ P, |w x * Ux17.E N (F x)| := by
        rw [sum_product]
        refine sum_le_sum fun d hd => ?_
        rw [Ux17.test_eq (hf d hd).2.2]
        exact abs_sum_le_sum_abs _ _
      _ = ∑ x ∈ R, |w x * Ux17.E N (F x)| := by
        symm
        refine sum_subset (filter_subset _ _) fun x h hx => ?_
        rw [show w x = 0 from not_ne_iff.mp (fun ne => hx (mem_filter.mpr ⟨h,ne⟩)),zero_mul,abs_zero]
      _ ≤ ∑ m ∈ R.image F, |Ux17.E N m| := by
        rw [sum_image hi]
        refine sum_le_sum fun x hx => ?_
        rw [abs_mul]
        exact mul_le_of_le_one_left (abs_nonneg _) (T17.coeff_bounds (D := L x.1) hn hc true
          (mem_product.mp (mem_filter.mp hx).1).2).1
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => abs_nonneg _
  have hs' : S ⊆ used N := by
    intro d hd
    have hN : (1:ℝ) ≤ N := by exact_mod_cast (show 1 < N from above hn).le
    apply in_used (hw hd) (dvd_refl _)
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨(hf d hd).1,Nat.le_floor ?_⟩,(hf d hd).2.1⟩
    have h := (facts (hw hd)).2.2.2
    rw [V04.size, div_lt_iff₀ (log_pos (show (1:ℝ) < N by exact_mod_cast (show 1 < N from above hn))),
      ← log_rpow (zero_lt_one.trans_le hN)] at h
    exact ((log_lt_log_iff (by exact_mod_cast (hf d hd).1)
      (rpow_pos_of_pos (zero_lt_one.trans_le hN) _)).mp h).le.trans
        (rpow_le_rpow_of_exponent_le hN (by norm_num))
  have hj : (∑ d ∈ S, |Ux17.E N d|) ≤ windowErr N :=
    sum_le_sum_of_subset_of_nonneg hs' fun _ _ _ => abs_nonneg _
  refine le_trans ?_ ((add_le_add ht (mul_le_mul_of_nonneg_left hj
    hB)).trans (le_of_eq (by ring)))
  rw [mul_sum,← sum_add_distrib]
  refine sum_le_sum fun d hd => ?_
  refine (abs_sub_le _ (Ux17.center true N d c (L d)) _).trans (add_le_add le_rfl ?_)
  rw [Ux17.center,T04.center,add_sub_cancel_left,abs_mul]
  exact mul_le_mul_of_nonneg_right (hβ d hd) (abs_nonneg _)



section Euler
open Filter
open private Article169.BL02.gamma_le Article169.BL02.tilt Article169.BL02.prod_pos'
  Article169.BL02.mass_bound Article169.BL02.shifted_product Article169.BL02.prodM
  Article169.BL02.fac from Route55.L02
open private Article169.BL10.c_nonneg Article169.BL10.c_le Article169.BL10.odd_spec
  Article169.BL10.correction_bound from Route55.L10
open private Article169.BD10.cutoff from Route55.D10
open private Article169.Triples74.mass_le from TripleScale74
variable {n : ℕ}

/- Tighten BL10's elementary Euler tail at the actual available cutoff. -/
private theorem tail (s : Finset ℕ) (hs : ∀ p ∈ s, 10000000000000000 < p) :
    (0.9999999999999999:ℝ) ≤ ∏ p ∈ s, cFactor p := by
  have interval (m : ℕ) (hm : 10000000000000000 ≤ m) :
      (∏ p ∈ Icc 10000000000000001 m, cFactor p) = 0.9999999999999999 * ((m:ℝ) / (m-1)) := by
    induction m, hm using Nat.le_induction with
    | base =>
      rw [Icc_eq_empty_of_lt (by decide : (10000000000000000:ℕ) < 10000000000000001)]
      norm_num
    | succ m hm ih =>
      have h : (10000000000000000:ℝ) ≤ m := by exact_mod_cast hm
      have h0 : 0 < (m:ℝ) := by linarith
      have h1 : 0 < (m:ℝ)-1 := by linarith
      rw [prod_Icc_succ_top (Nat.succ_le_succ hm), ih, cFactor, Nat.cast_add, Nat.cast_one,
        add_sub_cancel_right]
      field_simp
      ring
  let m := 10000000000000000 + s.sup id
  have hm : 10000000000000000 ≤ m := Nat.le_add_right _ _
  have sub : s ⊆ Icc 10000000000000001 m := fun p hp =>
    mem_Icc.mpr ⟨hs p hp, (show p ≤ s.sup id from le_sup (f := id) hp).trans (Nat.le_add_left _ _)⟩
  refine le_trans ?_ (prod_le_prod_of_subset_of_le_one₀ (f := cFactor) sub
    (fun p hp => Article169.BL10.c_nonneg (lt_of_lt_of_le (by decide : 2 < 10000000000000001) (mem_Icc.mp hp).1))
    (fun p _ _ => Article169.BL10.c_le p))
  rw [interval m hm]
  have h : (10000000000000000:ℝ) ≤ m := by exact_mod_cast hm
  exact le_mul_of_one_le_right (by norm_num)
    ((one_le_div (by linarith : 0 < (m:ℝ)-1)).mpr (by linarith))

private theorem twin_prefix (hq : 10000000000000000 ≤ q) :
    0.9999999999999999 * (∏ p ∈ q.primesLE.erase 2, cFactor p) ≤ C2 := by
  apply ge_of_tendsto P13.product_converges.hasProd
  refine Filter.Eventually.of_forall fun s => ?_
  let t := s.image (fun p : OddPrime => p.val)
  have ht (p : ℕ) (hp : p ∈ t) : p.Prime ∧ 2 < p := by
    obtain ⟨a, _, rfl⟩ := mem_image.mp hp
    exact a.property
  have he : (∏ p ∈ t, cFactor p) = ∏ p ∈ s, cFactor p.val :=
    prod_image (fun _ _ _ _ h => Subtype.ext h)
  rw [← he, ← prod_filter_mul_prod_filter_not t (fun p => p ≤ q) cFactor, mul_comm (0.9999999999999999:ℝ)]
  have sub : t.filter (· ≤ q) ⊆ q.primesLE.erase 2 := by
    intro p hp
    obtain ⟨h, hl⟩ := mem_filter.mp hp
    exact mem_erase.mpr ⟨(ht p h).2.ne', Nat.mem_primesLE.mpr ⟨hl, (ht p h).1⟩⟩
  exact mul_le_mul (prod_le_prod_of_subset_of_le_one₀ sub
    (fun _ hp => Article169.BL10.c_nonneg (Article169.BL10.odd_spec hp)) (fun p _ _ => Article169.BL10.c_le p))
    (tail _ fun _ hp => hq.trans_lt (not_le.mp (mem_filter.mp hp).2))
    (by norm_num) (prod_nonneg fun p hp => Article169.BL10.c_nonneg (ht p (mem_filter.mp hp).1).2)

private theorem density_euler (hn : 0 < N) (he : Even N) (hq : 10000000000000000 ≤ q) :
    0.9999999999999999 * (Q11.density (q.primesLE.filter fun p => ¬p ∣ N) *
      (∏ p ∈ q.primesLE, X02.factor p)) ≤ 2 * CN N := by
  rw [Article169.BL10.euler_identity he (by omega), mul_left_comm, ← mul_assoc (0.9999999999999999:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine mul_le_mul (twin_prefix hq) (Article169.BL10.correction_bound hn q) ?_
    (le_trans (by norm_num) P13.c2.le)
  refine prod_nonneg fun p hp => ?_
  have h : (2:ℝ) < p := by exact_mod_cast Article169.BL10.odd_spec (mem_filter.mp hp).1
  exact div_nonneg (by linarith) (by linarith)

/-- Pair the exact Euler exponential with the reciprocal Mertens product.
This avoids two independent Euler-constant roundings. -/
private theorem cancel (hn : 1 ≤ n) (hl : 10^60 ≤ log n) :
    0.999999999999999999 * exp eulerMascheroniConstant * log n ≤
      ∏ p ∈ primes n, X02.factor p := by
  let a : ℝ := 1 / 10^25
  have ha : 0 < a := by unfold a; norm_num
  have hp := Article169.BL02.prod_pos' ha.le n
  have hm := Article169.BL02.prod_pos' (le_refl (0:ℝ)) n
  have hL : 0 < log n := by linarith only [hl]
  have hscale := mul_le_mul_of_nonneg_left (Article169.BL02.mass_bound n) ha.le
  have hlog := log_le_log (mul_pos ha hL) hscale
  have hg := Article169.BL02.gamma_le ((mul_pos ha hL).trans_le hscale)
  have h : (- (11*a) + eulerMascheroniConstant) + log (a * log n) +
      log (Article169.BL02.prodM 0 n) ≤ log (Article169.BL02.prodM a n) := by
    linarith only [hlog,hg,Article169.BL02.tilt ha n]
  rw [← exp_le_exp,exp_add,exp_add,exp_add,exp_log (mul_pos ha hL),exp_log hm,exp_log hp] at h
  have ht : (n:ℝ)^(-a) ≤ 1 / 10^25 := by
    rw [rpow_def_of_pos (by exact_mod_cast (show 0 < n from hn)), mul_neg, exp_neg]
    have hu : 10^25 ≤ log n * a := by unfold a; linarith only [hl]
    rw [← one_div]
    exact one_div_le_one_div_of_le (by positivity)
      (hu.trans ((le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _)))
  have hlo := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (add_one_le_exp (-(11*a))) (exp_pos eulerMascheroniConstant).le)
    (mul_pos ha hL).le) hm.le).trans h
  have hhi := (mul_le_mul_of_nonneg_right (sub_le_sub_left ht 1) hp.le).trans
    (Article169.BL02.shifted_product ha hn)
  have hu := (mul_le_mul_of_nonneg_left hlo (by norm_num : (0:ℝ) ≤ 1 - 1/10^25)).trans hhi
  have hv : 0.999999999999999999 * exp eulerMascheroniConstant * log n *
      Article169.BL02.prodM 0 n ≤ 1 := by
    unfold a at hu
    linarith only [hu]
  have heq : Article169.BL02.prodM 0 n = (∏ p ∈ primes n, X02.factor p)⁻¹ := by
    rw [Article169.BL02.prodM, ← prod_inv_distrib]
    refine prod_congr rfl fun p _ => ?_
    rw [Article169.BL02.fac,sub_zero,rpow_neg_one,X02.factor,inv_inv]
  have hprod : 0 < ∏ p ∈ primes n, X02.factor p :=
    prod_pos fun _ h => zero_lt_one.trans_le (X02.factor_ge (mem_filter.mp h).2)
  rwa [heq, ← div_eq_mul_inv,div_le_iff₀ hprod,one_mul] at hv

private theorem density_joint (hn : threshold ≤ N) (he : Even N) :
    Q11.density (small N ordinary) * cBuchstab ≤
      45.960000000000006 * CN N / log N := by
  have hn' : 0 < N := zero_lt_one.trans (above hn)
  have hp : 0 < (N:ℝ) := by exact_mod_cast hn'
  let n := Cut.z N ordinary
  have hz : ordinary * log N ≤ log n := by
    rw [← log_rpow hp]
    exact log_le_log (rpow_pos_of_pos hp _) (Nat.le_ceil _)
  have hl : 10^60 ≤ log n := by
    unfold ordinary at hz
    linarith only [hz,K15.huge hn]
  have hpos : 0 < (n:ℝ) := by
    by_contra! h
    rw [le_antisymm h (Nat.cast_nonneg _), log_zero] at hl
    norm_num at hl
  have hq : 10000000000000000 ≤ n - 1 := by
    have h : (10000000000000001:ℝ) ≤ n := by linarith only [hl, log_le_sub_one_of_pos hpos]
    have hn'' : 10000000000000001 ≤ n := by exact_mod_cast h
    omega

  have hh := density_euler hn' he hq
  rw [← Nat.primesBelow_eq_primesLE_sub_one] at hh
  change 0.9999999999999999 * (Q11.density ((primes n).filter fun p ↦ ¬p ∣ N) *
    (∏ p ∈ primes n, X02.factor p)) ≤ 2 * CN N at hh
  rw [← Article169.BD10.cutoff hn (by norm_num [ordinary] : ordinary ≤ 1)] at hh
  have h := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hz
      (by positivity : 0 ≤ 0.999999999999999999 * exp eulerMascheroniConstant)).trans
        (cancel (by omega) hl)) (positive_density he ordinary).le
  rw [le_div_iff₀ (log_pos (by exact_mod_cast (show 1 < N from above hn)))]
  unfold cBuchstab
  unfold ordinary at h hh ⊢
  linarith only [h,hh,Sector.cn N]

theorem joint_scale (hn : threshold ≤ N) (he : Even N) :
    T09.X N * Q11.density (small N ordinary) * cBuchstab ≤
      45.960000000000011 * H N := by
  have hl : 0 < log N := by linarith only [K15.huge hn]
  have hc : 0 < CN N := by linarith only [Sector.cn N]
  rw [mul_assoc]
  refine ((mul_le_mul_of_nonneg_left (density_joint hn he) (BL01.mass_nonneg N)).trans
    (mul_le_mul_of_nonneg_right (Article169.Triples74.mass_le hn) (by positivity))).trans ?_
  have hh : 0 < H N := P13.hpos (above hn)
  rw [show 1.0000000000000001 * (N:ℝ) / log N * (45.960000000000006 * CN N / log N)
      = (1.0000000000000001 * 45.960000000000006) * H N by unfold H; ring]
  exact mul_le_mul_of_nonneg_right (by norm_num) hh.le

end Euler

private theorem precise_cap {a s y : ℝ} {D : ℝ} (hn : threshold ≤ N) (hD : (N:ℝ)^a ≤ D)
    (hs : 0 < s) (hsa : s * ordinary ≤ a) (hF : buchstabF cBuchstab s ≤ y) :
    Kernel53.factor true N ordinary D ≤ y + 1/10^16 := by
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have hp := zero_lt_one.trans hN
  have hz : 0 < log (Core53.z N ordinary) := by
    rw [Core53.z, log_rpow hp]
    exact mul_pos (by norm_num [ordinary]) (log_pos hN)
  have hl : s ≤ log (Kernel53.level N ordinary D) / log (Core53.z N ordinary) := by
    rw [le_div_iff₀ hz]
    refine le_trans ?_ (log_le_log (rpow_pos_of_pos hp a) (hD.trans (le_max_right _ _)))
    rw [Core53.z, log_rpow hp, log_rpow hp, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hsa (log_pos hN).le
  have h := buchstabF_antitoneOn cBuchstab_pos (Set.mem_Ioi.mpr hs)
    (Set.mem_Ioi.mpr (hs.trans_le hl)) hl
  have he : 25000 * Mertens52.eps ≤ 1 / 10^16 := by
    rw [S12.preGen_error]
    exact one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num) (by decide : 16 ≤ 9995))
  exact add_le_add (h.trans hF) he

private def rateCap (x : ℝ) := 4.00000000000001 / (0.499899999999-x) + 1/10^12
private def rate (x : ℝ) := (0.36935-x) * rateCap x
private def chargeAt (N q : ℕ) := rate (V04.size N q) / ((q:ℝ)-1)

private theorem scalar_le (hn : threshold ≤ N) (he : Even N) (hq : q ∈ window N) :
    scalar N (R70A12.wide N q) ≤ H N * rateCap (V04.size N q) := by
  obtain ⟨pr,_,hl,hu⟩ := facts hq
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have h0 := zero_lt_one.trans hN
  have hp : (0:ℝ) < q := by exact_mod_cast pr.pos
  have hd : (N:ℝ)^(0.499899999999 - V04.size N q) ≤ R70A12.wide N q := by
    rw [R70A12.wide,rpow_sub h0,show (N:ℝ) ^ V04.size N q = q by
      rw [rpow_def_of_pos h0,V04.size,mul_div_cancel₀ _ (log_pos hN).ne',exp_log hp]]
  have h : 0 < (0.499899999999-V04.size N q)*11.49 := by linarith only [hu]
  have hh : 0 < 0.499899999999 - V04.size N q := by linarith only [hu]
  have hk : Kernel53.factor true N ordinary (R70A12.wide N q) ≤
      cBuchstab / ((0.499899999999 - V04.size N q)*11.49) + 1/10^16 := by
    refine precise_cap hn hd h (by unfold ordinary; exact le_of_eq (by ring)) ?_
    rw [buchstabF_on_zero_three _ h (by linarith only [hl])]
  unfold scalar
  rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_left hk
    (mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le)).trans ?_
  unfold rateCap
  rw [mul_add,mul_add]
  apply add_le_add
  · rw [← mul_div_assoc,← mul_div_assoc]
    refine (div_le_div_of_nonneg_right (joint_scale hn he) h.le).trans ?_
    rw [div_mul_eq_div_div_swap]
    exact div_le_div_of_nonneg_right (by rw [div_le_iff₀ (by norm_num)]; linarith only [P13.hpos (above hn)]) hh.le
  · linarith only [Triples74.scale hn he,P13.hpos (above hn)]

private theorem progression (hn : threshold ≤ N) (he : Even N) (hq : q ∈ window N) :
    wt N q * S14.count N q ≤ H N * chargeAt N q +
      0.07485 * excess N (R70A12.wide N) q := by
  obtain ⟨pr,_,hl,hu⟩ := facts hq
  have hh : S14.count N q ≤ scalar N (R70A12.wide N q) / ((q:ℝ)-1) +
      excess N (R70A12.wide N) q := by
    rw [Prime55.count_eq]
    refine (Test53.tests hn he (by norm_num [ordinary] : 0 < ordinary) q (R70A12.wide N q)).2.trans ?_
    have hv := (abs_le.mp (le_refl (excess N (R70A12.wide N) q))).2
    unfold excess at *
    rw [Ideal53.price,Nat.totient_prime pr,Nat.cast_sub pr.one_le,Nat.cast_one,
      div_mul_eq_mul_div] at hv ⊢
    unfold scalar
    linarith only [hv]
  have hw : 0 ≤ wt N q := sub_nonneg.mpr hu.le
  refine (mul_le_mul_of_nonneg_left hh hw).trans ?_
  rw [mul_add]
  refine add_le_add ?_ (mul_le_mul_of_nonneg_right (by unfold wt; linarith only [hl]) (abs_nonneg _))
  refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (scalar_le hn he hq)
    (sub_nonneg.mpr (by exact_mod_cast pr.one_le))) hw).trans_eq ?_
  unfold chargeAt rate wt
  ring

private theorem sieve (hn : threshold ≤ N) (he : Even N) :
    major N ≤ H N * (∑ q ∈ window N, chargeAt N q) +
      0.07485 * (1.00000000000001 * windowErr N) := by
  have h : (∑ q ∈ window N, excess N (R70A12.wide N) q) ≤
      1.00000000000001 * windowErr N := by
    rw [show (1.00000000000001:ℝ) = 1 + 0.00000000000001 by norm_num]
    refine window_error hn (by norm_num [ordinary] : 0 < ordinary) (by norm_num)
      (window N) (R70A12.wide N) (Subset.refl _) ?_ ?_ (fun _ hq ↦ support hn hq)
    · intro q _
      refine (BL04.beta_small hn he le_rfl _).trans ?_
      have hpow : (10:ℝ)^16 ≤ 10^10001 := pow_le_pow_right₀ (by norm_num) (by decide)
      exact (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hpow).trans (by norm_num)
    · intro q hq
      obtain ⟨hp,hc,hl,_⟩ := facts hq
      exact ⟨hp.pos,hc,V04.coprime_small hp ((by norm_num [ordinary] : ordinary ≤ 0.2945).trans hl)⟩
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 0.07485)))
  rw [mul_sum,mul_sum,← sum_add_distrib]
  exact sum_le_sum fun _ hq => progression hn he hq


/-- Retain only the error on the moduli that do not contain a window prime. -/
theorem joint_floor (hn : threshold ≤ N) (he : Even N) :
    65.058996053481312874 * (H N + 0.999999999999 * (H N / log N)) +
      5.3207547 * Third58.refund N + 28.8436751 * pairErr N + 25.6738637 * singleErr N +
      40.504052400000405040524 * windowErr N -
      18.00000000000018 * totalErr N - 22.504052400000405040524 * R70A12.markedErr N ≤
      Budget64.S N := by
  obtain ⟨h,h'⟩ := Next75A17.pure_bounds hn he
  linarith only [B76N17.directional hn he, joint_error hn he, partition N, h',
    (le_max_right _ _).trans h]

section Integration
open MeasureTheory intervalIntegral

/-- Abel summation under the one-sided Mertens bound. The strict cutoff
allows a direct use of the interval bound even if the endpoint is prime. -/
private theorem abel {a u : ℝ} (s : Finset ℕ) (w z : ℕ → ℝ) (P g A M : ℝ → ℝ)
    (hau : a ≤ u) (hz : ∀ p ∈ s, a ≤ z p ∧ z p ≤ u)
    (hc : ContinuousOn M (Set.Icc a u)) (hg : ContinuousOn g (Set.Icc a u))
    (hp : P u = 0) (hg0 : ∀ t ∈ Set.Icc a u, 0 ≤ g t)
    (hP : ∀ t ∈ Set.Icc a u, HasDerivAt (fun x ↦ -P x) (g t) t)
    (hA : ∀ t ∈ Set.Icc a u, HasDerivAt A (g t * M t) t)
    (hm : ∀ t ∈ Set.Icc a u, (∑ p ∈ s, if z p < t then w p else 0) ≤ M t) :
    (∑ p ∈ s, P (z p) * w p) ≤ A u - A a := by
  let f (p : ℕ) (t : ℝ) := g t * (if z p < t then w p else 0)
  have hf (p : ℕ) : f p = (Set.Ioi (z p)).indicator (fun t ↦ g t * w p) := by
    funext t
    simp [f,Set.indicator,mul_ite]
  have gi : IntervalIntegrable g volume a u := hg.intervalIntegrable_of_Icc hau
  have hi (p : ℕ) (_ : p ∈ s) : IntervalIntegrable (f p) volume a u := by
    rw [hf,intervalIntegrable_iff]
    exact (intervalIntegrable_iff.mp (gi.mul_const _)).indicator measurableSet_Ioi
  have he (p : ℕ) (h : p ∈ s) :
      (∫ t in a..u, f p t) = P (z p) * w p := by
    obtain ⟨hl,hu⟩ := hz p h
    have hs : Set.Ioc a u ∩ Set.Ioi (z p) = Set.Ioc (z p) u := by
      ext t
      simp only [Set.mem_inter_iff,Set.mem_Ioc,Set.mem_Ioi]
      exact ⟨fun h ↦ ⟨h.2,h.1.2⟩,fun h ↦ ⟨⟨hl.trans_lt h.1,h.2⟩,h.1⟩⟩
    have hs' : Set.uIcc (z p) u ⊆ Set.Icc a u := by
      rw [Set.uIcc_of_le hu]
      exact Set.Icc_subset_Icc hl le_rfl
    rw [hf,integral_of_le hau,setIntegral_indicator measurableSet_Ioi,hs,
      ← integral_of_le hu,intervalIntegral.integral_mul_const,
      integral_eq_sub_of_hasDerivAt (fun t ht ↦ hP t (hs' ht))
        (gi.mono_set (by rw [Set.uIcc_of_le hau]; exact hs')),hp]
    ring
  have hj : IntervalIntegrable (fun t ↦ g t * M t) volume a u :=
    (hg.mul hc).intervalIntegrable_of_Icc hau
  have h : (∫ t in a..u, ∑ p ∈ s, f p t) ≤ ∫ t in a..u, g t * M t := by
    refine intervalIntegral.integral_mono_on hau ?_ hj fun t ht ↦ ?_
    · convert IntervalIntegrable.sum s hi using 1
      funext t
      rw [Finset.sum_apply]
    · simp only [f,← mul_sum]
      exact mul_le_mul_of_nonneg_left (hm t ht) (hg0 t ht)
  rw [integral_eq_sub_of_hasDerivAt (by rw [Set.uIcc_of_le hau]; exact hA : ∀ t ∈ Set.uIcc a u,
    HasDerivAt A (g t * M t) t) hj, intervalIntegral.integral_finsetSum hi,sum_congr rfl he] at h
  exact h

private theorem layer (hn : threshold ≤ N) {t : ℝ} (ht : 0.2945 ≤ t) :
    (∑ q ∈ window N, if V04.size N q < t then 1/((q:ℝ)-1) else 0) ≤
      log (t / 0.2945) + 1/10^12 := by
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have cut (q : ℕ) (hp : q.Prime) (b : ℝ) :
      q < Cut.z N b ↔ V04.size N q < b := by
    rw [Cut.z,Nat.lt_ceil,V04.size,div_lt_iff₀ (log_pos hN),← log_rpow (zero_lt_one.trans hN),
      log_lt_log_iff (by exact_mod_cast hp.pos) (rpow_pos_of_pos (zero_lt_one.trans hN) _)]
  rw [← sum_filter]
  refine le_trans ?_ (BL09.interval_sharp hn (by norm_num) ht)
  refine sum_le_sum_of_subset_of_nonneg ?_ ?_
  · intro q hq
    obtain ⟨hm,hu⟩ := mem_filter.mp hq
    obtain ⟨pr,_,hl,_⟩ := facts hm
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_range.mpr ((cut q pr t).mpr hu),pr⟩,
      fun e => hl.not_gt ((cut q pr _).mp (mem_range.mp (mem_filter.mp e).1))⟩
  · intro q hq _
    exact one_div_nonneg.mpr (sub_nonneg.mpr (by
      exact_mod_cast (mem_filter.mp (mem_sdiff.mp hq).1).2.one_le))

/-- The primitive for the weight times the reciprocal prime density. -/
private def area (a u d c e x : ℝ) :=
  c * ((u/d) * log (x/a) + (1-u/d) * log ((d-x)/(d-a))) +
    e * (u * log (x/a) - (x-a))
private def price (u d c e x : ℝ) := (u-x) * (c/(d-x) + e)
private def slope (u d c e x : ℝ) := c*(d-u)/(d-x)^2 + e

private theorem price_deriv {u d c e t : ℝ} (ht : t < d) :
    HasDerivAt (fun x ↦ -price u d c e x) (slope u d c e t) t := by
  have hn := (sub_pos.mpr ht).ne'
  have h := hasDerivAt_id' t
  unfold price slope
  convert ((h.const_sub u).mul (((hasDerivAt_const t c).div (h.const_sub d) hn).add_const e)).neg using 1
  simp only [Pi.div_apply]
  field_simp
  ring

private theorem area_slope {a u d c e t : ℝ} (ha : 0 < a) (hat : a ≤ t) (ht : t < d) :
    HasDerivAt (area a u d c e) (price u d c e t / t) t := by
  have ht' := ha.trans_le hat
  have hda := sub_pos.mpr (hat.trans_lt ht)
  have hdt := sub_pos.mpr ht
  have hd := ht'.trans ht
  have h := hasDerivAt_id' t
  have h₁ := (h.div_const a).log (div_pos ht' ha).ne'
  have h₂ := ((h.const_sub d).div_const (d-a)).log (div_pos hdt hda).ne'
  unfold area
  convert (((h₁.const_mul (u/d)).add (h₂.const_mul (1-u/d))).const_mul c).add
    (((h₁.const_mul u).sub (h.sub_const a)).const_mul e) using 1
  unfold price
  field_simp
  ring

private theorem area_deriv {a u d c e t : ℝ} (ha : 0 < a) (hat : a ≤ t) (ht : t < d) :
    HasDerivAt (fun x ↦ -price u d c e x * (log (x/a) + e) + area a u d c e x)
      (slope u d c e t * (log (t/a) + e)) t := by
  have ht' := ha.trans_le hat
  have h₁ := ((hasDerivAt_id' t).div_const a).log (div_pos ht' ha).ne'
  have ha' := area_slope (u := u) (c := c) (e := e) ha hat ht
  convert ((price_deriv ht).mul (h₁.add_const e)).add ha' using 1
  field_simp
  ring

private theorem integrate {a u d c e : ℝ} (ha : 0 < a) (hau : a ≤ u) (hud : u < d)
    (hc : 0 ≤ c) (he : 0 ≤ e) (s : Finset ℕ) (w z : ℕ → ℝ)
    (hz : ∀ p ∈ s, a ≤ z p ∧ z p ≤ u)
    (hm : ∀ t ∈ Set.Icc a u, (∑ p ∈ s, if z p < t then w p else 0) ≤ log (t/a) + e) :
    (∑ p ∈ s, price u d c e (z p) * w p) ≤ area a u d c e u + price u d c e a * e := by
  have hm' : ContinuousOn (fun t ↦ log (t/a) + e) (Set.Icc a u) := by
    refine ContinuousOn.add (ContinuousOn.log (continuousOn_id.div_const a) ?_) continuousOn_const
    exact fun _ ht ↦ (div_pos (ha.trans_le ht.1) ha).ne'
  have hg : ContinuousOn (slope u d c e) (Set.Icc a u) := by
    unfold slope
    refine ContinuousOn.add (continuousOn_const.div
      ((continuousOn_const.sub continuousOn_id).pow 2) ?_) continuousOn_const
    exact fun _ ht ↦ pow_ne_zero 2 (sub_pos.mpr (ht.2.trans_lt hud)).ne'
  refine (abel s w z (price u d c e) (slope u d c e)
    (fun x ↦ -price u d c e x * (log (x/a) + e) + area a u d c e x)
    _ hau hz hm' hg (by simp [price]) ?_ ?_ ?_ hm).trans_eq ?_
  · intro t _
    exact add_nonneg (div_nonneg (mul_nonneg hc (sub_nonneg.mpr hud.le)) (sq_nonneg _)) he
  · exact fun _ ht ↦ price_deriv (ht.2.trans_lt hud)
  · exact fun _ ht ↦ area_deriv ha ht.1 (ht.2.trans_lt hud)
  · have hp : price u d c e u = 0 := by simp [price]
    have h0 : area a u d c e a = 0 := by
      simp [area,div_self ha.ne',div_self (sub_pos.mpr (hau.trans_lt hud)).ne']
    rw [hp,h0,div_self ha.ne',log_one]
    ring

private theorem first_log : log ((0.36935:ℝ)/0.2945) ≤ 0.226465700883106 := by
  rw [log_le_iff_le_exp (by norm_num)]
  refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 13)
  norm_num [sum_range_succ,Nat.factorial]

private theorem second_log :
    log (((0.499899999999:ℝ)-0.36935)/(0.499899999999-0.2945)) ≤ -0.45320300235211 := by
  let x : ℝ := (0.36935-0.2945)/(2*0.499899999999-0.36935-0.2945)
  have h := Real.sum_range_le_log_div (by norm_num [x] : 0 ≤ x) (by norm_num [x]) 12
  rw [show (1+x)/(1-x) = (((0.499899999999:ℝ)-0.36935)/(0.499899999999-0.2945))⁻¹
    by norm_num [x], log_inv] at h
  have hh : (0.45320300235211:ℝ)/2 ≤
      ∑ i ∈ range 12, x^(2*i+1)/(2*(i:ℝ)+1) := by
    norm_num [x,sum_range_succ]
  linarith only [h,hh]

private theorem continuous_bound :
    area 0.2945 0.36935 0.499899999999 4.00000000000001 (1/10^12) 0.36935 +
      price 0.36935 0.499899999999 4.00000000000001 (1/10^12) 0.2945 * (1/10^12)
      ≤ 0.195874812280799 := by
  unfold area price
  linarith only [first_log,second_log]

private theorem integral (hn : threshold ≤ N) :
    (∑ q ∈ window N, chargeAt N q) ≤ 0.195874812280799 := by
  refine le_trans ?_ continuous_bound
  have h := integrate (by norm_num : (0:ℝ) < 0.2945)
    (by norm_num : (0.2945:ℝ) ≤ 0.36935) (by norm_num : (0.36935:ℝ) < 0.499899999999)
    (by norm_num : (0:ℝ) ≤ 4.00000000000001) (by norm_num : (0:ℝ) ≤ 1/10^12)
    (window N) (fun q ↦ 1/((q:ℝ)-1)) (V04.size N)
    (fun q hq ↦ ⟨(facts hq).2.2.1,(facts hq).2.2.2.le⟩) (fun _ ht ↦ layer hn ht.1)
  simpa only [chargeAt,rate,rateCap,price,mul_one_div] using h

end Integration

theorem budget (hn : threshold ≤ N) (he : Even N) :
    (18/0.10805) * major N ≤
      32.63069524345 * H N + 12.46922720963 * windowErr N := by
  linarith only [sieve hn he,mul_le_mul_of_nonneg_right (integral hn) (P13.hpos (above hn)).le,
    P13.hpos (above hn),window_nonneg N]

/-- The same exact refund as the marked account, with only its local error. -/
theorem actual_residue (hn : threshold ≤ N) (he : Even N) :
    (∑ p ∈ A76N10.emptyRows N, U20.residual N (N-p)) + B76N10.refund N ≤
      32.63069524345 * H N + 12.46922720963 * windowErr N := by
  rw [B76N10.balance]
  exact budget hn he

theorem empty_local (hn : threshold ≤ N) (he : Even N) :
    18 * ((A76N10.emptyRows N).card : ℝ) + B76N10.refund N ≤
      32.63069524345 * H N + 12.46922720963 * windowErr N := by
  have h := actual_residue hn he
  rw [sum_congr rfl (fun p hp ↦ A76N10.empty_price (N := N) (p := p) hp),
    sum_const,nsmul_eq_mul,mul_comm] at h
  exact h

theorem empty_upper (hn : threshold ≤ N) (he : Even N) :
    18 * ((A76N10.emptyRows N).card : ℝ) ≤
      32.63069524345 * H N + 12.46922720963 * totalErr N - B76N10.refund N := by
  linarith only [empty_local hn he,window_le N]

/-- The former unmarked term now uses no additional global error. -/
theorem net_empty (hn : threshold ≤ N) (he : Even N) :
    32.428300810031312874 * H N + 65.058996053416253877946518687126 * (H N / log N) +
      5.3207547 * Third58.refund N + 28.8436751 * pairErr N + 25.6738637 * singleErr N +
      28.034825190370405040524 * windowErr N +
      22.504052400000405040524 * (totalErr N - R70A12.markedErr N) -
      40.504052400000585040524 * totalErr N ≤
      Budget64.S N - 18 * ((A76N10.emptyRows N).card : ℝ) - B76N10.refund N := by
  linarith only [joint_floor hn he,empty_local hn he]

def bonus (N : ℕ) :=
  65.058996053416253877946518687126 * (H N / log N) +
  5.3207547 * Third58.refund N + 28.8436751 * pairErr N + 25.6738637 * singleErr N +
  28.034825190370405040524 * windowErr N +
  22.504052400000405040524 * (totalErr N - R70A12.markedErr N)

theorem bonus_nonneg (hn : threshold ≤ N) : 0 ≤ bonus N := by
  have hf : 0 ≤ Third58.refund N := sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  have hp : 0 ≤ pairErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  have hs : 0 ≤ singleErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  unfold bonus
  linarith only [hf,hp,hs,window_nonneg N,R70A12.marked_le N,
    div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)]

theorem marked_with_bonus (hn : threshold ≤ N) (he : Even N) :
    19.034025343261312873 * H N + bonus N - 280.481560800000585040524 * totalErr N -
      Sieve76.marked N < 18 * (D b170 N : ℝ) := by
  have h := B76N06.bill hn he
  rw [B76N06.low,A76N10.split_low] at h
  unfold bonus Sieve76.marked
  linarith only [net_empty hn he,A76N20.account hn,h,P13.hpos (above hn)]

theorem marked_count (hn : threshold ≤ N) (he : Even N) :
    19.034025343261312873 * H N - 280.481560800000585040524 * totalErr N -
      Sieve76.marked N < 18 * (D b170 N : ℝ) := by
  linarith only [marked_with_bonus hn he,bonus_nonneg hn]


section Sharpness
open intervalIntegral
private theorem optimal {a u d b : ℝ} (ha : 0 < a) (hau : a ≤ u) (hud : u < d)
    (hab : a ≤ b) (hbd : b < d) :
    area a u d 4 0 b ≤ area a u d 4 0 u := by
  let f := area a u d 4 0
  let g := fun t ↦ price u d 4 0 t / t
  have h (t : ℝ) (ht : t ∈ Set.Ico a d) : HasDerivAt f (g t) t :=
    area_slope ha ht.1 ht.2
  have hcont : ContinuousOn f (Set.Ico a d) :=
    fun t ht ↦ (h t ht).continuousAt.continuousWithinAt
  rcases le_total b u with hbu | hub
  · have sub : Set.Icc a u ⊆ Set.Ico a d := fun _ ht ↦ ⟨ht.1,ht.2.trans_lt hud⟩
    have hm : MonotoneOn f (Set.Icc a u) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := g) (convex_Icc _ _)
        (hcont.mono sub) (fun t ht ↦ (h t (sub (interior_subset ht))).hasDerivWithinAt) ?_
      intro t ht
      obtain ⟨hl,hr⟩ := (show t ∈ Set.Icc a u from interior_subset ht)
      unfold g price
      exact div_nonneg (mul_nonneg (sub_nonneg.mpr hr)
        (add_nonneg (div_nonneg (by norm_num) (sub_nonneg.mpr (hr.trans hud.le))) le_rfl))
        (ha.le.trans hl)
    exact hm ⟨hab,hbu⟩ ⟨hau,le_rfl⟩ hbu
  · have sub : Set.Icc u b ⊆ Set.Ico a d := fun _ ht ↦ ⟨hau.trans ht.1,ht.2.trans_lt hbd⟩
    have hm : AntitoneOn f (Set.Icc u b) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := g) (convex_Icc _ _)
        (hcont.mono sub) (fun t ht ↦ (h t (sub (interior_subset ht))).hasDerivWithinAt) ?_
      intro t ht
      obtain ⟨hl,hr⟩ := (show t ∈ Set.Icc u b from interior_subset ht)
      unfold g price
      exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hl)
        (add_nonneg (div_nonneg (by norm_num) (sub_nonneg.mpr (hr.trans hbd.le))) le_rfl))
        ((ha.le.trans hau).trans hl)
    exact hm ⟨le_rfl,hub⟩ ⟨hub,le_rfl⟩ hub

private theorem lower_line {a u d b l r : ℝ} (ha : 0 < a) (hau : a ≤ u) (hud : u < d)
    (hab : a ≤ b) (hbd : b < d)
    (hl : l ≤ log (b/a)) (hr : log ((d-a)/(d-b)) ≤ r)
    (h : 32.6306952428 * (3*u-1) * d ≤ 72 * (u*l - (d-u)*r)) :
    32.6306952428 * (3*u-1) ≤ 18 * area a u d 4 0 u := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (optimal ha hau hud hab hbd) (by norm_num))
  have hd := (ha.trans_le hau).trans hud
  apply le_of_mul_le_mul_right _ hd
  refine h.trans ?_
  have e : log ((d-b)/(d-a)) = -log ((d-a)/(d-b)) := by rw [← log_inv, inv_div]
  unfold area
  rw [e]
  have ht := mul_le_mul_of_nonneg_left hl (ha.trans_le hau).le
  have hv := mul_le_mul_of_nonneg_left hr (sub_nonneg.mpr hud.le)
  field_simp
  linarith only [ht,hv]

private theorem left0 : 0.226465700883105 ≤ log ((0.36935:ℝ)/0.2945) := by
  let x : ℝ := (0.36935-0.2945)/(0.36935+0.2945)
  have h := Real.sum_range_le_log_div (by norm_num [x] : 0 ≤ x) (by norm_num [x]) 10
  rw [show (1+x)/(1-x) = (0.36935:ℝ)/0.2945 by norm_num [x]] at h
  have hh : (0.226465700883105:ℝ)/2 ≤ ∑ i ∈ range 10, x^(2*i+1)/(2*(i:ℝ)+1) := by
    norm_num [x,sum_range_succ]
  linarith only [h,hh]

private theorem right0 : log (((0.499899999999:ℝ)-0.2945)/(0.499899999999-0.36935)) ≤
    0.453203002352112 := by
  rw [log_le_iff_le_exp (by norm_num)]
  refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 16)
  norm_num [sum_range_succ,Nat.factorial]

private theorem left1 : 0.226466242374768 ≤ log ((0.3693502:ℝ)/0.2945) := by
  let x : ℝ := (0.3693502-0.2945)/(0.3693502+0.2945)
  have h := Real.sum_range_le_log_div (by norm_num [x] : 0 ≤ x) (by norm_num [x]) 10
  rw [show (1+x)/(1-x) = (0.3693502:ℝ)/0.2945 by norm_num [x]] at h
  have hh : (0.226466242374768:ℝ)/2 ≤ ∑ i ∈ range 10, x^(2*i+1)/(2*(i:ℝ)+1) := by
    norm_num [x,sum_range_succ]
  linarith only [h,hh]

private theorem right1 : log (((0.499899999999:ℝ)-0.2945)/(0.499899999999-0.3693502)) ≤
    0.453204534333370 := by
  rw [log_le_iff_le_exp (by norm_num)]
  refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 16)
  norm_num [sum_range_succ,Nat.factorial]

/-- With the same BV level, even exact integration of the linear tariff
against the ideal density 4/(x*(d-x)) leaves at most 0.00000000065
of our main coefficient to save by moving the cut. This concerns the continuous
pricing method alone. -/
theorem cut_floor {u : ℝ} (hu : 1/3 < u) (hd : u < 0.499899999999) :
    32.6306952428 ≤ (18/(3*u-1)) *
      ∫ x in (0.2945:ℝ)..u, (u-x) * (4/(0.499899999999-x)) / x := by
  have ha : (0.2945:ℝ) ≤ u := by linarith
  have h0 : 0 < 3*u-1 := by linarith
  have hf : ∀ t ∈ Set.uIcc (0.2945:ℝ) u,
      HasDerivAt (area 0.2945 u 0.499899999999 4 0)
        ((u-t) * (4/(0.499899999999-t)) / t) t := by
    rw [Set.uIcc_of_le ha]
    intro t ht
    simpa only [price,add_zero] using area_slope (u := u) (c := 4) (e := 0)
      (by norm_num : (0:ℝ) < 0.2945) ht.1 (ht.2.trans_lt hd)
  have hc : ContinuousOn (fun x : ℝ ↦ (u-x) * (4/(0.499899999999-x)) / x)
      (Set.Icc 0.2945 u) := by
    refine ((continuousOn_const.sub continuousOn_id).mul (continuousOn_const.div
      (continuousOn_const.sub continuousOn_id) ?_)).div continuousOn_id ?_
    · exact fun _ ht ↦ (sub_pos.mpr (ht.2.trans_lt hd)).ne'
    · exact fun _ ht ↦ ((by norm_num : (0:ℝ) < 0.2945).trans_le ht.1).ne'
  rw [integral_eq_sub_of_hasDerivAt hf (hc.intervalIntegrable_of_Icc ha),
    show area 0.2945 u 0.499899999999 4 0 0.2945 = 0 by norm_num [area],
    sub_zero,div_mul_eq_mul_div,le_div_iff₀ h0]
  rcases le_total u 0.3693502 with h|h
  · exact lower_line (by norm_num) ha hd (by norm_num) (by norm_num) left0 right0 (by linarith only [h])
  · exact lower_line (by norm_num) ha hd (by norm_num) (by norm_num) left1 right1 (by linarith only [h])

end Sharpness

end Article169.A77N10
