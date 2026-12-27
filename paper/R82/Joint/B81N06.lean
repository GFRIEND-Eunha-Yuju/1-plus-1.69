import A81N06
import A81N10

/-! Settlement of all marked residual rows using the two high factors of
a singleton. The premium supplements B76N10 only up to a floor of 4.5,
and its progressions are disjoint from all three low-label errors.
The alternatives are the joint switched count and the original
off-diagonal count. Neither is an assertion of positivity. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 40000000
open scoped Classical
namespace Article169.B81N06
/-- The larger strip reaches the endpoint of the unswitched interval. -/
def strip (N : ℕ) := V04.band N 0.2945 0.411765

/- A77N10's separation and injection argument, specialized here to the
larger strip. It now disjoins the entire premium from the low-label
single, pair and triple errors. The width used here is BL18.radius. -/
namespace Extended
open Finset Real Sift Charge55 GoldbachBelowTwo.Sieve
open B76N17 (singleErr)
open Next75A17 (rows pairErr tripleErr cap pureErr)
open private Article169.Next75A17.two from Next75A17
open private Article169.BE15.level_lt from Route56.E15
open private Article169.R70A12.pre_bound from R70A12
attribute [local irreducible] Mertens52.eps
variable {N q : ℕ}

private theorem facts (hq : q ∈ strip N) :
    q.Prime ∧ q.Coprime N ∧ 0.2945 ≤ V04.size N q ∧ V04.size N q < 0.411765 := by
  obtain ⟨hm,hd,hl,hu⟩ := V04.mem_band.mp hq
  have h := (mem_filter.mp hm).2
  exact ⟨h,h.coprime_iff_not_dvd.mpr hd,hl,hu⟩


def used (N : ℕ) := (R70A12.marked N).filter fun m ↦ ∃ q ∈ strip N, q ∣ m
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

private theorem sep {q : ℕ} (hq : q ∈ strip N) :
    Nat.Coprime q (modulus (small N ordinary)) :=
  Nat.coprime_prod_right_iff.mpr (V04.coprime_small (facts hq).1
    ((by norm_num [ordinary] : ordinary ≤ 0.2945).trans (facts hq).2.2.1))

private theorem in_used {m q : ℕ} (hq : q ∈ strip N) (hd : q ∣ m)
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
open Kernel53 in
private theorem window_error (hn : threshold ≤ N) {c B : ℝ} (hc : 0 < c) (hB : 0 ≤ B) (S : Finset ℕ) (L : ℕ → ℝ) (hw : S ⊆ strip N)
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



open Kernel53 Duo55 Scheme53 Ideal53 Ux17 in
theorem price_error (hn : threshold ≤ N) (he : Even N) :
    (∑ q ∈ strip N, excess N (BL18.radius N) q) ≤ 1.00000000000001 * windowErr N := by
    rw [show (1.00000000000001:ℝ) = 1 + 0.00000000000001 by norm_num]
    refine window_error hn (by norm_num [ordinary] : 0 < ordinary) (by norm_num)
      (strip N) (BL18.radius N) (Subset.refl _) ?_ ?_ (fun _ hq ↦ width_le hn (BL18.fits_radius hn (facts hq).1.pos (by unfold ordinary; linarith only [(facts hq).2.2.2])))
    · intro q _
      refine (BL04.beta_small hn he le_rfl _).trans ?_
      have hpow : (10:ℝ)^16 ≤ 10^10001 := pow_le_pow_right₀ (by norm_num) (by decide)
      exact (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hpow).trans (by norm_num)
    · intro q hq
      obtain ⟨hp,hc,hl,_⟩ := facts hq
      exact ⟨hp.pos,hc,V04.coprime_small hp ((by norm_num [ordinary] : ordinary ≤ 0.2945).trans hl)⟩

end Extended


open Finset Real Sift Angle Pricing Tables Charge55 GoldbachBelowTwo.Sieve
open A80N10 (pending deficit expense)
open A81N10 (openRows allowance residual)
open B76N10 (debit wt window)
open private Article169.A80N10.clean_row Article169.A80N10.live_row
  Article169.A80N10.singleton from A80N10
open private Article169.A81N10.unique_low Article169.A81N10.double_cap from A81N10
open private Article169.A79N10.surv Article169.A79N10.ticket from A79N10
open private Article169.A78N10.hit from A78N10
open private Article169.B76N10.facts Article169.B76N10.precise_cap from B76N10
attribute [local irreducible] Mertens52.eps
variable {N p q u v r i : ℕ} {a b : ℝ}

/-- Additional price on the high factors strictly below the switching
sector.  The premium per factor is at most 4.5. -/
def premium (x : ℝ) := max 0 (4.5 - max 0 (18 / 0.10805 * (0.36935 - x)))
def extra (N p : ℕ) : ℝ :=
  ∑ q ∈ strip N with q ∣ N-p, premium (V04.size N q)

/-- A single price of 5.8301887 for each label 15 pays all two-label rows.
The switched singleton at 7 needs only the difference above 4.5. -/
def fee (i : ℕ) : ℕ :=
  [0,0,0,583018870,622641510,701886790,781132070,215695158,0,0,0,0,0,0,0,583018870].getD i 0

def lowPay (N p : ℕ) := (((V20.low N (N-p)).map fee).sum : ℝ) / 10^8

theorem extra_nonneg (N p : ℕ) : 0 ≤ extra N p :=
  sum_nonneg fun _ _ ↦ le_max_left _ _

private theorem hits (hp : p ∈ V20.survivors N) (hq : q ∈ (N-p).primeFactors)
    (hl : 0.2945 ≤ V04.size N q) (hu : V04.size N q < 0.411765) :
    q ∈ (strip N).filter (fun q ↦ q ∣ N-p) := by
  obtain ⟨hs,hr⟩ := mem_filter.mp hp
  obtain ⟨hpr,hd,_⟩ := Nat.mem_primeFactors.mp hq
  have hlt : N-p < N := Nat.sub_lt (Nat.zero_lt_of_lt
    (mem_range.mp (mem_filter.mp (mem_filter.mp hs).1).1)) (mem_filter.mp (mem_filter.mp hs).1).2.pos
  exact mem_filter.mpr ⟨V04.mem_band.mpr ⟨mem_filter.mpr
    ⟨mem_range.mpr ((Nat.le_of_dvd (zero_lt_one.trans hr.1) hd).trans_lt hlt),hpr⟩,
    F11.not_dvd_of_hit hs hpr hd,hl,hu⟩,hd⟩

private theorem floor_strip (hp : p ∈ V20.survivors N) {s : Finset ℕ}
    (h : ∀ q ∈ s, q ∈ (N-p).primeFactors ∧ 0.2945 ≤ V04.size N q ∧ V04.size N q < 0.411765) :
    (s.card:ℝ) * 4.5 ≤ debit N p + extra N p := by
  let w := (window N).filter fun q ↦ q ∣ N-p
  have hw : (∑ q ∈ s, if q ∈ w then wt N q else 0) ≤ ∑ q ∈ w, wt N q := by
    rw [← sum_filter]
    exact sum_le_sum_of_subset_of_nonneg (fun _ hq ↦ (mem_filter.mp hq).2)
      (fun _ hq _ ↦ sub_nonneg.mpr (Article169.B76N10.facts (mem_filter.mp hq).1).2.2.2.le)
  have hs : s ⊆ (strip N).filter fun q ↦ q ∣ N-p := fun q hq ↦
    hits hp (h q hq).1 (h q hq).2.1 (h q hq).2.2
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left hw
    (by norm_num : 0 ≤ (18:ℝ) / 0.10805)) (sum_le_sum_of_subset_of_nonneg
      (f:=fun q ↦ premium (V04.size N q)) hs (fun _ _ _ ↦ le_max_left _ _)))
  rw [mul_sum,← sum_add_distrib,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun q hq ↦ ?_
  have hb := le_max_right (0:ℝ) (4.5 - max 0 (18 / 0.10805 * (0.36935 - V04.size N q)))
  unfold premium
  split
  · rename_i hq'
    have hu := (Article169.B76N10.facts (mem_filter.mp hq').1).2.2.2
    rw [max_eq_right (by have := sub_nonneg.mpr hu.le; positivity :
      0 ≤ (18:ℝ)/0.10805 * (0.36935 - V04.size N q))] at hb ⊢
    unfold wt
    linarith only [hb]
  · rename_i hq'
    have hu : 0.36935 ≤ V04.size N q := le_of_not_gt fun hu ↦
      hq' (Article169.A78N10.hit hp (h q hq).1 (h q hq).2.1 hu)
    rw [max_eq_left (by linarith only [hu] :
      (18:ℝ)/0.10805 * (0.36935 - V04.size N q) ≤ 0)] at hb ⊢
    linarith only [hb]

private theorem geometry (hn : threshold ≤ N) (hp : p ∈ pending N)
    (hi : V20.low N (N-p) = [i]) :
    ∃ u v r, u ∈ (N-p).primeFactors ∧ level N u = i ∧
      v ∈ (N-p).primeFactors ∧ r ∈ (N-p).primeFactors ∧ v ≠ r ∧
      0.2945 ≤ V04.size N v ∧ V04.size N v ≤ V04.size N r ∧
      1 - 1 / 18384000 < V04.size N u + V04.size N v + V04.size N r ∧
      V04.size N u + V04.size N v + V04.size N r < 1 := by
  obtain ⟨u,hu,hi,honly⟩ := Article169.A81N10.unique_low hi
  have hr := (mem_filter.mp hp).1
  have hs := Article169.A79N10.surv hn hr
  have ht := (mem_filter.mp hs).2
  obtain ⟨hp',hlt,_⟩ := Exceptions.conditions (mem_filter.mp (Article169.A80N10.live_row hr).1).1 ht
  have hm := Nat.sub_lt (hp'.pos.trans hlt) hp'.pos
  have hb : V04.size N (N-p) < 1 := by
    rw [V04.size,div_lt_one (Real.log_pos (by exact_mod_cast ht.1.trans hm))]
    exact Real.log_lt_log (by exact_mod_cast zero_lt_one.trans ht.1) (by exact_mod_cast hm)
  have hf := Article169.A80N10.clean_row hn hr
  have hc := Band59.cut hn hf
  obtain ⟨hk,hsize⟩ := BG19.clean_sizes hf
  rw [A80N10.third hn hp] at hk
  obtain ⟨v,r,hvr,hset⟩ := card_eq_two.mp
    (show ((N-p).primeFactors.erase u).card = 2 by rw [card_erase_of_mem hu,hk])
  obtain ⟨hvu,hv⟩ := mem_erase.mp
    (show v ∈ (N-p).primeFactors.erase u by simp [hset])
  obtain ⟨hru,hr'⟩ := mem_erase.mp
    (show r ∈ (N-p).primeFactors.erase u by simp [hset])
  have hv' : 0.2945 ≤ V04.size N v := F04.level16_iff.mp (honly v hv hvu)
  have hr'' : 0.2945 ≤ V04.size N r := F04.level16_iff.mp (honly r hr' hru)
  have heq := add_sum_erase (N-p).primeFactors (fun q ↦ V04.size N q) hu
  rw [hset,sum_insert (by simp [hvr]),sum_singleton,hsize] at heq
  rcases le_total (V04.size N v) (V04.size N r) with h|h
  · exact ⟨u,v,r,hu,hi,hv,hr',hvr,hv',h,by linarith only [hc,heq],by linarith only [hb,heq]⟩
  · exact ⟨u,r,v,hu,hi,hr',hv,hvr.symm,hr'',h,by linarith only [hc,heq],by linarith only [hb,heq]⟩

private theorem raw (hp : p ∈ openRows N) :
    residual N p ≤ deficit N p := by
  have hh := (mem_filter.mp hp).2.2
  rw [A81N10.residual,max_eq_right (sub_nonneg.mpr hh.le)]
  exact sub_le_self _ (A81N10.allowance_nn _ _)

private theorem double (hn : threshold ≤ N) (hh : p ∈ pending N)
    (ht : 15 ∈ V20.low N (N-p)) (h2 : (V20.low N (N-p)).length = 2) :
    deficit N p ≤ lowPay N p := by
  have h := (A80N10.shape hn hh).2.2
  have hb : A80N10.net N p - A80N10.toll N p ≤ 11.6603774 := by
    rcases h with ⟨_,⟨h,_⟩|⟨_,h⟩⟩|⟨_,_,_,h,_⟩
    · simp [h] at h2
    · exact h
    · simp [h] at h2
  by_cases hd : V20.low N (N-p) = [15,15]
  · norm_num [lowPay,hd,fee,List.getD]
    unfold deficit
    linarith only [hb,A78N10.debit_nonneg N p]
  have hm := Article169.A81N10.double_cap hh h2 ht hd
  have hle : fee 15 ≤ ((V20.low N (N-p)).map fee).sum :=
    List.single_le_sum (fun _ _ ↦ Nat.zero_le _) (fee 15) (List.mem_map_of_mem ht)
  rw [show fee 15 = 583018870 by decide] at hle
  have hz := (Nat.cast_le (α:=ℝ)).mpr hle
  norm_num only [Nat.cast_ofNat] at hz
  unfold lowPay
  linarith only [hm,hz]

private theorem single_large (hn : threshold ≤ N) (he : Even N) (hp : p ∈ openRows N)
    (hi : V20.low N (N-p) = [i]) (hil : 7 ≤ i) (hiu : i ≤ 15) :
    residual N p ≤ lowPay N p + extra N p := by
  have hh := (mem_filter.mp hp).1
  have hs := Article169.A79N10.surv hn (mem_filter.mp hh).1
  obtain ⟨u,v,r,hu,hu',hv,hr,hvr,hl,hle,_,huv⟩ := geometry hn hh hi
  have hu7 : 0.18375 ≤ V04.size N u := by
    have h := Top.edge_le (by decide : 6 < 24) (show 6 < level N u by omega)
    norm_num [edges,List.getD] at h
    unfold V04.size
    linarith only [h]
  have hd := Article169.A80N10.singleton (mem_filter.mp hh).1 hi
  have hb : A80N10.net N p - A80N10.toll N p ≤ lowPay N p + 9 := by
    interval_cases i <;> norm_num [lowPay,hi,fee,List.getD,
      Article169.A79N10.ticket,A80N10.tariff,V20.debits] at hd ⊢ <;> linarith only [hd]
  have hr0 := raw hp
  unfold deficit at hr0
  by_cases hsec : V04.size N r < 0.411765
  · have ht := floor_strip hs (s := {v,r}) (fun q hq ↦ by
      rcases mem_insert.mp hq with rfl | hq
      · exact ⟨hv,hl,hle.trans_lt hsec⟩
      · rw [mem_singleton.mp hq]
        exact ⟨hr,hl.trans hle,hsec⟩)
    simp only [card_insert_of_notMem (by simp [hvr] : v ∉ ({r} : Finset ℕ)),
      card_singleton,Nat.cast_add,Nat.cast_one] at ht
    linarith only [ht,hb,hr0]
  have hrlo := le_of_not_gt hsec
  by_cases hhalf : V04.size N r < 0.5
  · have ht := floor_strip hs (s := {v}) (fun q hq ↦ by
      rw [mem_singleton.mp hq]
      exact ⟨hv,hl,by linarith only [hu7,huv,hrlo]⟩)
    rw [card_singleton,Nat.cast_one] at ht
    obtain ⟨j,_,hj,h8,h9,hj',hc⟩ := A81N10.single_caps hn he hp
      (A81N10.sector hn (Nat.prime_of_mem_primeFactors hr) hrlo hhalf)
      (Nat.dvd_of_mem_primeFactors hr)
    have hij : i = j := by simpa only [hi,List.singleton_inj] using hj'
    subst j
    have hi11 : i ≤ 11 := by omega
    interval_cases i <;> first | omega | (norm_num [hi,lowPay,fee,List.getD] at hc ⊢; linarith only [ht,hc])
  have hvlt : V04.size N v < 0.31625 := by linarith only [hu7,huv,le_of_not_gt hhalf]
  have hw := Article169.A78N10.hit hs hv hl (by linarith only [hvlt])
  have hvb := single_le_sum (f:=wt N)
    (fun _ h ↦ sub_nonneg.mpr (Article169.B76N10.facts (mem_filter.mp h).1).2.2.2.le) hw
  have hgt : V04.size N v - 0.36935 + (0.10805/18) * debit N p ≥ 0 := by
    unfold debit wt
    unfold wt at hvb
    linarith only [hvb]
  by_cases h7 : i = 7
  · subst h7
    norm_num [hi,lowPay,fee,List.getD,Article169.A79N10.ticket,A80N10.tariff,V20.debits] at hd ⊢
    linarith only [hgt,hvlt,hr0,hd,extra_nonneg N p]
  have hu8 := Top.edge_le (by decide : 7 < 24) (show 7 < level N u by omega)
  norm_num [edges,List.getD] at hu8
  change (25:ℝ)/128 ≤ V04.size N u at hu8
  linarith only [hu8,huv,le_of_not_gt hhalf,hgt,hb,hr0,extra_nonneg N p]

/-- Every remaining switched or unswitched row is paid.  No cofactor
distribution estimate, exceptional set, or further sieve input is needed. -/
theorem row (hn : threshold ≤ N) (he : Even N) (hp : p ∈ openRows N) :
    residual N p ≤ lowPay N p + extra N p := by
  have hh := (mem_filter.mp hp).1
  rcases (A80N10.shape hn hh).2.2 with ⟨ht,⟨hi,_⟩|⟨h2,_⟩⟩|⟨i,hl,hu,hi,_⟩
  · exact single_large hn he hp hi (by decide) le_rfl
  · exact ((raw hp).trans (double hn hh ht h2)).trans (le_add_of_nonneg_right (extra_nonneg _ _))
  by_cases h7 : 7 ≤ i
  · exact single_large hn he hp hi h7 hu.le
  have h6 : i ≤ 6 := by omega
  have hb := Article169.A80N10.singleton (mem_filter.mp hh).1 hi
  have hr := raw hp
  unfold deficit at hr
  interval_cases i <;>
    norm_num [lowPay,hi,fee,Article169.A79N10.ticket,A80N10.tariff,V20.debits,List.getD] at hb ⊢ <;>
    linarith only [hr,hb,A78N10.debit_nonneg N p,extra_nonneg N p]
private theorem strip_spec (hq : q ∈ strip N) :
    q.Prime ∧ q.Coprime N ∧ 0.2945 ≤ V04.size N q ∧ V04.size N q < 0.411765 := by
  obtain ⟨hm,hd,hl,hu⟩ := V04.mem_band.mp hq
  have h := (mem_filter.mp hm).2
  exact ⟨h,h.coprime_iff_not_dvd.mpr hd,hl,hu⟩

private theorem top_price (x : ℝ) : premium x ≤ 4.5 :=
  max_le (by norm_num) (sub_le_self _ (le_max_left _ _))

private def major (N : ℕ) := ∑ q ∈ strip N, premium (V04.size N q) * S14.count N q

private def cap (x : ℝ) := (3.5621452/11.49) / (0.499899-x) + 1/10^12
private def rate (x : ℝ) := premium x * cap x
private def chargeAt (N q : ℕ) := rate (V04.size N q) / ((q:ℝ)-1)

private theorem scalar_le (hn : threshold ≤ N) (he : Even N) (hq : q ∈ strip N) :
    scalar N (BL18.radius N q) ≤ 12.9023394390240012902339439024 * H N * cap (V04.size N q) := by
  obtain ⟨pr,_,hl,hu⟩ := strip_spec hq
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have h0 := zero_lt_one.trans hN
  have hp : (0:ℝ) < q := by exact_mod_cast pr.pos
  have hd : (N:ℝ)^(0.499899 - V04.size N q) ≤ BL18.radius N q := by
    rw [BL18.radius,rpow_sub h0,show (N:ℝ) ^ V04.size N q = q by
      rw [rpow_def_of_pos h0,V04.size,mul_div_cancel₀ _ (log_pos hN).ne',exp_log hp]]
  have h : 0 < (0.499899-V04.size N q)*11.49 := by linarith only [hu]
  have hh : 0 < 0.499899 - V04.size N q := by linarith only [hu]
  unfold scalar
  rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_left ?_
    (mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le)).trans
      (mul_le_mul_of_nonneg_right (Triples74.scale hn he) (by unfold cap; positivity))
  unfold cap
  rw [div_div, mul_comm (11.49:ℝ)]
  refine Article169.B76N10.precise_cap hn hd h (by unfold ordinary; exact le_of_eq (by ring)) ?_
  rw [buchstabF_on_zero_three _ h (by linarith only [hl])]
  exact div_le_div_of_nonneg_right BP15.constant_upper h.le

private theorem progression (hn : threshold ≤ N) (he : Even N) (hq : q ∈ strip N) :
    premium (V04.size N q) * S14.count N q ≤ 12.9023394390240012902339439024 * H N * chargeAt N q +
      4.5 * excess N (BL18.radius N) q := by
  obtain ⟨pr,_,hl,hu⟩ := strip_spec hq
  have hh : S14.count N q ≤ scalar N (BL18.radius N q) / ((q:ℝ)-1) +
      excess N (BL18.radius N) q := by
    rw [Prime55.count_eq]
    refine (Test53.tests hn he (by norm_num [ordinary] : 0 < ordinary) q (BL18.radius N q)).2.trans ?_
    have hv := (abs_le.mp (le_refl (excess N (BL18.radius N) q))).2
    unfold excess at *
    rw [Ideal53.price,Nat.totient_prime pr,Nat.cast_sub pr.one_le,Nat.cast_one,
      div_mul_eq_mul_div] at hv ⊢
    unfold scalar
    linarith only [hv]
  have hw : 0 ≤ premium (V04.size N q) := le_max_left _ _
  refine (mul_le_mul_of_nonneg_left hh hw).trans ?_
  rw [mul_add]
  refine add_le_add ?_ (mul_le_mul_of_nonneg_right (top_price _) (abs_nonneg _))
  refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (scalar_le hn he hq)
    (sub_nonneg.mpr (by exact_mod_cast pr.one_le))) hw).trans_eq ?_
  unfold chargeAt rate
  ring

private theorem sieve (hn : threshold ≤ N) (he : Even N) :
    major N ≤ 12.9023394390240012902339439024 * H N * (∑ q ∈ strip N, chargeAt N q) +
      4.5 * (1.00000000000001 * Extended.windowErr N) := by
  have h := Extended.price_error hn he
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 4.5)))
  rw [mul_sum,mul_sum,← sum_add_distrib]
  exact sum_le_sum fun _ hq => progression hn he hq

private def block (N : ℕ) (a b : ℝ) := ∑ q ∈ V04.band N a b, chargeAt N q

private theorem split (N : ℕ) {c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    block N a c = block N a b + block N b c := by
  unfold block
  rw [← sum_filter_add_sum_filter_not _ (fun q => V04.size N q < b)]
  congr 1
  · refine sum_congr ?_ fun _ _ => rfl
    ext q
    simp only [mem_filter,V04.mem_band]
    exact ⟨fun h => ⟨h.1.1,h.1.2.1,h.1.2.2.1,h.2⟩,
      fun h => ⟨⟨h.1,h.2.1,h.2.2.1,h.2.2.2.trans_le hbc⟩,h.2.2.2⟩⟩
  · refine sum_congr ?_ fun _ _ => rfl
    ext q
    simp only [mem_filter,V04.mem_band,not_lt]
    exact ⟨fun h => ⟨h.1.1,h.1.2.1,h.2,h.1.2.2.2⟩,
      fun h => ⟨⟨h.1,h.2.1,hab.trans h.2.2.1,h.2.2.2⟩,h.2.2.1⟩⟩


private theorem cell (hn : threshold ≤ N) (ha : 0.01 ≤ a) (hab : a ≤ b) (hb : b ≤ 0.411765) :
    block N a b ≤ rate b * (b/a - 1 + 1/10^12) := by
  let T := primes (Cut.z N b) \ primes (Cut.z N a)
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have cut (q : ℕ) (hp : q.Prime) (t : ℝ) :
      q < Cut.z N t ↔ V04.size N q < t := by
    rw [Cut.z,Nat.lt_ceil,V04.size,div_lt_iff₀ (log_pos hN),← log_rpow (zero_lt_one.trans hN),
      log_lt_log_iff (by exact_mod_cast hp.pos) (rpow_pos_of_pos (zero_lt_one.trans hN) _)]
  have sub : V04.band N a b ⊆ T := by
    intro q hq
    obtain ⟨hp,_,hl,hu⟩ := V04.mem_band.mp hq
    have pr := (mem_filter.mp hp).2
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_range.mpr ((cut q pr b).mpr hu),pr⟩,
      fun e => hl.not_gt ((cut q pr a).mp (mem_range.mp (mem_filter.mp e).1))⟩
  have h0 : 0 < 0.499899 - b := by linarith only [hb]
  have hb0 : 0 ≤ rate b := by
    have hp : 0 ≤ premium b := le_max_left _ _
    unfold rate cap
    positivity
  have ht := (BL09.interval_sharp hn ha hab).trans (add_le_add
    (Real.log_le_sub_one_of_pos (show 0 < b/a from div_pos (by linarith only [ha,hab]) (by linarith only [ha])))
    le_rfl)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ht hb0)
  rw [mul_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub ?_)
  · refine sum_le_sum fun q hq ↦ ?_
    obtain ⟨hp,_,_,hu⟩ := V04.mem_band.mp hq
    have hc : cap (V04.size N q) ≤ cap b :=
      add_le_add (div_le_div_of_nonneg_left (by norm_num) h0 (sub_le_sub_left hu.le _)) le_rfl
    have hw : premium (V04.size N q) ≤ premium b :=
      max_le_max le_rfl (sub_le_sub_left (max_le_max le_rfl
        (mul_le_mul_of_nonneg_left (sub_le_sub_left hu.le _) (by norm_num))) _)
    have hh : 0 < 0.499899 - V04.size N q := by linarith only [h0,hu]
    rw [mul_one_div]
    exact div_le_div_of_nonneg_right
      (mul_le_mul hw hc (by unfold cap; positivity) (le_max_left _ _))
      (sub_nonneg.mpr (by exact_mod_cast (mem_filter.mp hp).2.one_le))
  · intro q hq _
    have hp := (mem_filter.mp (mem_sdiff.mp hq).1).2
    exact mul_nonneg hb0 (div_nonneg zero_le_one
      (sub_nonneg.mpr (by exact_mod_cast hp.one_le)))
private def node (j : ℕ) : ℚ := 0.2945 + (0.411765 - 0.2945) * j / 256

private def box (j : ℕ) : ℚ :=
  let a := node j
  let b := node (j+1)
  max 0 (4.5 - max 0 (18 / 0.10805 * (0.36935 - b))) *
    ((3.5621452 / 11.49) / (0.499899-b) + 1/10^12) * (b/a - 1 + 1/10^12)

private theorem certificate : (∑ j ∈ range 256, box j) ≤ 1.7861 := by
  decide +kernel

private theorem integral (hn : threshold ≤ N) : block N 0.2945 0.411765 ≤ 1.7861 := by
  have h (k : ℕ) (hk : k ≤ 256) : block N 0.2945 (node k) ≤ ((∑ j ∈ range k, box j : ℚ):ℝ) := by
    induction k with
    | zero =>
      have eq : (node 0:ℝ) = 0.2945 := by norm_num [node]
      rw [eq]
      simp [block,V04.band]
    | succ k ih =>
      have hl : (0.2945:ℝ) ≤ node k := by
        unfold node
        push_cast
        have h0 := Nat.cast_nonneg (α:=ℝ) k
        linarith only [h0]
      have hab : (node k:ℝ) ≤ node (k+1) := by
        unfold node
        push_cast
        linarith
      have hb : (node (k+1):ℝ) ≤ 0.411765 := by
        have ht := (Nat.cast_le (α:=ℝ)).mpr hk
        unfold node
        push_cast at ht ⊢
        linarith only [ht]
      rw [split N hl hab,sum_range_succ,Rat.cast_add]
      refine add_le_add (ih (by omega)) ?_
      refine (cell hn (by linarith only [hl]) hab hb).trans_eq ?_
      unfold box rate premium cap
      push_cast
      rfl
  have ht := h 256 le_rfl
  rw [show (node 256:ℝ) = 0.411765 by norm_num [node]] at ht
  refine ht.trans ((Rat.cast_le (K:=ℝ)).mpr certificate |>.trans ?_)
  norm_num

theorem strip_price (hn : threshold ≤ N) (he : Even N) :
    (∑ p ∈ V20.survivors N, extra N p) ≤
      23.045 * H N + 4.500000000000045 * Extended.windowErr N := by
  have hx : (∑ p ∈ V20.survivors N, extra N p) = major N := by
    simp only [extra,sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun q _ ↦ ?_
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
    rfl
  rw [hx]
  have ht := mul_le_mul_of_nonneg_left (integral hn) (P13.hpos (above hn)).le
  unfold block at ht
  have hs := sieve hn he
  unfold strip at hs
  linarith only [ht,hs,P13.hpos (above hn)]

open B76N17 (singleErr)
open Next75A17 (pairErr tripleErr)
open A79N10 (rest shortCount)
open A80N10 (reimburse toll)
open A81N06.Split (outside boost)
open BQ16 (countAt)
open private Article169.A81N10.prices Article169.A81N10.tariff_total
  Article169.A81N10.settle9 from A81N10
open private Article169.A80N10.balance_raw from A80N10
open private Article169.A79N10.local_single Article169.A79N10.localErr
  Article169.A79N10.scale from A79N10
open private Article169.A78N06.block_cross from A78N06
open private Article169.A77N17.new04 Article169.A77N17.new05
  Article169.A77N17.new06 Article169.A77N17.new07 from A77N17
open private Article169.Next75A17.fee Article169.Next75A17.tag
  Article169.Next75A17.base Article169.Next75A17.base_id from Next75A17

private def price (i : ℕ) : ℕ := fee i + 10 * Article169.A81N10.prices i

private theorem map_sum (rates : ℕ → ℕ) (hn : threshold ≤ N) :
    (∑ p ∈ V20.survivors N, (((V20.low N (N-p)).map rates).sum:ℝ) / 10^8) =
      ∑ i ∈ range 16, (rates i:ℝ) / 10^8 * J12a.bandCount N i := by
  rw [BD13.by_level hn]
  simp only [S14.count,← sum_boole,mul_sum]
  rw [sum_comm (s := Thin.latePrimes N)]
  refine sum_congr rfl fun p hp ↦ ?_
  have hr := (mem_filter.mp hp).2
  have h := ((F09.low_perm hn hr).map rates).sum_eq
  have ht : ((N-p).primeFactors.filter fun q ↦ q ∈ Thin.latePrimes N) =
      (Thin.latePrimes N).filter fun q ↦ q ∣ N-p := by
    ext q
    simp only [mem_filter]
    exact ⟨fun h ↦ ⟨h.2,Nat.dvd_of_mem_primeFactors h.1⟩,fun h ↦
      ⟨Nat.mem_primeFactors.mpr ⟨(F18.mem_late.mp h.1).1,h.2,(zero_lt_one.trans hr.1).ne'⟩,h.1⟩⟩
  rw [h,ht,List.map_map,sum_map_toList,Nat.cast_sum,sum_div,sum_filter]
  simp only [Function.comp_apply,mul_ite,mul_one,mul_zero]


private theorem price_upper (hn : threshold ≤ N) (he : Even N)
    (prices : ℕ → ℕ) (r : ℚ) (k : ℕ) (e : ℝ) (hek : (k:ℝ) = e*10^8) (hen : 0 ≤ e)
    (hc : (∑ i ∈ range 16, (prices i:ℚ) / 10^8 * BE15.budget i) ≤ r)
    (hl : ∀ i ∈ range 16, prices i ≤ k) :
    (∑ i ∈ range 16, (prices i:ℝ) / 10^8 * J12a.bandCount N i) ≤
      (r:ℝ) * Article169.A79N10.scale N + e * singleErr N := by
  have hc' := (Rat.cast_le (K:=ℝ)).mpr hc
  push_cast at hc'
  have ht : (∑ i ∈ range 16, Article169.A79N10.localErr N i) ≤ singleErr N := by
    unfold Article169.A79N10.localErr J12a.band singleErr
    rw [sum_fiberwise_eq_sum_filter]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ abs_nonneg _
  have h0 : 0 ≤ Article169.A79N10.scale N :=
    mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_right hc' h0)
    (mul_le_mul_of_nonneg_left ht hen))
  rw [sum_mul,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i hi ↦ ?_
  have hu : (prices i:ℝ) / 10^8 ≤ e := by
    have hr := (Nat.cast_le (α:=ℝ)).mpr (hl i hi)
    linarith only [hr,hek]
  have hb : 0 ≤ Article169.A79N10.localErr N i := sum_nonneg fun _ _ ↦ abs_nonneg _
  refine (mul_le_mul_of_nonneg_left (Article169.A79N10.local_single hn he (mem_range.mp hi))
    (show 0 ≤ (prices i:ℝ) / 10^8 by positivity)).trans ?_
  rw [mul_add]
  exact add_le_add (by unfold Article169.A79N10.scale; exact le_of_eq (by ring))
    (mul_le_mul_of_nonneg_right hu hb)

private theorem pooled (hn : threshold ≤ N) (he : Even N) :
    A79N10.singles N + (∑ p ∈ V20.survivors N, toll N p) + 8.7169811 * J12a.bandCount N 9 +
      (∑ p ∈ V20.survivors N, lowPay N p) ≤
    5.566060185782161 * Article169.A79N10.scale N + 8.7169811 * singleErr N := by
  unfold lowPay
  rw [Article169.A81N10.tariff_total hn,map_sum fee hn,← sum_add_distrib]
  have eq : (∑ i ∈ range 16, ((Article169.A81N10.prices i:ℝ) / 10^7 * J12a.bandCount N i +
      (fee i:ℝ) / 10^8 * J12a.bandCount N i)) =
      ∑ i ∈ range 16, (price i:ℝ) / 10^8 * J12a.bandCount N i := by
    refine sum_congr rfl fun i _ ↦ ?_
    unfold price
    push_cast
    ring
  rw [eq]

  have h := price_upper hn he price 5.566060185782161 871698110 8.7169811
    (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
  push_cast at h
  exact h

def untouched (N : ℕ) : ℝ :=
  ∑ p ∈ V20.survivors N \ pending N, (lowPay N p + extra N p)

theorem untouched_nonneg (N : ℕ) : 0 ≤ untouched N :=
  sum_nonneg fun p _ ↦ add_nonneg (by unfold lowPay; positivity) (extra_nonneg _ _)

theorem aggregate (hn : threshold ≤ N) (he : Even N) :
    A81N10.reduced N + untouched N ≤ (∑ p ∈ V20.survivors N, lowPay N p) +
      (∑ p ∈ V20.survivors N, extra N p) := by
  have hs : pending N ⊆ V20.survivors N :=
    (filter_subset _ _).trans (Article169.A79N10.surv hn)
  rw [← sum_add_distrib,← sum_sdiff hs,add_comm]
  refine add_le_add le_rfl ?_
  refine le_trans (sum_le_sum fun p hp ↦ row hn he hp) ?_
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun p _ _ ↦
    add_nonneg (by unfold lowPay; positivity) (extra_nonneg _ _)


/-- A stand-alone bound for the entire remaining cost of A81N10.marked,
including the part outside its switching sector. The pair and triple
errors can still be used elsewhere at the indicated rates. -/
theorem residual_budget (hn : threshold ≤ N) (he : Even N) :
    A81N10.reduced N + untouched N + 7.8113207 * (pairErr N + tripleErr N) +
      3.311320700000033113207 * Extended.windowErr N ≤
    65.410329128773 * H N + 7.811320700000078113207 * totalErr N := by
  have hl : (∑ p ∈ V20.survivors N, lowPay N p) ≤
      3.283538539506306 * (T09.X N * Q11.density (small N ordinary)) +
      7.8113207 * singleErr N := by
    unfold lowPay
    rw [map_sum fee hn]
    have h := price_upper hn he fee 3.283538539506306 781132070 7.8113207
      (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
    unfold Article169.A79N10.scale at h
    push_cast at h
    exact h
  linarith only [aggregate hn he,hl,strip_price hn he,Extended.joint_error hn he,
    Extended.partition N,R70A12.marked_le N,R66A10.scale hn he,P13.hpos (above hn)]

/-- No open-row sum in the upper bound. The two payments share the
same singleton error budget, including the previous tolls and band 9. -/
theorem all_open (hn : threshold ≤ N) (he : Even N) :
    A81N10.reduced N + untouched N + A79N10.singles N +
      (∑ p ∈ V20.survivors N, toll N p) + 8.7169811 * J12a.bandCount N 9 ≤
      5.566060185782161 * (T09.X N * Q11.density (small N ordinary)) +
      23.045 * H N + 8.7169811 * singleErr N + 4.500000000000045 * Extended.windowErr N := by
  have h := pooled hn he
  unfold Article169.A79N10.scale at h
  linarith only [h,aggregate hn he,strip_price hn he]


/- Take the same level-three reserve as A81N06.  Only the fraction
0.3699 of level 7 bought by the discounted price can be used again. -/
private def middle (N p : ℕ) : ℝ :=
  (countAt N p 4:ℝ) + countAt N p 5 + countAt N p 6 + 0.3699 * countAt N p 7

private def reserve (N p : ℕ) : ℝ :=
  max 0 ((1.9433962 * (countAt N p 0:ℝ) + 1.2955974 * (countAt N p 1:ℝ) +
      1.0796645 * (countAt N p 2:ℝ) - 5.8301887) *
    ((countAt N p 4 + countAt N p 5 + countAt N p 6 + countAt N p 7 : ℕ):ℝ))

private theorem list_floor (s : List ℕ) :
    583018870*s.count 3 + 622641510*s.count 4 + 701886790*s.count 5 +
      781132070*s.count 6 + 215695158*s.count 7 ≤ (s.map fee).sum := by
  induction s with
  | nil => simp
  | cons i s ih =>
    simp only [List.count_cons,beq_iff_eq,List.map_cons,List.sum_cons]
    by_cases h : i = 3
    · subst i; norm_num [show fee 3 = 583018870 by decide]; omega
    by_cases h' : i = 4
    · subst i; norm_num [show fee 4 = 622641510 by decide]; omega
    by_cases h'' : i = 5
    · subst i; norm_num [show fee 5 = 701886790 by decide]; omega
    by_cases h6 : i = 6
    · subst i; norm_num [show fee 6 = 781132070 by decide]; omega
    by_cases h7 : i = 7
    · subst i; norm_num [show fee 7 = 215695158 by decide]; omega
    simp [h,h',h'',h6,h7]
    omega

private def rebate (N p : ℕ) : ℝ :=
    (1.2955974 * (countAt N p 1:ℝ) + 1.0796645 * (countAt N p 2:ℝ)) * middle N p +
    0.3962264 * countAt N p 4 + 1.1886792 * countAt N p 5 + 1.9811320 * countAt N p 6 +
    0.00036477 * countAt N p 7

private theorem reclaim (hp : p ∈ V20.survivors N) :
    5.8301887 * (countAt N p 3:ℝ) + 1.9433962 * ((countAt N p 0:ℝ) * middle N p) +
      rebate N p ≤ lowPay N p + reserve N p := by
  have hl := (Nat.cast_le (α:=ℝ)).mpr (list_floor (V20.low N (N-p)))
  have hz (i : ℕ) (hi : i < 16) : countAt N p i = (V20.low N (N-p)).count i :=
    BN01.band_card hp hi
  rw [← hz 3 (by decide),← hz 4 (by decide),← hz 5 (by decide),← hz 6 (by decide),
      ← hz 7 (by decide)] at hl
  norm_num only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at hl
  let x : ℝ := 1.9433962 * countAt N p 0 + 1.2955974 * countAt N p 1 +
      1.0796645 * countAt N p 2 - 5.8301887
  have hx : x * middle N p ≤ reserve N p := by
    rcases le_total x 0 with h|h
    · exact (mul_nonpos_of_nonpos_of_nonneg h (by unfold middle; positivity)).trans (le_max_left _ _)
    refine le_trans ?_ (le_max_right _ _)
    apply mul_le_mul_of_nonneg_left _ h
    unfold middle
    push_cast
    linarith only [Nat.cast_nonneg (α:=ℝ) (countAt N p 7)]
  unfold x middle at hx
  unfold rebate middle lowPay
  linarith only [hl,hx,Nat.cast_nonneg (α:=ℝ) (countAt N p 7)]

def back (N : ℕ) : ℝ :=
  (∑ p ∈ V20.survivors N \ pending N, extra N p) +
  ∑ p ∈ V20.survivors N \ rest N, rebate N p

theorem back_nonneg (N : ℕ) : 0 ≤ back N := by
  refine add_nonneg (sum_nonneg fun _ _ ↦ extra_nonneg _ _) (sum_nonneg fun _ _ ↦ ?_)
  unfold rebate middle
  positivity

private def mixed (N : ℕ) := BQ16.cross N 0 4 + BQ16.cross N 0 5 +
    BQ16.cross N 0 6 + 0.3699 * BQ16.cross N 0 7

private theorem reclaim_sum (N : ℕ) :
    outside N + 1.9433962 * mixed N + back N ≤ untouched N + boost N := by
  let S := V20.survivors N \ rest N
  have hh : mixed N = ∑ p ∈ S, (countAt N p 0:ℝ) * middle N p := by
    have hm : mixed N = ∑ p ∈ V20.survivors N, (countAt N p 0:ℝ) * middle N p := by
      simp only [mixed,BQ16.cross,middle,mul_add,sum_add_distrib,mul_sum]
      congr 1
      exact sum_congr rfl fun _ _ ↦ by ring
    rw [hm]
    symm
    refine sum_subset sdiff_subset fun p hp hn' ↦ ?_
    have hr : p ∈ rest N := by by_contra h; exact hn' (mem_sdiff.mpr ⟨hp,h⟩)
    have hz : countAt N p 0 = 0 := by
      rw [countAt,BN01.band_card hp (by decide : 0 < 16),List.count_eq_zero]
      exact fun h ↦ (by have := ((A79N10.rest_labels hr).2 0 h).1; omega)
    rw [hz,Nat.cast_zero,zero_mul]
  have hs : S ⊆ V20.survivors N \ pending N :=
    sdiff_subset_sdiff (Subset.refl _) (filter_subset _ _)
  have h : outside N + 1.9433962 * mixed N + (∑ p ∈ S, rebate N p) ≤
      (∑ p ∈ V20.survivors N \ pending N, lowPay N p) + boost N := by
    rw [hh,A81N06.Split.outside,mul_sum,← sum_add_distrib,← sum_add_distrib]
    refine le_trans (sum_le_sum fun p hp ↦ reclaim (mem_sdiff.mp hp).1) ?_
    rw [sum_add_distrib]
    exact add_le_add
      (sum_le_sum_of_subset_of_nonneg hs fun _ _ _ ↦ by unfold lowPay; positivity)
      (sum_le_sum_of_subset_of_nonneg sdiff_subset fun _ _ _ ↦ le_max_left _ _)
  unfold back untouched
  rw [sum_add_distrib]
  unfold S at h
  linarith only [h]
open private Article169.A78N06.fee_nonneg from A78N06

theorem overlap (hn : threshold ≤ N) (he : Even N) :
    outside N + 0.92541766 * H N + back N ≤
      untouched N + boost N + 1.9433962 * pairErr N := by
  have hf : (∑ k ∈ ({14,15,16,17} : Finset ℕ), Article169.Next75A17.fee N k)
      ≤ pairErr N := by
    unfold Article169.Next75A17.fee pairErr
    rw [sum_fiberwise_eq_sum_filter]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ abs_nonneg _
  norm_num [sum_insert] at hf
  have h := reclaim_sum N
  rw [mixed,← Article169.A78N06.block_cross (by decide : 4 ∈ Ico 3 12),
    ← Article169.A78N06.block_cross (by decide : 5 ∈ Ico 3 12),
    ← Article169.A78N06.block_cross (by decide : 6 ∈ Ico 3 12),
    ← Article169.A78N06.block_cross (by decide : 7 ∈ Ico 3 12)] at h
  have h0 := P13.hpos (above hn)
  linarith only [h,hf,Article169.A78N06.fee_nonneg N 17,Article169.A77N17.new04 hn he,Article169.A77N17.new05 hn he,
    Article169.A77N17.new06 hn he,Article169.A77N17.new07 hn he,
    Article169.Next75A17.base_id N,R71A08.base_tight hn he,h0,
    div_nonneg h0.le (Real.log_natCast_nonneg N)]

/-- Replace A81N06.all_levels when using the joint off-diagonal price.
The interval, both old fees and all the switched residuals are included. -/
theorem all_levels (hn : threshold ≤ N) (he : Even N) :
    A79N10.bill N + outside N + reimburse N + A81N10.excess N + A81N10.other9 N +
      18 * A78N09.credit N + back N + 3.1698114 * singleErr N ≤
    72.223080543 * H N + A81N10.jointCost N + A80N06.Early.bandSlack N + boost N +
      4.500000000000045 * Extended.windowErr N + 1.9433962 * pairErr N := by
  unfold A80N06.Early.bandSlack reimburse
  linarith only [all_open hn he,overlap hn he,Article169.A80N10.balance_raw hn,
    Article169.A81N10.settle9 hn,A81N10.expense_joint hn he,R66A10.scale hn he,P13.hpos (above hn)]

/-- Exact unused share of the error after separating both high strips. -/
def errorReturn (N : ℕ) :=
  5.051954500000050519545 * A77N10.windowErr N +
  5.009433600000050094336 * Extended.windowErr N

theorem errorReturn_nonneg (N : ℕ) : 0 ≤ errorReturn N :=
  add_nonneg (mul_nonneg (by norm_num) (A77N10.window_nonneg N))
    (mul_nonneg (by norm_num) (Extended.window_nonneg N))

private theorem shared (hn : threshold ≤ N) (he : Even N) :
    40.504052400000585040524 * totalErr N + 5.051954500000050519545 * A77N10.restErr N +
      9.5094336 * (singleErr N + pairErr N + tripleErr N) +
      4.500000000000045 * Extended.windowErr N + errorReturn N ≤
    55.065440500000730654405 * totalErr N := by
  unfold errorReturn
  linarith only [Extended.joint_error hn he,Extended.partition N,
    A77N10.partition N,R70A12.marked_le N]

/-- The signed count has no remaining marked-row cost. -/
theorem count (hn : threshold ≤ N) (he : Even N) :
    -(63.530401817737766621363 * H N) - 55.065440500000730654405 * totalErr N -
      A81N10.jointCost N + A81N10.excess N + A81N10.other9 N + 18 * A78N09.credit N +
      18 * shortCount N + A80N06.Early.gain N + 12.679245 * singleErr N +
      7.5660374 * pairErr N + reimburse N + A81N06.saved N + back N + errorReturn N <
      18 * (Article169.D b170 N:ℝ) := by
  linarith only [all_levels hn he,A81N06.settled hn he,shared hn he]

/- Static alternative. No switched cost is needed. In levels 14 and 15
a factor above the strip forces a larger old window debit on its partner. -/
def supplement (i : ℕ) : ℕ :=
  [0,0,0,0,0,0,0,164493522,0,421698110,450000000,450000000,450000000,
    450000000,285867654,169254975].getD i 0

def topUp (N p : ℕ) := (((V20.low N (N-p)).map supplement).sum : ℝ) / 10^8

private theorem topUp_nn (N p : ℕ) : 0 ≤ topUp N p := by unfold topUp; positivity

private theorem direct_single (hn : threshold ≤ N) (hp : p ∈ pending N)
    (hi : V20.low N (N-p) = [i]) (hlow : 3 ≤ i) (hiu : i ≤ 15) :
    deficit N p ≤ lowPay N p + extra N p + topUp N p := by
  have hs := Article169.A79N10.surv hn (mem_filter.mp hp).1
  have hd := Article169.A80N10.singleton (mem_filter.mp hp).1 hi
  unfold deficit
  by_cases h7 : 7 ≤ i
  case neg =>
    have h6 : i ≤ 6 := by omega
    interval_cases i <;>
      norm_num [lowPay,hi,fee,Article169.A79N10.ticket,A80N10.tariff,V20.debits,List.getD] at hd ⊢ <;>
      linarith only [hd,A78N10.debit_nonneg N p,extra_nonneg N p,topUp_nn N p]
  obtain ⟨u,v,r,hu,hu',hv,hr,hvr,hl,hle,_,huv⟩ := geometry hn hp hi
  by_cases hsec : V04.size N r < 0.411765
  · have ht := floor_strip hs (s := {v,r}) (fun q hq ↦ by
      rcases mem_insert.mp hq with rfl | hq
      · exact ⟨hv,hl,hle.trans_lt hsec⟩
      · rw [mem_singleton.mp hq]
        exact ⟨hr,hl.trans hle,hsec⟩)
    simp only [card_insert_of_notMem (by simp [hvr] : v ∉ ({r} : Finset ℕ)),
      card_singleton,Nat.cast_add,Nat.cast_one] at ht
    have ht' : A80N10.net N p - A80N10.toll N p ≤ lowPay N p + 9 := by
      interval_cases i <;> norm_num [lowPay,hi,fee,List.getD,
        Article169.A79N10.ticket,A80N10.tariff,V20.debits] at hd ⊢ <;> linarith only [hd]
    linarith only [ht,ht',topUp_nn N p]
  have hrlo := le_of_not_gt hsec
  by_cases h14 : 14 ≤ i
  · have hu14 : 0.25575 ≤ V04.size N u := by
      have h := Top.edge_le (by decide : 13 < 24) (show 13 < level N u by omega)
      norm_num [edges,List.getD] at h
      unfold V04.size
      linarith only [h]
    have hw := Article169.A78N10.hit hs hv hl (by linarith only [huv,hu14,hrlo])
    have hvb := single_le_sum (f:=wt N)
      (fun _ h ↦ sub_nonneg.mpr (Article169.B76N10.facts (mem_filter.mp h).1).2.2.2.le) hw
    have hgt : V04.size N v - 0.36935 + (0.10805/18) * debit N p ≥ 0 := by
      unfold debit wt
      unfold wt at hvb
      linarith only [hvb]
    have ht : (1:ℝ) - 0.411765 - V04.size N u > V04.size N v := by linarith only [huv,hrlo]
    rcases (show i = 14 ∨ i = 15 by omega) with hh|hh
    · norm_num [lowPay,hi,hh,fee,topUp,supplement,Article169.A79N10.ticket,
        A80N10.tariff,V20.debits,List.getD] at hd ⊢
      linarith only [hd,ht,hgt,hu14,extra_nonneg N p]
    · have hu15 : 0.26275 ≤ V04.size N u := by
        have h := Top.edge_le (by decide : 14 < 24) (show 14 < level N u by omega)
        norm_num [edges,List.getD] at h
        unfold V04.size
        linarith only [h]
      norm_num [lowPay,hi,hh,fee,topUp,supplement,Article169.A79N10.ticket,
        A80N10.tariff,V20.debits,List.getD] at hd ⊢
      linarith only [hd,ht,hgt,hu15,extra_nonneg N p]
  have hu7 : 0.18375 ≤ V04.size N u := by
    have h := Top.edge_le (by decide : 6 < 24) (show 6 < level N u by omega)
    norm_num [edges,List.getD] at h
    unfold V04.size
    linarith only [h]
  have ht := floor_strip hs (s := {v}) (fun q hq ↦ by
    rw [mem_singleton.mp hq]
    exact ⟨hv,hl,by linarith only [hu7,huv,hrlo]⟩)
  rw [card_singleton,Nat.cast_one] at ht
  have hi13 : i ≤ 13 := by omega
  interval_cases i <;>
    norm_num [lowPay,hi,fee,topUp,supplement,Article169.A79N10.ticket,A80N10.tariff,
      V20.debits,List.getD] at hd ⊢ <;> linarith only [ht,hd]

theorem direct_row (hn : threshold ≤ N) (hp : p ∈ pending N) :
    deficit N p ≤ lowPay N p + extra N p + topUp N p := by
  rcases (A80N10.shape hn hp).2.2 with ⟨ht,⟨hi,_⟩|⟨h2,_⟩⟩|⟨i,hl,hu,hi,_⟩
  · exact direct_single hn hp hi (by decide) le_rfl
  · linarith only [double hn hp ht h2,topUp_nn N p,extra_nonneg N p]
  · exact direct_single hn hp hi hl hu.le

private def directFee (i : ℕ) :=
  fee i + supplement i + 10 * (if i = 9 then 0 else Article169.A81N10.prices i)

private theorem direct_price (hn : threshold ≤ N) (he : Even N) :
    A79N10.singles N + (∑ p ∈ V20.survivors N, toll N p) +
      (∑ p ∈ V20.survivors N, lowPay N p) + (∑ p ∈ V20.survivors N, topUp N p) ≤
    7.202086035549141 * (T09.X N * Q11.density (small N ordinary)) + 8.7169811 * singleErr N := by
  have eq : A79N10.singles N + (∑ p ∈ V20.survivors N, toll N p) =
      ∑ i ∈ range 16, ((if i = 9 then 0 else Article169.A81N10.prices i:ℕ):ℝ) / 10^7 *
        J12a.bandCount N i := by
    have hx := Article169.A81N10.tariff_total hn
    norm_num [sum_range_succ,Article169.A81N10.prices,A80N10.tariff,
      Article169.A79N10.ticket,V20.debits,List.getD] at hx ⊢
    linarith only [hx]
  unfold lowPay topUp
  rw [eq,map_sum fee hn,map_sum supplement hn,← sum_add_distrib,← sum_add_distrib]
  have h := price_upper hn he directFee 7.202086035549141 871698110 8.7169811
    (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
  unfold Article169.A79N10.scale at h
  push_cast at h
  refine le_trans ?_ h
  refine sum_le_sum fun i _ ↦ le_of_eq ?_
  unfold directFee
  push_cast
  ring

def returned (N : ℕ) : ℝ := ∑ p ∈ V20.survivors N \ pending N, topUp N p

theorem returned_nonneg (N : ℕ) : 0 ≤ returned N := sum_nonneg fun _ _ ↦ topUp_nn _ _

theorem direct_expense (hn : threshold ≤ N) :
    expense N + untouched N + returned N ≤ (∑ p ∈ V20.survivors N, lowPay N p) +
      (∑ p ∈ V20.survivors N, extra N p) + (∑ p ∈ V20.survivors N, topUp N p) := by
  have hs : pending N ⊆ V20.survivors N :=
    (filter_subset _ _).trans (Article169.A79N10.surv hn)
  rw [← sum_add_distrib,← sum_add_distrib,← sum_sdiff hs,add_assoc (expense N),
    add_comm (expense N),untouched,returned,← sum_add_distrib]
  exact add_le_add le_rfl (sum_le_sum fun _ hp ↦ direct_row hn hp)

/-- The unswitched comparison retains the original off-diagonal count.
No choice of a quadratic or prime upper price is required. -/
theorem direct (hn : threshold ≤ N) (he : Even N) :
    A79N10.bill N + outside N + reimburse N + back N + returned N + 3.1698114 * singleErr N ≤
    93.331641553 * H N + 18 * (OffDiagonal.count N:ℝ) + A80N06.Early.bandSlack N +
      boost N + 4.500000000000045 * Extended.windowErr N + 1.9433962 * pairErr N := by
  unfold A80N06.Early.bandSlack reimburse
  linarith only [direct_price hn he,direct_expense hn,strip_price hn he,overlap hn he,
    Article169.A80N10.balance_raw hn,R66A10.scale hn he,P13.hpos (above hn)]

/-- Closed marked cost with the original off-diagonal count only. -/
theorem direct_count (hn : threshold ≤ N) (he : Even N) :
    -(84.638962827737766621363 * H N) - 55.065440500000730654405 * totalErr N -
      18 * (OffDiagonal.count N:ℝ) + 18 * shortCount N + A80N06.Early.gain N +
      12.679245 * singleErr N + 7.5660374 * pairErr N + reimburse N +
      A81N06.saved N + back N + returned N + errorReturn N <
      18 * (Article169.D b170 N:ℝ) := by
  linarith only [direct hn he,A81N06.settled hn he,shared hn he]

#print axioms Extended.partition
#print axioms Extended.window_nonneg
#print axioms Extended.window_le
#print axioms Extended.joint_error
#print axioms Extended.price_error
#print axioms extra_nonneg
#print axioms row
#print axioms strip_price
#print axioms untouched_nonneg
#print axioms aggregate
#print axioms residual_budget
#print axioms all_open
#print axioms back_nonneg
#print axioms overlap
#print axioms all_levels
#print axioms errorReturn_nonneg
#print axioms count
#print axioms direct_row
#print axioms returned_nonneg
#print axioms direct_expense
#print axioms direct
#print axioms direct_count
end Article169.B81N06
