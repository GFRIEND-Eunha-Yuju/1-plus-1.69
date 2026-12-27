import Side75A17

/-! One progression budget for the lower pairs and upper triples.
Adapt the BM17 injection to a sign depending on the large-prime set.
All positive pair prices are those of Side75A17 before charging error. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 30000000
set_option maxRecDepth 65536
open scoped Classical
namespace Article169.Next75A17
open Finset Real Sift Duo55 Charge55
variable {N i j : ℕ} {t : Finset ℕ}

/-- The six early pairs and four reserved rows, without repetitions. -/
def rows (N : ℕ) := duo N ∪ (Ico 4 8).biUnion (Anchor57.bag N)

def pairErr (N : ℕ) := ∑ t ∈ rows N, BG08.loss N (BE07.radius N) t

def tripleErr (N : ℕ) := ∑ t ∈ (early N).powersetCard 3, BG17.err N t

private theorem two (ht : t ∈ rows N) : t.card = 2 := by
  rcases mem_union.mp ht with h|h
  · exact (mem_powersetCard.mp h).2
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp h
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
  exact card_eq_two.mpr ⟨_,_,(mem_filter.mp hx).2,rfl⟩

section Mixed
open Kernel53 Scheme53 Ideal53 Ux17
open private Article169.BG17.fits from Route57.G17
variable {s : Finset (Finset ℕ)} {D : Finset ℕ → ℝ}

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
    (D : Finset ℕ → ℝ) (hu : ∀ t ∈ s, (modulus t:ℝ) * Kernel53.level N ordinary (D t) ≤
      (N:ℝ)^(0.499899:ℝ)) (up : Finset ℕ → Bool) :
    (∑ t ∈ s, |test (up t) N (modulus t) ordinary (D t) (realAP N) -
      center (up t) N (modulus t) ordinary (D t)|) ≤ ∑ m ∈ R70A12.marked N, |Ux17.E N m| := by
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
  have hsub : R.image F ⊆ R70A12.marked N := by
    intro m hm
    obtain ⟨⟨t,q⟩,hx,rfl⟩ := mem_image.mp hm
    obtain ⟨htq,hw⟩ := mem_filter.mp hx
    obtain ⟨ht,hq⟩ := mem_product.mp htq
    have hq' := (Nat.mem_divisors.mp hq).1
    obtain ⟨_,hte⟩ := hs t ht
    change Nat.lcm (modulus t) q ∈ _
    rw [(T02.coprime_of_dvd hte hq').lcm_eq_mul]
    refine mem_filter.mpr ⟨?_,fun h ↦ outside hte (hne t ht)
      (dvd_trans (dvd_mul_right _ _) h)⟩
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨T02.modulus_mul_pos hte hq',Nat.le_floor ?_⟩,
      (T02.coprime_mul hte hq').symm⟩
    rw [Nat.cast_mul]
    have hqle := (T17.coeff_bounds (D := D t) hn ho (up t) hq).2 hw
    exact (mul_le_mul_of_nonneg_left hqle.le (Nat.cast_nonneg _)).trans (width_le hn (hu t ht))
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

private theorem mixed_base (hn : threshold ≤ N) (hne : ∀ t ∈ s, 0 < t.card) (hs : ∀ t ∈ s, ∃ l, t ∈ eligible N l)
    (hu : ∀ t ∈ s, (modulus t:ℝ) * level N ordinary (D t) ≤ (N:ℝ)^(0.499899:ℝ)) :
    (∑ t ∈ s, |Ux17.E N (modulus t)|) ≤ ∑ m ∈ R70A12.marked N, |Ux17.E N m| := by
  have hN : (1:ℝ) ≤ N := by exact_mod_cast (show 1 < N from above hn).le
  have hsub : s.image modulus ⊆ R70A12.marked N := by
    intro m hm
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hm
    obtain ⟨_,he⟩ := hs t ht
    refine mem_filter.mpr ⟨?_,outside he (hne t ht)⟩
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨T02.modulus_pos he, Nat.le_floor ?_⟩,
      (mem_filter.mp he).2.symm⟩
    have hl : 1 ≤ level N ordinary (D t) :=
      (one_le_rpow hN (by norm_num [ordinary] : 0 ≤ ordinary)).trans (le_max_left _ _)
    exact (le_mul_of_one_le_right (Nat.cast_nonneg _) hl).trans
      ((hu t ht).trans (rpow_le_rpow_of_exponent_le hN (by norm_num)))
  have hi : Set.InjOn modulus ↑s := by
    refine V11.modulus_injOn ?_
    intro t ht p hp
    obtain ⟨_,he⟩ := hs t ht
    exact S06.prime (mem_filter.mp (mem_filter.mp he).1).1 hp
  calc
    _ = ∑ m ∈ s.image modulus, |Ux17.E N m| := (sum_image hi).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => abs_nonneg _

/-- Bound the absolute corrections before summing, even for varying levels. -/
private theorem mixed_center (hn : threshold ≤ N) (hne : ∀ t ∈ s, 0 < t.card) (hs : ∀ t ∈ s, ∃ l, t ∈ eligible N l)
    (hu : ∀ t ∈ s, (modulus t:ℝ) * level N ordinary (D t) ≤ (N:ℝ)^(0.499899:ℝ))
    (up : Finset ℕ → Bool) (hB : 0 ≤ B) (hb : ∀ t ∈ s, |T04.beta (up t) N ordinary (D t)| ≤ B) :
    (∑ t ∈ s, |Ux17.center (up t) N (modulus t) ordinary (D t) -
      price (up t) N (modulus t) ordinary (D t) (T09.X N)|) ≤
      B * ∑ m ∈ R70A12.marked N, |Ux17.E N m| := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (mixed_base hn hne hs hu) hB)
  rw [mul_sum]
  refine sum_le_sum fun t ht => ?_
  rw [Ux17.center, T04.center, add_sub_cancel_left, abs_mul]
  exact mul_le_mul_of_nonneg_right (hb t ht) (abs_nonneg _)

/-- The tail and the base give a single absolute error estimate for the ideal prices. -/
private theorem mixed_abs_sum (hn : threshold ≤ N) (hne : ∀ t ∈ s, 0 < t.card) (hs : ∀ t ∈ s, ∃ l, t ∈ eligible N l)
    (hu : ∀ t ∈ s, (modulus t:ℝ) * level N ordinary (D t) ≤ (N:ℝ)^(0.499899:ℝ))
    (up : Finset ℕ → Bool) (hB : 0 ≤ B) (hb : ∀ t ∈ s, |T04.beta (up t) N ordinary (D t)| ≤ B) :
    (∑ t ∈ s, |test (up t) N (modulus t) ordinary (D t) (realAP N) -
      price (up t) N (modulus t) ordinary (D t) (T09.X N)|) ≤
      (1 + B) * ∑ m ∈ R70A12.marked N, |Ux17.E N m| := by
  rw [add_mul, one_mul]
  refine le_trans ?_ (add_le_add (mixed_tail hn hne hs D hu up)
    (mixed_center hn hne hs hu up hB hb))
  rw [← sum_add_distrib]
  exact sum_le_sum fun _ _ => abs_sub_le _ _ _


/-- A modulus carrying a pair cannot carry a triple. The sign of the
sieve may vary because injectivity was proved before bounding coefficients. -/
theorem joint_error (hn : threshold ≤ N) (he : Even N) :
    pairErr N + tripleErr N ≤ 1.00000000000001 * R70A12.markedErr N := by
  let T := (early N).powersetCard 3
  let U := rows N ∪ T
  let up := fun t : Finset ℕ ↦ decide (t.card = 3)
  have hd : Disjoint (rows N) T := disjoint_left.mpr fun _ hp ht ↦ by
    have h := two hp
    have h' := (mem_powersetCard.mp ht).2
    omega
  have info (t : Finset ℕ) (ht : t ∈ U) :
      0 < t.card ∧ (∃ l, t ∈ eligible N l) ∧
      (modulus t:ℝ) * level N ordinary (BE07.radius N t) ≤ (N:ℝ)^(0.499899:ℝ) := by
    rcases mem_union.mp ht with h|h
    · refine ⟨by rw [two h]; decide,?_⟩
      rcases mem_union.mp h with h|h
      · exact ⟨BD08.fits_some hn h, BE07.support hn h⟩
      obtain ⟨i,hi,hi'⟩ := mem_biUnion.mp h
      have hu : i < 16 := (mem_Ico.mp hi).2.trans (by decide)
      exact ⟨⟨[0,i], BM06.eligible hn hu hi'⟩, BM15.support hn hu hi'⟩
    · obtain ⟨l,_,hl⟩ := Article169.BG17.fits hn h
      exact ⟨by rw [(mem_powersetCard.mp h).2]; decide, ⟨l,hl⟩, BG17.support hn h⟩
  have hb (t : Finset ℕ) (_ : t ∈ U) :
      |T04.beta (up t) N ordinary (BE07.radius N t)| ≤ 0.00000000000001 := by
    have hv := (T10.density_le hn he (le_refl ordinary)).trans
      (one_div_le_one_div_of_le (by positivity : (0:ℝ) < 10^16)
        (pow_le_pow_right₀ (by norm_num) (by decide : 16 ≤ 10001)))
    exact (Ux06.beta_density hn (by norm_num [ordinary] : 0 < ordinary) _ _).trans
      ((mul_le_mul_of_nonneg_left hv (by norm_num : (0:ℝ) ≤ 2.9)).trans (by norm_num))
  have h := mixed_abs_sum (s := U) (D := BE07.radius N) hn (fun t ht ↦ (info t ht).1)
    (fun t ht ↦ (info t ht).2.1) (fun t ht ↦ (info t ht).2.2) up (by norm_num) hb
  unfold U at h
  rw [sum_union hd] at h
  refine le_trans ?_ (h.trans_eq ?_)
  · refine add_le_add (sum_le_sum fun t ht ↦ ?_) (sum_le_sum fun t ht ↦ ?_)
    · rw [show up t = false by simp [up,two ht]]
      exact le_rfl
    · rw [show up t = true by simp [up,(mem_powersetCard.mp ht).2]]
      exact le_rfl
  · unfold R70A12.markedErr
    ring

end Mixed

/- Encode the six early unordered labels by the sums of 0,1,4 and
the four outside labels by 14 through 17. -/
open private Article169.BQ16.keys Article169.BQ16.apart from Route60.Q16

private def digit (i : ℕ) := if i = 2 then 4 else if i < 2 then i else 10+i
private def tag (N : ℕ) (t : Finset ℕ) := ∑ p ∈ t, digit (Tables.level N p)
private def fee (N k : ℕ) := ∑ t ∈ rows N with tag N t = k, BG08.loss N (BE07.radius N) t

private theorem fee_bound {S : Finset (Finset ℕ)} {k : ℕ} (hs : S ⊆ rows N)
    (hf : ∀ t ∈ S, tag N t = k) :
    (∑ t ∈ S, BG08.loss N (BE07.radius N) t) ≤ fee N k :=
  sum_le_sum_of_subset_of_nonneg (fun t ht ↦ mem_filter.mpr ⟨hs ht,hf t ht⟩)
    (fun _ _ _ ↦ abs_nonneg _)

private theorem same (N : ℕ) (i : ℕ) :
    ∀ t ∈ (J12a.band N i).powersetCard 2, tag N t = digit i + digit i := by
  intro t ht
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp ht
  calc
    _ = ∑ _p ∈ t, digit i := sum_congr rfl fun p hp ↦ congrArg digit (mem_filter.mp (hs hp)).2
    _ = _ := by rw [sum_const,smul_eq_mul,hc,two_mul]

private theorem crossTag (N : ℕ) (hne : i ≠ j) :
    ∀ t ∈ Article169.BQ16.keys N i j, tag N t = digit i + digit j := by
  intro t ht
  obtain ⟨⟨p,q⟩,hx,rfl⟩ := mem_image.mp ht
  obtain ⟨hp,hq⟩ := mem_product.mp hx
  change tag N {p,q} = _
  rw [tag, sum_pair (Article169.BQ16.apart hne hp hq), (mem_filter.mp hp).2,
    (mem_filter.mp hq).2]

private theorem together (N : ℕ) :
    11.6603773 * fee N 0 + 10.8679245 * fee N 1 + 10.0754717 * fee N 4 +
    10.0754717 * fee N 2 + 9.2830189 * fee N 5 + 8.490566 * fee N 8 +
    1.8370622 * fee N 14 + 4.2307288 * fee N 15 + 5.0943396 * fee N 16 +
    4.8490566 * fee N 17 ≤ 11.6603773 * pairErr N := by
  have hf (k : ℕ) : 0 ≤ fee N k := sum_nonneg fun _ _ ↦ abs_nonneg _
  have h : (∑ k ∈ ({0,1,4,2,5,8,14,15,16,17} : Finset ℕ), fee N k) ≤ pairErr N := by
    unfold fee pairErr
    rw [sum_fiberwise_eq_sum_filter]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ abs_nonneg _
  norm_num [sum_insert] at h
  linarith only [h,hf 1,hf 4,hf 2,hf 5,hf 8,hf 14,hf 15,hf 16,hf 17]

private def base (N : ℕ) := (T09.X N * Q11.density (small N ordinary)) / 12.9023388

private theorem base_id (N : ℕ) :
    12.9023388 * base N = T09.X N * Q11.density (small N ordinary) := by
  unfold base
  ring

private theorem base_pos (N : ℕ) (he : Even N) : 0 ≤ base N :=
  div_nonneg (mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le) (by norm_num)

section Reserve
open Anchor57
open private Article169.R66A14.ids Article169.R66A14.mass
  Article169.R66A14.pair_integral Article169.R66A14.pairsAt
  Article169.R66A14.lossAt Article169.R66A14.ap Article169.R66A14.idx
  Article169.R66A14.avg Article169.R66A14.lo Article169.R66A14.wt
  Article169.R66A14.pf Article169.R66A14.gap Article169.R66A14.X
  Article169.R66A14.x0 Article169.R66A14.A Article169.R66A14.B
  Article169.R66A14.E1 Article169.R66A14.F1 from R66A14
open private Article169.BQ11.orientation Article169.BQ11.product_eq from Route60.Q11
open private Article169.Pair74.meanQ Article169.Pair74.table Article169.Pair74.lower_axis
  Article169.Pair74.loss from Pair74
private theorem lower (hn : threshold ≤ N) (he : Even N) (hl : 4 ≤ i) (hu : i < 8) :
    (Pair74.rate i : ℝ) * base N - fee N (10+i) ≤ block N i := by
  have hi : i ∈ Article169.R66A14.ids := mem_Ico.mpr ⟨by omega,hu⟩
  obtain ⟨_,h0,hc⟩ := Article169.Pair74.table i hi
  have h0' : 0 ≤ (Article169.Pair74.meanQ i : ℝ) := Rat.cast_nonneg.mpr h0
  have ht : (Pair74.rate i : ℝ) ≤ 12.9023388 * (Article169.R66A14.lo 0 : ℝ) * Article169.R66A14.lo i * Article169.Pair74.meanQ i := by
    have h := (Rat.cast_le (K := ℝ)).mpr hc
    push_cast at h
    norm_num at h ⊢
    exact h
  have hm := Article169.R66A14.mass hn (by decide : 0 < 8)
  have ha := Article169.R66A14.mass hn hu
  have hx := mul_le_mul (base_id N).le hm.2.1 hm.1 (Article169.R66A14.x0 he)
  have hy := mul_le_mul_of_nonneg_left ha.2.1 h0'
  have hz := mul_le_mul hx (hy.trans (Article169.Pair74.lower_axis hn hi))
    (mul_nonneg h0' ha.1) (mul_nonneg (Article169.R66A14.x0 he) (hm.1.trans hm.2.1))
  have hb : (Pair74.rate i : ℝ) * base N ≤ Article169.R66A14.X N * Article169.R66A14.wt N 0 *
      ∑ q ∈ J12a.band N i, Article169.R66A14.pf i (Article169.R66A14.avg 0) (Article169.R66A14.gap N i q) * Z13.a q := by
    refine (mul_le_mul_of_nonneg_right ht (base_pos N he)).trans ?_
    exact (le_of_eq (by ring)).trans hz
  have hsum : (Pair74.rate i : ℝ) * base N ≤ ∑ q ∈ J12a.band N i,
      (Article169.R66A14.pairsAt N q + Article169.R66A14.lossAt N q) := by
    rw [mul_sum] at hb
    refine hb.trans (sum_le_sum fun q hq ↦ ?_)
    refine le_trans (le_of_eq ?_) (Article169.R66A14.pair_integral hn he hi hq)
    ring
  rw [sum_add_distrib, ← sub_le_iff_le_add] at hsum
  have herr : (∑ t ∈ bag N i, BG08.loss N (BE07.radius N) t) ≤ fee N (10+i) := by
    refine fee_bound (fun t ht ↦ mem_union_right _ (mem_biUnion.mpr
      ⟨i, mem_Ico.mpr ⟨hl,hu⟩, ht⟩)) ?_
    rw [bag, Article169.BQ11.product_eq N (by omega : 1 ≤ i)]
    simpa only [Article169.BQ16.keys, digit, show i ≠ 2 by omega, show ¬ i < 2 by omega,
      ite_false, ite_true, zero_add, show (0:ℕ) ≠ 2 by decide, show (0:ℕ) < 2 by decide]
      using crossTag N (show 0 ≠ i by omega)
  rw [bag,sum_image (fun _ hx _ hy h ↦
    Article169.BQ11.orientation (by omega : 1 ≤ i) hx hy h),
    Article169.BQ11.product_eq N (by omega : 1 ≤ i),sum_product,sum_comm] at herr
  refine (sub_le_sub le_rfl herr).trans (hsum.trans_eq ?_)
  rw [block, Article169.BQ11.product_eq N (by omega : 1 ≤ i), sum_product, sum_comm]
  rfl

private theorem reserve (hn : threshold ≤ N) (he : Even N) :
    2.112527563371992076 * base N - (1.8370622 * fee N 14 + 4.2307288 * fee N 15 +
      5.0943396 * fee N 16 + 4.8490566 * fee N 17) ≤ Tail74.reserve N := by
  have h4 := lower hn he (by decide : 4 ≤ 4) (by decide)
  have h5 := lower hn he (by decide : 4 ≤ 5) (by decide)
  have h6 := lower hn he (by decide : 4 ≤ 6) (by decide)
  have h7 := lower hn he (by decide : 4 ≤ 7) (by decide)
  norm_num [Pair74.rate, List.getD] at h4 h5 h6 h7
  unfold Tail74.reserve
  linarith only [h4, h5, h6, h7]

end Reserve

section Pairs
open private Article169.BQ08.band Article169.BQ08.D Article169.BQ08.arg Article169.BQ08.nonneg
  Article169.BQ08.nodes Article169.BQ08.cap Article169.BQ08.cap_le Article169.BQ08.window
  Article169.BQ08.delta Article169.BQ08.weight Article169.BQ08.point Article169.BQ08.F from Route60.Q08
open private Article169.BQ11.slots Article169.BQ11.partition Article169.BQ11.disjoint
  Article169.BQ11.early from Route60.Q11
open private Article169.BQ16.inject
  Article169.BQ16.diag_eq Article169.BQ16.acts Article169.BQ16.cross_eq from Route60.Q16
open private Article169.BM17.in_early from Route57.M17
open private Article169.Rect64.rect11 Article169.Rect64.rect12 Article169.Rect64.rect22
  Article169.Rect64.ordered Article169.Rect64.box from Rect64
open private Article169.R66A08.mass Article169.R66A08.mixedBox Article169.R66A08.mixedCost
  Article169.R66A08.numeric01 Article169.R66A08.numeric02 from R66A08
private theorem price (hn : threshold ≤ N) (he : Even N) {S : Finset (Finset ℕ)}
    {k : ℕ} (ht : ∀ t ∈ S, tag N t = k) (hs : S ⊆ Duo55.duo N) {L U B : ℚ}
    (hm : (L:ℝ) ≤ ∑ t ∈ S, 1 / ((modulus t).totient:ℝ))
    (hd : (∑ t ∈ S, Article169.BQ08.delta N t) ≤ (U:ℝ))
    (hc : 0 ≤ 0.9999999999 * L - U ∧ B ≤ 12.9023388 * (0.9999999999 * L - U)) :
    (B:ℝ) * base N - fee N k ≤ ∑ t ∈ S, Article169.BQ16.acts N t := by
  have herr := fee_bound (N := N) (S := S) (k := k) (fun _ hx ↦ mem_union_left _ (hs hx)) ht
  have hf : ((0.9999999999 * L - U : ℚ):ℝ) ≤ ∑ t ∈ S,
      Kernel53.factor false N ordinary (BE07.radius N t) * (1 / ((modulus t).totient:ℝ)) := by
    simp only [Article169.BQ08.delta,Article169.BQ08.F,sub_mul,sum_sub_distrib,← mul_sum] at hd
    push_cast
    norm_num only [Rat.cast_ofScientific]
    linarith only [hd,mul_le_mul_of_nonneg_left hm (by norm_num : (0:ℝ) ≤ 0.9999999999)]
  have hx := mul_le_mul (base_id N).le hf ((Rat.cast_nonneg (K := ℝ)).mpr hc.1)
    (mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le)
  have hmain : (B:ℝ) * base N ≤ ∑ t ∈ S,
      Ideal53.price false N (modulus t) ordinary (BE07.radius N t) (T09.X N) := by
    have h := (Rat.cast_le (K := ℝ)).mpr hc.2
    rw [Rat.cast_mul,show ((12.9023388:ℚ):ℝ) = 12.9023388 by norm_num] at h
    refine (mul_le_mul_of_nonneg_right h (base_pos N he)).trans ?_
    rw [mul_right_comm]
    refine hx.trans_eq ?_
    rw [mul_sum]
    exact sum_congr rfl fun t _ ↦ by unfold Ideal53.price; ring
  refine (sub_le_sub hmain herr).trans ?_
  rw [← sum_sub_distrib]
  refine sum_le_sum fun t _ ↦ le_trans ?_
    (Test53.tests hn he (by norm_num [ordinary] : 0 < ordinary) (modulus t) (BE07.radius N t)).1
  rw [BG08.loss,sub_le_comm,abs_sub_comm]
  exact le_abs_self _

private theorem band1 (hn : threshold ≤ N) :
    0.129356021212 ≤ Z10.mass (J12a.band N 1) := by
  rw [Z10.mass, BD11.band_eq hn (by decide : 1 < 16),
    show Range52.edge 1 = 0.105 by norm_num [Range52.edge,Tables.edges,List.getD],
    show Range52.edge (1+1) = 0.1195 by norm_num [Range52.edge,Tables.edges,List.getD]]
  refine le_trans ?_ (BD11.interval_lower hn (by norm_num) (by norm_num) (by norm_num))
  rw [le_sub_iff_add_le,le_log_iff_exp_le (by norm_num)]
  refine (Real.exp_bound' (by norm_num) (by norm_num) (n:=10) (by decide)).trans ?_
  norm_num [sum_range_succ, Nat.factorial]

private theorem band2 (hn : threshold ≤ N) :
    0.118247827668 ≤ Z10.mass (J12a.band N 2) := by
  rw [Z10.mass, BD11.band_eq hn (by decide : 2 < 16),
    show Range52.edge 2 = 0.1195 by norm_num [Range52.edge,Tables.edges,List.getD],
    show Range52.edge (2+1) = 0.1345 by norm_num [Range52.edge,Tables.edges,List.getD]]
  refine le_trans ?_ (BD11.interval_lower hn (by norm_num) (by norm_num) (by norm_num))
  rw [le_sub_iff_add_le,le_log_iff_exp_le (by norm_num)]
  refine (Real.exp_bound' (by norm_num) (by norm_num) (n:=10) (by decide)).trans ?_
  norm_num [sum_range_succ, Nat.factorial]

private theorem pair11 (hn : threshold ≤ N) (he : Even N) :
    0.09379995270253464780 * base N - fee N 2 ≤ BQ16.diag N 1 := by
  rw [Article169.BQ16.diag_eq N (by decide : 1 < 3)]
  have h := (Rat.cast_le (K := ℝ)).mpr Article169.Rect64.rect11
  rw [show (0.09379995270253464780:ℝ) = ((0.09379995270253464780:ℚ):ℝ) by norm_num]
  refine price hn he (same N 1) (L := 0.0083664901118996969738252) (U := 0.00219298803055/2) ?_ ?_ ?_ (by norm_num)
  · intro t ht
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp ht
    exact mem_powersetCard.mpr ⟨fun _ hx ↦ Article169.BQ11.early (by decide : 1 < 3) (hs hx),hc⟩
  · exact le_trans (by norm_num) (BD11.pair_lower hn (filter_subset _ _) (by norm_num) (band1 hn))
  · rw [Rat.cast_div,Rat.cast_ofNat]
    linarith only [Article169.Rect64.ordered hn (by decide : 1 < 3),h]

private theorem pair22 (hn : threshold ≤ N) (he : Even N) :
    0.06838315102047428723 * base N - fee N 8 ≤ BQ16.diag N 2 := by
  rw [Article169.BQ16.diag_eq N (by decide : 2 < 3)]
  have h := (Rat.cast_le (K := ℝ)).mpr Article169.Rect64.rect22
  rw [show (0.06838315102047428723:ℝ) = ((0.06838315102047428723:ℚ):ℝ) by norm_num]
  refine price hn he (same N 2) (L := 0.0069912743741005131585207) (U := 0.00338243165478/2) ?_ ?_ ?_ (by norm_num)
  · intro t ht
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp ht
    exact mem_powersetCard.mpr ⟨fun _ hx ↦ Article169.BQ11.early (by decide : 2 < 3) (hs hx),hc⟩
  · exact le_trans (by norm_num) (BD11.pair_lower hn (filter_subset _ _) (by norm_num) (band2 hn))
  · rw [Rat.cast_div,Rat.cast_ofNat]
    linarith only [Article169.Rect64.ordered hn (by decide : 2 < 3),h]

private theorem lower12 (hn : threshold ≤ N) :
    0.129356021212 * 0.118247827668 ≤
      ∑ p ∈ J12a.band N 1, ∑ q ∈ J12a.band N 2, 1 / ((p*q).totient:ℝ) := by
  rw [BD11.cross N (by decide : 1 ≠ 2)]
  exact mul_le_mul (band1 hn) (band2 hn) (by norm_num)
    ((by norm_num : (0:ℝ) ≤ 0.129356021212).trans (band1 hn))

private theorem pair12 (hn : threshold ≤ N) (he : Even N) :
    0.16202848869225602161 * base N - fee N 5 ≤ BQ16.cross N 1 2 := by
  have hi : 1 < 3 := by decide
  have hj : 2 < 3 := by decide
  have hne : (1:ℕ) ≠ 2 := by decide
  rw [Article169.BQ16.cross_eq hi hj hne,
    show (0.16202848869225602161:ℝ) = ((0.16202848869225602161:ℚ):ℝ) by norm_num]
  refine price hn he (crossTag N hne) (L := 0.0152960685040947284936160) (U := 0.00273799734943) ?_ ?_ ?_ (by norm_num)
  · intro t ht
    obtain ⟨⟨p,q⟩,hx,rfl⟩ := mem_image.mp ht
    obtain ⟨hp,hq⟩ := mem_product.mp hx
    refine mem_powersetCard.mpr ⟨?_, card_eq_two.mpr ⟨p,q,Article169.BQ16.apart hne hp hq,rfl⟩⟩
    intro r hr
    rcases mem_insert.mp hr with h | h
    · rw [h]; exact Article169.BQ11.early hi hp
    · rw [mem_singleton.mp h]; exact Article169.BQ11.early hj hq
  · rw [Article169.BQ16.keys,sum_image (Article169.BQ16.inject hne N),sum_product]
    refine le_trans (by norm_num) ((lower12 hn).trans_eq
      (sum_congr rfl fun p hp ↦ sum_congr rfl fun q hq ↦ ?_))
    dsimp only
    rw [modulus,prod_pair (Article169.BQ16.apart hne hp hq)]
  · rw [Article169.BQ16.keys,sum_image (Article169.BQ16.inject hne N)]
    refine le_trans (sum_le_sum ?_) ((Article169.Rect64.box hn hi hj).trans ((Rat.cast_le (K := ℝ)).mpr Article169.Rect64.rect12))
    rintro ⟨p,q⟩ h
    obtain ⟨hp,hq⟩ := mem_product.mp h
    exact Article169.BQ08.point hn (Article169.BQ11.early hi hp) (Article169.BQ11.early hj hq)
      (Article169.BQ16.apart hne hp hq)

private theorem mixedPrice (hn : threshold ≤ N) (he : Even N)
    (hj : j < 3) (hne : 0 ≠ j) {L U B : ℚ}
    (hm : (L:ℝ) ≤ Z10.mass (J12a.band N j)) (hu : Article169.R66A08.mixedCost j ≤ U)
    (hc : 0 ≤ L ∧ 0 ≤ 0.9999999999 * (0.187682163034 * L) - U ∧
      B ≤ 12.9023388 * (0.9999999999 * (0.187682163034 * L) - U)) :
    (B:ℝ) * base N - fee N (digit 0 + digit j) ≤ BQ16.cross N 0 j := by
  rw [Article169.BQ16.cross_eq (by decide : 0 < 3) hj hne]
  refine price hn he (crossTag N hne) ?_ ?_ ?_ hc.2
  · intro t ht
    obtain ⟨⟨p,q⟩,hx,rfl⟩ := mem_image.mp ht
    obtain ⟨hp,hq⟩ := mem_product.mp hx
    refine mem_powersetCard.mpr ⟨?_, card_eq_two.mpr ⟨p,q,Article169.BQ16.apart hne hp hq,rfl⟩⟩
    intro r hr
    rcases mem_insert.mp hr with h | h
    · rw [h]; exact Article169.BM17.in_early hp
    · rw [mem_singleton.mp h]; exact Article169.BQ11.early hj hq
  · rw [Article169.BQ16.keys, sum_image (Article169.BQ16.inject hne N), sum_product,
      Rat.cast_mul, show ((0.187682163034:ℚ):ℝ) = 0.187682163034 by norm_num]
    refine (mul_le_mul (Article169.R66A08.mass hn) hm ((Rat.cast_nonneg (K := ℝ)).mpr hc.1)
      ((by norm_num : (0:ℝ) ≤ 0.187682163034).trans (Article169.R66A08.mass hn))).trans_eq ?_
    rw [← BD11.cross N hne]
    refine sum_congr rfl fun p hp ↦ sum_congr rfl fun q hq ↦ ?_
    dsimp only
    rw [modulus, prod_pair (Article169.BQ16.apart hne hp hq)]
  · rw [Article169.BQ16.keys,sum_image (Article169.BQ16.inject hne N)]
    refine le_trans (sum_le_sum ?_) ((Article169.R66A08.mixedBox hn hj).trans ((Rat.cast_le (K := ℝ)).mpr hu))
    rintro ⟨p,q⟩ h
    obtain ⟨hp,hq⟩ := mem_product.mp h
    exact Article169.BQ08.point hn (Article169.BM17.in_early hp) (Article169.BQ11.early hj hq)
      (Article169.BQ16.apart hne hp hq)

private theorem pair01 (hn : threshold ≤ N) (he : Even N) :
    0.28461935413932 * base N - fee N 1 ≤ BQ16.cross N 0 1 := by
  rw [show (0.28461935413932:ℝ) = ((0.28461935413932:ℚ):ℝ) by norm_num]
  refine mixedPrice (j := 1) hn he (by decide) (by decide) (L := 0.129356021212) ?_
    Article169.R66A08.numeric01 (by norm_num)
  rw [show ((0.129356021212:ℚ):ℝ) = 0.129356021212 by norm_num]
  exact band1 hn

private theorem pair02 (hn : threshold ≤ N) (he : Even N) :
    0.25003797069841 * base N - fee N 4 ≤ BQ16.cross N 0 2 := by
  rw [show (0.25003797069841:ℝ) = ((0.25003797069841:ℚ):ℝ) by norm_num]
  refine mixedPrice (j := 2) hn he (by decide) (by decide) (L := 0.118247827668) ?_
    Article169.R66A08.numeric02 (by norm_num)
  rw [show ((0.118247827668:ℚ):ℝ) = 0.118247827668 by norm_num]
  exact band2 hn

private theorem price00 (hn : threshold ≤ N) (he : Even N) :
    0.01651472386280223624 * (T09.X N * Q11.density (small N ordinary)) - fee N 0 ≤
      BQ16.diag N 0 := by
  rw [Article169.BQ16.diag_eq N (by decide : 0 < 3)]
  let S := (J12a.band N 0).powersetCard 2
  have hs : S ⊆ Duo55.duo N := by
    intro t ht
    obtain ⟨ht,hc⟩ := mem_powersetCard.mp ht
    exact mem_powersetCard.mpr ⟨fun _ hx ↦ Article169.BM17.in_early (ht hx),hc⟩
  have herr : (∑ t ∈ S, BG08.loss N (BE07.radius N) t) ≤ fee N 0 :=
    fee_bound (fun _ hx ↦ mem_union_left _ (hs hx)) (same N 0)
  have hm : 0.01651472386280223624 * (T09.X N * Q11.density (small N ordinary)) ≤
      ∑ t ∈ S, Ideal53.price false N (modulus t) ordinary (BE07.radius N t) (T09.X N) := by
    refine (mul_le_mul_of_nonneg_right (R70A08.factor00 hn)
      (mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le)).trans_eq ?_
    rw [sum_mul]
    exact sum_congr rfl fun t _ ↦ by unfold Ideal53.price; ring
  refine (sub_le_sub hm herr).trans ?_
  rw [← sum_sub_distrib]
  refine sum_le_sum fun t _ ↦ le_trans ?_
    (Test53.tests hn he (by norm_num [ordinary] : 0 < ordinary) (modulus t) (BE07.radius N t)).1
  rw [BG08.loss,sub_le_comm,abs_sub_comm]
  exact le_abs_self _

end Pairs

open private Article169.R70A16.code Article169.R70A16.code_band
  Article169.R70A16.loss Article169.R70A16.local_sieve from R70A16
open private Article169.BN17.first_sub from Route58.N17
open private Article169.Side75A17.price_point Article169.Side75A17.side_explicit_local
  Article169.Side75A17.tri01_local Article169.Side75A17.tri10_local
  Article169.Side75A17.cube1_local Article169.Side75A17.tri12_local
  Article169.Side75A17.tri20_local Article169.Side75A17.tri21_local from Side75A17

/-- Error on the pure 000 slice. This slice has code 12, outside the seven
mixed prices. -/
def pureErr (N : ℕ) := Article169.R70A16.loss N (fun k ↦ k = 12)

def cap (N : ℕ) :=
  0.00160891918284432 * (T09.X N * Q11.density (small N ordinary))

theorem pure_bounds (hn : threshold ≤ N) (he : Even N) :
    max 0 (Base58.triples N - cap N) ≤ pureErr N ∧ pureErr N ≤ tripleErr N := by
  constructor
  · refine max_le ?_ (sub_le_iff_le_add'.mpr ?_)
    · unfold pureErr Article169.R70A16.loss
      refine sum_nonneg fun t _ ↦ ?_
      split
      · exact abs_nonneg _
      · exact le_rfl
    rw [Base58.triples, BM17.anchor_eq]
    have hs : (J12a.band N 0).powersetCard 3 ⊆ (early N).powersetCard 3 := by
      intro t ht
      obtain ⟨h, hc⟩ := mem_powersetCard.mp ht
      exact mem_powersetCard.mpr ⟨h.trans (Article169.BN17.first_sub N), hc⟩
    refine (Article169.R70A16.local_sieve hn he hs (P := fun k ↦ k = 12) ?_).trans
      (add_le_add (TripleGrid74.main000 hn he) le_rfl)
    intro t ht
    obtain ⟨h,hc⟩ := mem_powersetCard.mp ht
    rw [Article169.R70A16.code_band h,hc]
    decide
  · unfold pureErr Article169.R70A16.loss tripleErr
    refine sum_le_sum fun t _ ↦ ?_
    split
    · exact le_rfl
    · exact abs_nonneg _

private theorem full (hn : threshold ≤ N) (he : Even N) :
    (∑ p ∈ V20.survivors N, ((hits (V20.low N (N-p))).choose 3 : ℝ)) ≤
      0.025164090197377 * (T09.X N * Q11.density (small N ordinary)) +
      tripleErr N := by
  rw [BG17.moments_eq hn]
  refine le_trans ?_ (add_le_add (R71A11.main_all_refined hn he) le_rfl)
  unfold tripleErr
  rw [← sum_add_distrib]
  refine sum_le_sum fun t _ => (Test53.tests hn he (by norm_num [ordinary] : 0 < ordinary)
    (modulus t) (BE07.radius N t)).2.trans ?_
  rw [add_comm,← sub_le_iff_le_add]
  exact le_abs_self _

private theorem price_loss (N : ℕ) :
    4.7105121 * Article169.R70A16.loss N (fun k ↦ 4 ≤ k ∧ k ≤ 6) +
    2.1347711 * Article169.R70A16.loss N (fun k ↦ k = 6) + 12.4425897 * Article169.R70A16.loss N (fun k ↦ k = 9) +
    5.1283021 * Article169.R70A16.loss N (fun k ↦ k = 3) + 1.1137466 * Article169.R70A16.loss N (fun k ↦ k = 1) +
    4.2695411 * Article169.R70A16.loss N (fun k ↦ k = 8) + 3.6026956 * Article169.R70A16.loss N (fun k ↦ k = 2) +
    12.4425897 * pureErr N ≤ 12.4425897 * tripleErr N := by
  simp only [pureErr, Article169.R70A16.loss, tripleErr, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun t _ ↦ ?_
  by_cases hc : Article169.R70A16.code N t = 12
  · rw [hc]
    norm_num
  · rw [ite_eq_right hc, mul_zero, add_zero]
    exact Article169.Side75A17.price_point _ _ (abs_nonneg _)

private theorem shared (hn : threshold ≤ N) (he : Even N) :
    10.754803661905823088789077869 * base N +
      (12.623449354672518458411801056 / 3) * (T09.X N * Q11.density (small N ordinary)) +
      5.3207547 * Third58.refund N + 3.169811299999 * R70A12.markedErr N +
      35.7946184 * (cap N - Base58.triples N) + 12.4425897 * pureErr N -
      18.00000000000018 * totalErr N - 11.6603773 * pairErr N - 17.1520237 * tripleErr N ≤ Budget64.S N := by
  have h00 : 0.01651472386280223624 * (T09.X N * Q11.density (small N ordinary)) -
      fee N 0 ≤ ∑ p ∈ V20.survivors N, ((Anchor57.start N p).card.choose 2 : ℝ) :=
    price00 hn he
  unfold cap Budget64.S
  rw [← BP16.ledger hn, R64A01.price hn]
  linarith only [Tail74.moments hn, reserve hn he, h00,
    pair01 hn he, pair02 hn he,
    pair11 hn he, pair12 hn he, pair22 hn he,
    Article169.Side75A17.side_explicit_local hn he, Article169.Side75A17.tri01_local hn he, Article169.Side75A17.tri10_local hn he,
    Article169.Side75A17.cube1_local hn he, Article169.Side75A17.tri12_local hn he, Article169.Side75A17.tri20_local hn he, Article169.Side75A17.tri21_local hn he,
    R70A12.root_complement hn he, R70A12.singles_marked hn he, full hn he,
    price_loss N, together N]

/-- The separate charges expose both actual errors and the pure-triple credit. -/
theorem directional (hn : threshold ≤ N) (he : Even N) :
    65.04547779206312064897 * (H N + 0.999999999999 * (H N / log N)) +
      5.3207547 * Third58.refund N + 3.169811299999 * R70A12.markedErr N +
      35.7946184 * (cap N - Base58.triples N) + 12.4425897 * pureErr N -
      18.00000000000018 * totalErr N - 11.6603773 * pairErr N - 17.1520237 * tripleErr N ≤ Budget64.S N := by
  have h := shared hn he
  have hid := base_id N
  linarith only [h, hid, R71A08.base_tight hn he, P13.hpos (above hn),
    div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)]


/-- The coefficient on the actual triple deficit changes at zero. A
positive excess forces an error on the 000 slice, which is unavailable
to the 001 price. The pair rebate is the difference of the two tariffs. -/
theorem tradeoff (hn : threshold ≤ N) (he : Even N) :
    65.04547779206312064897 * (H N + 0.999999999999 * (H N / log N)) +
      5.3207547 * Third58.refund N + 35.7946184 * (cap N - Base58.triples N) +
      12.4425897 * max 0 (Base58.triples N - cap N) + 5.4916464 * pairErr N -
      18.00000000000018 * totalErr N - 13.982212400001171520237 * R70A12.markedErr N ≤
      Budget64.S N := by
  linarith only [directional hn he, joint_error hn he, (pure_bounds hn he).1]

/-- With exactly the Side75A17 credits retained, charge all pairs and
triples once. No prefix, cut, or distribution hypothesis is needed. -/
theorem finite (hn : threshold ≤ N) (he : Even N) :
    65.04547779206312064897 * (H N + 0.999999999999 * (H N / log N)) +
      5.3207547 * Third58.refund N + 3.169811299999 * R70A12.markedErr N +
      35.7946184 * R74PairGrid.unused N - 142.535878900000351520237 * totalErr N ≤
      Budget64.S N := by
  have h := tradeoff hn he
  have hp : 0 ≤ pairErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  have ht := le_max_left (0:ℝ) (Base58.triples N - cap N)
  unfold R74PairGrid.unused
  unfold cap at h ht
  linarith only [h, hp, ht, R70A12.marked_le N]

/-- Even if all of the directional discrepancy lies on the 000 slice,
its triple cost is paid with a single marked budget. -/
theorem floor (hn : threshold ≤ N) (he : Even N) :
    65.04547779206312064897 * (H N + 0.999999999999 * (H N / log N)) +
      5.3207547 * Third58.refund N + 28.8436751 * pairErr N -
      18.00000000000018 * totalErr N - 37.334241100001405040524 * R70A12.markedErr N ≤
      Budget64.S N := by
  obtain ⟨h,h'⟩ := pure_bounds hn he
  linarith only [directional hn he, joint_error hn he, h', (le_max_right _ _).trans h]

#print axioms joint_error
#print axioms directional
#print axioms tradeoff
#print axioms finite
#print axioms floor

end Article169.Next75A17
