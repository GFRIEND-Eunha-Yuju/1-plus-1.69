import Close85

/-! Charge the empty window and the mixed/high-rank tests on disjoint
parts of the corrected discrepancy. The root is shared by the two
complementary families, including in the case of a Page candidate.
The injection proofs below specialize Mixed79 and A85N06, with the
support restriction from A77N10 retained after correcting the bias. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 25000000
open scoped Classical
namespace Article169.A86N08
open Finset Real Sift Tables Charge55
open Next75A17 (pairErr tripleErr pureErr)
open B76N17 (singleErr)
open B81N10 (extraErr)
open A85N06 (highLoss)
variable {N : ℕ} {L : Finset ℕ} {Y : ℝ}

def outsideCost (N : ℕ) (L : Finset ℕ) (Y : ℝ) :=
  ∑ m ∈ A77N10.rest N, |Bias79.rest N (modulus L) Y m|
def windowCost (N : ℕ) (L : Finset ℕ) (Y : ℝ) :=
  ∑ m ∈ A77N10.used N, |Bias79.rest N (modulus L) Y m|

theorem partition (N : ℕ) (L : Finset ℕ) (Y : ℝ) :
    outsideCost N L Y + windowCost N L Y = Bias79.hard N (modulus L) Y :=
  sum_sdiff (show A77N10.used N ⊆ R70A12.marked N from filter_subset _ _)

section Bias
open Kernel53 Scheme53 Ideal53 Ux17 Bias79
open private Article169.A77N10.sep_low from A77N10
open private Article169.Mixed79.outside from Mixed79
variable {s : Finset (Finset ℕ)} {D : Finset ℕ → ℝ}

private theorem mixed_tail (L : Finset ℕ) (Y : ℝ) (hn : threshold ≤ N) (hne : ∀ t ∈ s, 0 < t.card) (hs : ∀ t ∈ s, ∃ l, t ∈ eligible N l)
    (D : Finset ℕ → ℝ) (hu : ∀ t ∈ s, (modulus t:ℝ) * T04.width N ordinary (D t) ≤
      (N:ℝ)^(0.4999:ℝ)) (up : Finset ℕ → Bool) :
    (∑ t ∈ s, |Bias79.change N (modulus L) Y (up t) (D t) (modulus t)|) ≤ ∑ m ∈ A77N10.rest N, |Bias79.rest N (modulus L) Y m| := by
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
  have hsub : R.image F ⊆ A77N10.rest N := by
    intro m hm
    obtain ⟨⟨t,q⟩,hx,rfl⟩ := mem_image.mp hm
    obtain ⟨htq,hw⟩ := mem_filter.mp hx
    obtain ⟨ht,hq⟩ := mem_product.mp htq
    have hq' := (Nat.mem_divisors.mp hq).1
    obtain ⟨_,hte⟩ := hs t ht
    change Nat.lcm (modulus t) q ∈ _
    rw [(T02.coprime_of_dvd hte hq').lcm_eq_mul]
    refine mem_sdiff.mpr ⟨?_,Article169.A77N10.sep_low hte hq'⟩
    refine mem_filter.mpr ⟨?_,fun h ↦ Article169.Mixed79.outside hte (hne t ht)
      (dvd_trans (dvd_mul_right _ _) h)⟩
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨T02.modulus_mul_pos hte hq',Nat.le_floor ?_⟩,
      (T02.coprime_mul hte hq').symm⟩
    rw [Nat.cast_mul]
    have hqle := (T17.coeff_bounds (D := D t) hn ho (up t) hq).2 hw
    exact (mul_le_mul_of_nonneg_left hqle.le (Nat.cast_nonneg _)).trans (hu t ht)
  calc
    _ ≤ ∑ x ∈ s ×ˢ P, |w x * Bias79.rest N (modulus L) Y (F x)| := by
      rw [sum_product]
      refine sum_le_sum fun t ht => ?_
      unfold Bias79.change
      exact abs_sum_le_sum_abs _ _
    _ = ∑ x ∈ R, |w x * Bias79.rest N (modulus L) Y (F x)| := by
      symm
      refine sum_subset (filter_subset _ _) fun x h hx => ?_
      rw [show w x = 0 from not_ne_iff.mp (fun ne => hx (mem_filter.mpr ⟨h,ne⟩)),zero_mul,abs_zero]
    _ ≤ ∑ m ∈ R.image F, |Bias79.rest N (modulus L) Y m| := by
      rw [sum_image hinj]
      refine sum_le_sum fun x hx => ?_
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (T17.coeff_bounds (D := D x.1) hn ho (up x.1)
        (mem_product.mp (mem_filter.mp hx).1).2).1
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => abs_nonneg _

variable {B : ℝ}

private theorem mixed_base (L : Finset ℕ) (Y : ℝ) (hne : ∀ t ∈ s, 0 < t.card) (hs : ∀ t ∈ s, ∃ l, t ∈ eligible N l)
    (hu : ∀ t ∈ s, (modulus t:ℝ) ≤ (N:ℝ)^(0.4999:ℝ)) :
    (∑ t ∈ s, |Bias79.rest N (modulus L) Y (modulus t)|) ≤ ∑ m ∈ A77N10.rest N, |Bias79.rest N (modulus L) Y m| := by
  have hsub : s.image modulus ⊆ A77N10.rest N := by
    intro m hm
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hm
    obtain ⟨_,he⟩ := hs t ht
    refine mem_sdiff.mpr ⟨?_,by simpa only [mul_one] using Article169.A77N10.sep_low he (one_dvd _)⟩
    refine mem_filter.mpr ⟨?_,Article169.Mixed79.outside he (hne t ht)⟩
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨T02.modulus_pos he, Nat.le_floor ?_⟩,
      (mem_filter.mp he).2.symm⟩
    exact hu t ht
  have hi : Set.InjOn modulus ↑s := by
    refine V11.modulus_injOn ?_
    intro t ht p hp
    obtain ⟨_,he⟩ := hs t ht
    exact S06.prime (mem_filter.mp (mem_filter.mp he).1).1 hp
  calc
    _ = ∑ m ∈ s.image modulus, |Bias79.rest N (modulus L) Y m| := (sum_image hi).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => abs_nonneg _

/-- Bound the absolute corrections before summing, even for varying levels. -/
private theorem mixed_center (hM : Model N L Y) (hne : ∀ t ∈ s, 0 < t.card) (hs : ∀ t ∈ s, ∃ l, t ∈ eligible N l)
    (hu : ∀ t ∈ s, (modulus t:ℝ) ≤ (N:ℝ)^(0.4999:ℝ))
    (up : Finset ℕ → Bool) (hB : 0 ≤ B) (hb : ∀ t ∈ s, |T04.beta (up t) N ordinary (D t)| ≤ B) :
    (∑ t ∈ s, |Ux17.center (up t) N (modulus t) ordinary (D t) -
      price (up t) N (modulus t) ordinary (D t) (T09.X N)|) ≤
      B * ∑ m ∈ A77N10.rest N, |Bias79.rest N (modulus L) Y m| := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (mixed_base L Y hne hs hu) hB)
  rw [mul_sum]
  refine sum_le_sum fun t ht => ?_
  rw [Ux17.center, T04.center, add_sub_cancel_left, abs_mul]
  obtain ⟨_,he⟩ := hs t ht
  rw [zero_base hM (T02.eligible_separated he)]
  exact mul_le_mul_of_nonneg_right (hb t ht) (abs_nonneg _)

/-- The tail and the base give a single absolute error estimate for the ideal prices. -/
private theorem mixed_abs_sum (hn : threshold ≤ N) (he : Even N) (hM : Model N L Y)
    (hw : ∀ t ∈ s, (modulus t:ℝ) * T04.width N ordinary (D t) ≤ (N:ℝ)^(0.4999:ℝ)) (hne : ∀ t ∈ s, 0 < t.card) (hs : ∀ t ∈ s, ∃ l, t ∈ eligible N l)
    (hu : ∀ t ∈ s, (modulus t:ℝ) ≤ (N:ℝ)^(0.4999:ℝ))
    (up : Finset ℕ → Bool) (hB : 0 ≤ B) (hb : ∀ t ∈ s, |T04.beta (up t) N ordinary (D t)| ≤ B) :
    (∑ t ∈ s, |test (up t) N (modulus t) ordinary (D t) (realAP N) -
      price (up t) N (modulus t) ordinary (D t) (T09.X N)|) ≤
      (1 + B) * (∑ m ∈ A77N10.rest N, |Bias79.rest N (modulus L) Y m|) +
        0.00000169 * H N := by
  let K := 1/10^8 * (T09.X N * Q11.density (small N ordinary))
  have hK : 0 ≤ K := mul_nonneg (by norm_num)
    (mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le)
  have hx : (∑ t ∈ s, K * (1 / (modulus t).totient)) ≤ 0.00000169 * H N := by
    rw [← mul_sum]
    refine (mul_le_mul_of_nonneg_left (Marks79.sum hn hs) hK).trans ?_
    unfold K
    linarith only [Bias79.upper hn he]
  rw [add_mul,one_mul]
  refine le_trans ?_ (add_le_add (add_le_add (mixed_tail L Y hn hne hs D hw up)
    (mixed_center hM hne hs hu up hB hb)) hx)
  rw [← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun t ht ↦ ?_
  obtain ⟨_,hte⟩ := hs t ht
  rw [add_right_comm]
  exact (abs_sub_le _ (Ux17.center (up t) N (modulus t) ordinary (D t)) _).trans
    (add_le_add (estimate hn he hM (T02.eligible_separated hte) _ _) le_rfl)


end Bias

open A78N06 (oneErr)
open private Article169.B76N06.support Article169.B76N06.fits from B76N06
open private Article169.A77N06.doubles Article169.A77N06.triples
  Article169.A77N06.separate Article169.A77N06.support_dynamic from A77N06
open private Article169.BG17.fits from Route57.G17
open private Article169.BQ12.fits from Route60.Q12
open private Article169.R64A09.support from R64A09
open private Article169.BE15.level_lt from Route56.E15

private theorem top_corrected (hn : threshold ≤ N) (he : Even N) (hM : Bias79.Model N L Y) :
    highLoss N ≤ 1.00000000000001 * outsideCost N L Y + 0.00000169 * H N := by
  unfold highLoss
  have ok : ∀ t ∈ Article169.A77N06.doubles N, t.card = 2 ∧ (∃ k, t ∈ Scheme53.eligible N k) ∧
      (modulus t:ℝ) * Kernel53.level N ordinary (BE07.radius N t) ≤ (N:ℝ)^(0.499899:ℝ) := by
    intro t ht
    rcases mem_union.mp ht with h|h
    · obtain ⟨⟨i,j⟩,hz,ht'⟩ := mem_biUnion.mp h
      obtain ⟨hi,hj⟩ := mem_product.mp hz
      have hs := (Article169.B76N06.support hn hi hj ht').1
      exact ⟨(mem_powersetCard.mp hs).2,Article169.B76N06.fits hn hs,Article169.A77N06.support_dynamic hn hi hj ht'⟩
    · exact ⟨(mem_powersetCard.mp h).2,BD08.fits_some hn h,BE07.support hn h⟩
  have ok2 : ∀ t ∈ Article169.A77N06.doubles N ∪ BQ12.pairs N, t.card = 2 ∧ (∃ k, t ∈ Scheme53.eligible N k) ∧
      (modulus t:ℝ) * Kernel53.level N ordinary (BE07.radius N t) ≤ (N:ℝ)^(0.499899:ℝ) := by
    intro t ht
    rcases mem_union.mp ht with h|h
    · exact ok t h
    · exact ⟨(mem_powersetCard.mp h).2,Article169.BQ12.fits hn h,Article169.R64A09.support hn h⟩
  have hd : Disjoint (Article169.A77N06.doubles N ∪ BQ12.pairs N) (Article169.A77N06.triples N) := by
    refine disjoint_left.mpr fun t ht hu ↦ ?_
    exact (by decide : (2:ℕ) ≠ 3) ((ok2 t ht).1.symm.trans (mem_powersetCard.mp hu).2)

  let U := (Article169.A77N06.doubles N ∪ BQ12.pairs N) ∪ Article169.A77N06.triples N
  let A := (G19.late N).image fun q ↦ ({q} : Finset ℕ)
  have ha : Disjoint A U := by
    refine disjoint_left.mpr fun t h h' ↦ ?_
    obtain ⟨q,_,rfl⟩ := mem_image.mp h
    rcases mem_union.mp h' with h|h
    · have := (ok2 _ h).1
      simp at this
    · have := (mem_powersetCard.mp h).2
      simp at this
  have info (t : Finset ℕ) (ht : t ∈ A ∪ U) :
      0 < t.card ∧ (∃ l, t ∈ Scheme53.eligible N l) ∧
      (modulus t:ℝ) * Kernel53.level N ordinary (BE07.radius N t) ≤ (N:ℝ)^(0.499899:ℝ) := by
    rcases mem_union.mp ht with h|h
    · obtain ⟨q,hq,rfl⟩ := mem_image.mp h
      refine ⟨by simp, ⟨[Tables.level N q], (BL03.singleton_mem hn (Article169.BE15.level_lt hn hq)).mpr
        (mem_filter.mpr ⟨hq,rfl⟩)⟩, ?_⟩
      simpa only [BE07.radius,modulus,prod_singleton,BL18.radius] using BD19.admissible hn q hq
    rcases mem_union.mp h with h|h
    · exact ⟨by rw [(ok2 t h).1]; decide,(ok2 t h).2⟩
    · obtain ⟨l,_,hl⟩ := Article169.BG17.fits hn h
      exact ⟨by rw [(mem_powersetCard.mp h).2]; decide,⟨l,hl⟩,BG17.support hn h⟩
  have hu (t : Finset ℕ) (ht : t ∈ A ∪ U) : (modulus t:ℝ) ≤ (N:ℝ)^(0.4999:ℝ) := by
    have hN : (1:ℝ) ≤ N := by exact_mod_cast (show 1 < N from above hn).le
    have hl : 1 ≤ Kernel53.level N ordinary (BE07.radius N t) :=
      (one_le_rpow hN (by norm_num [ordinary] : 0 ≤ ordinary)).trans (le_max_left _ _)
    exact (le_mul_of_one_le_right (Nat.cast_nonneg _) hl).trans
      ((info t ht).2.2.trans (rpow_le_rpow_of_exponent_le hN (by norm_num)))
  have hb (t : Finset ℕ) (_ : t ∈ A ∪ U) :
      |T04.beta true N ordinary (BE07.radius N t)| ≤ 0.00000000000001 := by
    have hv := (T10.density_le hn he (le_refl ordinary)).trans
      (one_div_le_one_div_of_le (by positivity : (0:ℝ) < 10^16)
        (pow_le_pow_right₀ (by norm_num) (by decide : 16 ≤ 10001)))
    exact (Ux06.beta_density hn (by norm_num [ordinary] : 0 < ordinary) _ _).trans
      ((mul_le_mul_of_nonneg_left hv (by norm_num : (0:ℝ) ≤ 2.9)).trans (by norm_num))
  have h := mixed_abs_sum (s := A ∪ U) (D := BE07.radius N) hn he hM
    (fun t ht ↦ Ux17.width_le hn (info t ht).2.2)
    (fun t ht ↦ (info t ht).1) (fun t ht ↦ (info t ht).2.1) hu
    (fun _ ↦ true) (by norm_num) hb
  rw [sum_union ha] at h
  unfold U A at h
  rw [sum_union hd, sum_union (Article169.A77N06.separate N),
    sum_image (by intro a _ b _ hab; simpa using hab)] at h
  refine le_trans ?_ (h.trans_eq ?_)
  · refine add_le_add (sum_le_sum fun q _ ↦ ?_) le_rfl
    rw [show BE07.radius N {q} = BL18.radius N q by simp [BE07.radius,BL18.radius,modulus],
      show modulus {q} = q by simp [modulus]]
    exact le_rfl
  · unfold outsideCost
    ring

section Extended
open private Article169.B81N10.two Article169.B81N10.both Article169.B81N10.disj
    Article169.B81N10.subset Article169.B81N10.extra Article169.B81N10.grid from B81N10
open Duo55 Kernel53 Scheme53 Ideal53 Ux17
/-- Correct also the six pairs in the level-eight and level-nine grid.
The support is disjoint from the original lower pairs. -/
private theorem extended_corrected (hn : threshold ≤ N) (he : Even N)
    (hM : Bias79.Model N L Y) :
    singleErr N + ((pairErr N + extraErr N) + tripleErr N) ≤
      1.00000000000001 * outsideCost N L Y + 0.00000169 * H N := by
  let T := (Duo55.early N).powersetCard 3
  let U := Article169.B81N10.both N ∪ T
  let A := (G19.late N).image fun q ↦ ({q} : Finset ℕ)
  let D := fun t : Finset ℕ ↦ if t.card = 1 then R70A12.wide N (modulus t) else BE07.radius N t
  let up := fun t : Finset ℕ ↦ decide (t.card ≠ 2)
  have hd : Disjoint (Article169.B81N10.both N) T := disjoint_left.mpr fun _ hp ht ↦ by
    have h := Article169.B81N10.two hp
    have h' := (mem_powersetCard.mp ht).2
    omega
  have info (t : Finset ℕ) (ht : t ∈ U) :
      0 < t.card ∧ (∃ l, t ∈ eligible N l) ∧
      (modulus t:ℝ) * Kernel53.level N ordinary (BE07.radius N t) ≤ (N:ℝ)^(0.499899:ℝ) := by
    rcases mem_union.mp ht with h|h
    · refine ⟨by rw [Article169.B81N10.two h]; decide,?_⟩
      rcases mem_union.mp h with h|h
      · rcases mem_union.mp h with h|h
        · exact ⟨BD08.fits_some hn h, BE07.support hn h⟩
        obtain ⟨i,hi,hi'⟩ := mem_biUnion.mp h
        have hu : i < 16 := (mem_Ico.mp hi).2.trans (by decide)
        exact ⟨⟨[0,i], BM06.eligible hn hu hi'⟩, BM15.support hn hu hi'⟩
      obtain ⟨⟨i,j⟩,hz,ht⟩ := mem_biUnion.mp h
      obtain ⟨hi,hj⟩ := mem_product.mp (Article169.B81N10.subset hz)
      exact ⟨Article169.B76N06.fits hn (Article169.B76N06.support hn hi hj ht).1,
        Article169.A77N06.support_dynamic hn hi hj ht⟩
    · obtain ⟨l,_,hl⟩ := Article169.BG17.fits hn h
      exact ⟨by rw [(mem_powersetCard.mp h).2]; decide, ⟨l,hl⟩, BG17.support hn h⟩
  have nd (t : Finset ℕ) (ht : t ∈ U) : t.card ≠ 1 := by
    rcases mem_union.mp ht with h|h
    · rw [Article169.B81N10.two h]; decide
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
    have hl : 1 ≤ Kernel53.level N ordinary (BE07.radius N t) :=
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
  have h := mixed_abs_sum (s := A ∪ U) (D := D) hn he hM (fun t ht ↦ (allInfo t ht).2.2.1)
    (fun t ht ↦ (allInfo t ht).1) (fun t ht ↦ (allInfo t ht).2.1)
    (fun t ht ↦ (allInfo t ht).2.2.2) up (by norm_num) hb
  rw [sum_union ha] at h
  unfold U A at h
  rw [sum_union hd, sum_image (by intro a _ b _ hab; simpa using hab)] at h
  rw [pairErr,extraErr,← sum_union (Article169.B81N10.disj N)]
  change singleErr N + ((∑ t ∈ Article169.B81N10.both N, BG08.loss N (BE07.radius N) t) + tripleErr N) ≤ _
  refine le_trans ?_ (h.trans_eq ?_)
  · refine add_le_add (sum_le_sum fun q _ ↦ ?_)
      (add_le_add (sum_le_sum fun t ht ↦ ?_) (sum_le_sum fun t ht ↦ ?_))
    · rw [show up {q} = true by simp [up],show D {q} = R70A12.wide N q by simp [D,modulus],
        show modulus {q} = q by simp [modulus]]
      exact le_rfl
    · rw [show up t = false by simp [up,Article169.B81N10.two ht],
        show D t = BE07.radius N t by simp [D,Article169.B81N10.two ht]]
      exact le_rfl
    · rw [show up t = true by simp [up,(mem_powersetCard.mp ht).2],
        show D t = BE07.radius N t by simp [D,(mem_powersetCard.mp ht).2]]
      exact le_rfl
  · unfold outsideCost
    ring

end Extended
section Window
open GoldbachBelowTwo.Sieve Kernel53
open B76N10 (window major)
open A77N10 (used)
open private Article169.A77N10.facts Article169.A77N10.in_used Article169.A77N10.support
  Article169.A77N10.progression Article169.A77N10.chargeAt Article169.A77N10.integral from A77N10


open private Article169.A85N06.weight from A85N06
private theorem window_corrected (hn : threshold ≤ N) (he : Even N)
    (hM : Bias79.Model N L Y) :
    (∑ d ∈ window N, excess N (R70A12.wide N) d) ≤
    1.00000000000001 * windowCost N L Y + 0.00000013 * H N := by
  let S := window N
  let D := R70A12.wide N
  have hw : S ⊆ window N := Subset.refl _
  have hc : 0 < ordinary := by norm_num [ordinary]
  have hB : (0:ℝ) ≤ 0.00000000000001 := by norm_num
  have hβ : ∀ d ∈ S, |T04.beta true N ordinary (D d)| ≤ 0.00000000000001 := by
    · intro q _
      unfold D
      refine (BL04.beta_small hn he le_rfl _).trans ?_
      have hpow : (10:ℝ)^16 ≤ 10^10001 := pow_le_pow_right₀ (by norm_num) (by decide)
      exact (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hpow).trans (by norm_num)
  have hf : ∀ d ∈ S, 0 < d ∧ d.Coprime N ∧ Ideal53.separated N d ordinary := by
    · intro q hq
      obtain ⟨hp,hc,hl,_⟩ := Article169.A77N10.facts hq
      exact ⟨hp.pos,hc,V04.coprime_small hp ((by norm_num [ordinary] : ordinary ≤ 0.2945).trans hl)⟩
  have hs : ∀ d ∈ S, (d:ℝ) * T04.width N ordinary (D d) ≤ (N:ℝ)^(0.4999:ℝ) :=
    fun _ hq ↦ Article169.A77N10.support hn hq

  let P := (modulus (small N ordinary)).divisors
  let w (x : ℕ × ℕ) := Kernel53.coeff true N ordinary (D x.1) x.2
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
    have hpc : (modulus (small N ordinary)).Coprime N :=
      (Sift.coprime (mem_powerset.mpr (Subset.refl _))).symm
    have hqc := Nat.Coprime.of_dvd_left (Nat.mem_divisors.mp hq).1 hpc
    change Nat.lcm d q ∈ _
    rw [(cop ht hq).lcm_eq_mul]
    apply Article169.A77N10.in_used (hw ht) (dvd_mul_right _ _)
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hd (Nat.pos_of_mem_divisors hq),
      Nat.le_floor ?_⟩,hdn.mul_left hqc⟩
    rw [Nat.cast_mul]
    have hu := (T17.coeff_bounds (D := D d) hn hc true hq).2 hwc
    exact (mul_le_mul_of_nonneg_left hu.le (Nat.cast_nonneg _)).trans (hs d ht)
  have ht : (∑ d ∈ S, |Bias79.change N (modulus L) Y true (D d) d|) ≤
      windowCost N L Y := by
    calc
      _ ≤ ∑ x ∈ S ×ˢ P, |w x * Bias79.rest N (modulus L) Y (F x)| := by
        rw [sum_product]
        refine sum_le_sum fun d hd => ?_
        unfold Bias79.change
        exact abs_sum_le_sum_abs _ _
      _ = ∑ x ∈ R, |w x * Bias79.rest N (modulus L) Y (F x)| := by
        symm
        refine sum_subset (filter_subset _ _) fun x h hx => ?_
        rw [show w x = 0 from not_ne_iff.mp (fun ne => hx (mem_filter.mpr ⟨h,ne⟩)),zero_mul,abs_zero]
      _ ≤ ∑ m ∈ R.image F, |Bias79.rest N (modulus L) Y m| := by
        rw [sum_image hi]
        refine sum_le_sum fun x hx => ?_
        rw [abs_mul]
        exact mul_le_of_le_one_left (abs_nonneg _) (T17.coeff_bounds (D := D x.1) hn hc true
          (mem_product.mp (mem_filter.mp hx).1).2).1
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => abs_nonneg _
  have hs' : S ⊆ used N := by
    intro d hd
    have hN : (1:ℝ) ≤ N := by exact_mod_cast (show 1 < N from above hn).le
    apply Article169.A77N10.in_used (hw hd) (dvd_refl _)
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨(hf d hd).1,Nat.le_floor ?_⟩,(hf d hd).2.1⟩
    have h := (Article169.A77N10.facts (hw hd)).2.2.2
    rw [V04.size, div_lt_iff₀ (log_pos (show (1:ℝ) < N by exact_mod_cast (show 1 < N from above hn))),
      ← log_rpow (zero_lt_one.trans_le hN)] at h
    exact ((log_lt_log_iff (by exact_mod_cast (hf d hd).1)
      (rpow_pos_of_pos (zero_lt_one.trans_le hN) _)).mp h).le.trans
        (rpow_le_rpow_of_exponent_le hN (by norm_num))
  have hj : (∑ d ∈ S, |Ux17.E N d|) ≤ windowCost N L Y := by
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs' (fun _ _ _ ↦ abs_nonneg _))
    exact sum_le_sum fun d hd ↦ le_of_eq (by rw [Bias79.zero_base hM (hf d hd).2.2])
  let K := 1/10^8 * (T09.X N * Q11.density (small N ordinary))
  have hK : 0 ≤ K := mul_nonneg (by norm_num)
    (mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le)
  have hx : (∑ d ∈ S, K * (1 / d.totient)) ≤ 0.00000013 * H N := by
    rw [← mul_sum]
    refine (mul_le_mul_of_nonneg_left (Article169.A85N06.weight hn) hK).trans ?_
    unfold K
    linarith only [Bias79.upper hn he]
  refine le_trans ?_ ((add_le_add (add_le_add ht hx) (mul_le_mul_of_nonneg_left hj hB)).trans
    (le_of_eq (by ring)))
  rw [mul_sum,← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun d hd ↦ ?_
  refine (abs_sub_le _ (Ux17.center true N d ordinary (D d)) _).trans
    (add_le_add (Bias79.estimate hn he hM (hf d hd).2.2 _ _) ?_)
  rw [Ux17.center,T04.center,add_sub_cancel_left,abs_mul]
  exact mul_le_mul_of_nonneg_right (hβ d hd) (abs_nonneg _)



private theorem empty_corrected (hn : threshold ≤ N) (he : Even N)
    (hM : Bias79.Model N L Y) :
    A85N08.emptyCost N ≤ 32.63069524345 * H N +
      12.46922720963 * (1.00000000000001 * windowCost N L Y + 0.00000013 * H N) := by
  have hm : major N ≤ H N * (∑ q ∈ window N, Article169.A77N10.chargeAt N q) +
      0.07485 * (1.00000000000001 * windowCost N L Y + 0.00000013 * H N) := by
    have h := window_corrected hn he hM
    refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 0.07485)))
    rw [mul_sum,mul_sum,← sum_add_distrib]
    exact sum_le_sum fun _ hq => Article169.A77N10.progression hn he hq
  have hw : 0 ≤ windowCost N L Y := sum_nonneg fun _ _ ↦ abs_nonneg _
  have hh := B76N10.balance N
  rw [sum_congr rfl (fun p hp ↦ A76N10.empty_price (N := N) (p := p) hp),
    sum_const,nsmul_eq_mul,mul_comm] at hh
  unfold A85N08.emptyCost
  linarith only [hh,hw,hm,P13.hpos (above hn),
    mul_le_mul_of_nonneg_right (Article169.A77N10.integral hn) (P13.hpos (above hn)).le]

end Window

def mixed (N : ℕ) := singleErr N + ((pairErr N + extraErr N) + tripleErr N)
def peak (N : ℕ) := max (highLoss N) (mixed N)
def windowOver (N : ℕ) := max 0 (A85N08.emptyCost N - 32.63069524345 * H N)

/-- This bound prices high and mixed errors on the complement of the
empty window. In particular the exceptional conductor is not charged
twice when its multiples meet both parts of the support. -/
theorem disjoint_corrected (hn : threshold ≤ N) (he : Even N)
    (hM : Bias79.Model N L Y) :
    peak N + windowOver N / 12.46922720963 ≤
    1.00000000000001 * Bias79.hard N (modulus L) Y + 0.00000182 * H N := by
  have hp : peak N ≤ 1.00000000000001 * outsideCost N L Y + 0.00000169 * H N :=
    max_le (top_corrected hn he hM) (extended_corrected hn he hM)
  have hw : 0 ≤ windowCost N L Y := sum_nonneg fun _ _ ↦ abs_nonneg _
  have ho : windowOver N / 12.46922720963 ≤
      1.00000000000001 * windowCost N L Y + 0.00000013 * H N := by
    apply (div_le_iff₀ (by norm_num : (0:ℝ) < 12.46922720963)).mpr
    exact max_le (by linarith only [hw,P13.hpos (above hn)])
      (by linarith only [empty_corrected hn he hM])
  linarith only [hp,ho,partition N L Y]

open private Article169.A78N06.pool from A78N06

theorem disjoint_plain (hn : threshold ≤ N) (he : Even N) :
    peak N + windowOver N / 12.46922720963 ≤ 1.00000000000001 * R70A12.markedErr N := by
  have hp : peak N ≤ 1.00000000000001 * A77N10.restErr N :=
    max_le (Article169.A78N06.pool hn he) (B81N10.joint_error hn he)
  have ho : windowOver N / 12.46922720963 ≤ A77N10.windowErr N := by
    apply (div_le_iff₀ (by norm_num : (0:ℝ) < 12.46922720963)).mpr
    unfold windowOver A85N08.emptyCost
    exact max_le (by linarith only [A77N10.window_nonneg N])
      (by linarith only [A77N10.empty_local hn he])
  linarith only [hp,ho,A77N10.partition N,A77N10.window_nonneg N]

/-- Retain the higher coefficient only outside the window. -/
def load (N : ℕ) := 16.1462942 * peak N + windowOver N

private theorem regular (hn : threshold ≤ N) (he : Even N)
    (ht : totalErr N ≤ 0.000186005 * H N) :
    load N ≤ 0.003032119 * H N := by
  have ho : 0 ≤ windowOver N := le_max_left _ _
  unfold load
  have hg := disjoint_plain hn he
  rw [← le_sub_iff_add_le',div_le_iff₀ (by norm_num : (0:ℝ) < 12.46922720963)] at hg
  linarith only [hg,ho,ht,R70A12.marked_le N,P13.hpos (above hn)]

private theorem corrected (hn : threshold ≤ N) (he : Even N)
    (hM : Bias79.Model N L Y) (hb : Bias79.error N (modulus L) Y ≤ 0.000186 * H N) :
    load N ≤ 0.003032119 * H N := by
  have hp : peak N ≤ 1.00000000000001 * outsideCost N L Y + 0.00000169 * H N :=
    max_le (top_corrected hn he hM) (extended_corrected hn he hM)
  have hw : 0 ≤ windowCost N L Y := sum_nonneg fun _ _ ↦ abs_nonneg _
  have ht : Bias79.hard N (modulus L) Y ≤ Bias79.error N (modulus L) Y :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ abs_nonneg _
  unfold load
  have hg := disjoint_corrected hn he hM
  rw [← le_sub_iff_add_le',div_le_iff₀ (by norm_num : (0:ℝ) < 12.46922720963)] at hg
  linarith only [hg,hp,hw,ht,hb,partition N L Y,P13.hpos (above hn)]

theorem load_bound (hn : threshold ≤ N) (he : Even N) :
    load N ≤ 0.003032119 * H N := by
  by_cases h : ∃ p z, Page81.Candidate N p z
  · obtain ⟨p,z,hc⟩ := h
    obtain ⟨Y,hy,hb⟩ := Floor82.corrected hn he hc
    have hd := (A80N05.active_real he (mem_filter.mp (mem_filter.mp hc.1).1).1
      (mem_filter.mp hc.1).2).1
    have hx : 10^20 ≤ p.1 := le_trans (by norm_num : (10:ℕ)^20 ≤ 10^100) (Page81.large hn hc)
    by_cases hs : p.1.primeFactors ⊆ small N ordinary
    · have hq : modulus p.1.primeFactors = p.1 := Nat.prod_primeFactors_of_squarefree hd
      have hM : Bias79.Model N p.1.primeFactors Y := ⟨hs,by rwa [hq],hy⟩
      exact corrected hn he hM (by rwa [hq])
    apply regular hn he
    linarith only [hb,Conductor79.outside hn he hs Y,P13.hpos (above hn)]
  apply regular hn he
  linarith only [Floor82.plain_error hn he (.inl ⟨h,rfl⟩),P13.hpos (above hn)]

#print axioms disjoint_corrected
#print axioms load_bound

open A85N08 (fees late unusedEmpty unusedBands emptyCost earlySaving benefit
  reserve book delta)
open A80N06.Reserve (payment)
open A85N06 (tightCredit rebate)

/-- Rebate due to pricing the individual test families and keeping the actual
empty-row cost whenever it is cheaper than its main term. -/
def discount (N : ℕ) :=
    5.0519545 * (peak N - highLoss N) + 11.0943397 * (peak N - mixed N) +
    2.3773586 * singleErr N + 3.1698113 * pairErr N + 11.0943397 * extraErr N +
    max 0 (32.63069524345 * H N - emptyCost N)

theorem discount_nn (N : ℕ) : 0 ≤ discount N := by
  have hs : 0 ≤ singleErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  have hp : 0 ≤ pairErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  have hx : 0 ≤ extraErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  have ht : highLoss N ≤ peak N := le_max_left _ _
  have hm : mixed N ≤ peak N := le_max_right _ _
  unfold discount
  linarith only [hs,hp,hx,ht,hm,le_max_left (0:ℝ) (32.63069524345 * H N - emptyCost N)]

/-- Both original uncorrected discrepancy terms cancel identically. -/
theorem cancel (N : ℕ) :
    fees N - late N - unusedEmpty N + discount N + rebate N + tightCredit N +
      A80N06.cellCredit N + A78N06.rankSaving N = load N := by
  unfold fees late unusedEmpty A78N06.upperSaving A79N06.rowCredit A78N06.room
    rebate tightCredit discount load windowOver mixed
  rcases le_total (emptyCost N) (32.63069524345 * H N) with h|h
  · rw [max_eq_right (sub_nonneg.mpr h),max_eq_left (sub_nonpos.mpr h)]
    ring
  rw [max_eq_left (sub_nonpos.mpr h),max_eq_right (sub_nonneg.mpr h)]
  ring

theorem fees_paid (hn : threshold ≤ N) (he : Even N) :
    fees N - late N - unusedEmpty N + discount N + rebate N + tightCredit N +
      A80N06.cellCredit N + A78N06.rankSaving N ≤ 0.003032119 * H N := by
  rw [cancel]
  exact load_bound hn he

/-- All entries of this bill are counts or tariffs, not discrepancy bounds. -/
def counts (N : ℕ) :=
  reserve N + payment N + book N - A78N06.rankSaving N -
    earlySaving N - benefit N - 18 * A79N10.shortCount N

def returns (N : ℕ) :=
  discount N + rebate N + tightCredit N + A80N06.cellCredit N +
    max 0 (delta N) + unusedBands N + 12.6792452 * A78N17.plus00 N +
    3.899034 * A78N06.tripleSlack N +
    5.6103996 * (Next75A17.cap N - Base58.triples N + pureErr N) + 1.5849061 * pureErr N

theorem returns_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ returns N := by
  have hp : 0 ≤ pureErr N := (le_max_left _ _).trans (Next75A17.pure_bounds hn he).1
  have hb : 0 ≤ unusedBands N := (le_max_left _ _).trans (A85N08.bands_floor hn he)
  have hu := (le_max_right _ _).trans (Next75A17.pure_bounds hn he).1
  unfold returns
  linarith only [discount_nn N,A85N06.rebate_nonneg hn he,A85N06.tightCredit_nonneg N,
    A80N06.cellCredit_nonneg N, le_max_left (0:ℝ) (delta N),hb,A78N17.plus_nonneg N,
    A78N06.tripleSlack_nonneg hn he,hu,hp]

theorem marked_identity (N : ℕ) :
    Close85.marked N + returns N = counts N + load N := by
  unfold Close85.marked A85N08.hold returns counts
  linarith only [cancel N]

theorem marked_bound (hn : threshold ≤ N) (he : Even N) :
    Close85.marked N + returns N ≤ counts N + 0.003032119 * H N := by
  rw [marked_identity]
  exact add_le_add le_rfl (load_bound hn he)

#print axioms fees_paid
#print axioms returns_nn
#print axioms marked_bound

section Four
open Angle Pricing BQ16
open private Article169.A79N10.coupon Article169.A79N10.price from A79N10
open private Article169.A76N10.envelope from A76N10
open private Article169.BG12.words Article169.BG12.mem_words from Route57.G12
open private Article169.BP12.envelope from Route59.P12
open private Article169.V20.single_table Article169.V20.empty_table from Article169.V20
open private Article169.B76N06.unitsDue from B76N06
open private Article169.A80N06.Early.ticket from A80N06
variable {p : ℕ}

/-- Four simultaneous mixed rates in units of one ten-millionth. -/
private def award (s : List ℕ) : ℕ :=
  s.count 0 * (18370622 * s.count 4 + 11190000 * s.count 5 +
    10251573 * s.count 6 + 12700000 * s.count 7)

private def verify (s : List ℕ) : Bool :=
  if award s = 0 then true else
    decide (max (Article169.A76N10.envelope s) 0 + (award s:ℤ) ≤
      (Article169.B76N06.unitsDue (s.map BG12.bin):ℤ) + (Article169.A79N10.coupon s:ℤ))

set_option maxHeartbeats 700000000 in
private theorem table : ∀ n : Fin 5,
    (Article169.BG12.words 16 n.val).all verify = true := by decide +kernel

def weight (N p : ℕ) : ℝ := (award (V20.low N (N-p)) : ℝ) / 10^7

theorem earn (hp : p ∈ A79N10.rows N) :
    weight N p ≤ B76N06.due N p +
      Article169.A80N06.Early.ticket (V20.low N (N-p)) - U20.residual N (N-p) := by
  let s := V20.low N (N-p)
  by_cases hz : award s = 0
  · have ez : weight N p = 0 := by change (award s:ℝ) / 10^7 = 0; rw [hz]; norm_num
    rw [ez]
    exact sub_nonneg.mpr (Article169.A79N10.price hp)
  obtain ⟨hm,_⟩ := mem_filter.mp hp
  obtain ⟨hl,hk⟩ := mem_filter.mp (mem_sdiff.mp hm).1
  have hs : s.Pairwise (· ≤ ·) :=
    (List.pairwise_insertionSort (· ≤ ·) _).sublist List.filter_sublist
  have hb : ∀ i ∈ s, i < 16 := fun _ hi ↦ of_decide_eq_true (List.mem_filter.mp hi).2
  have hlen : s.length < 5 := (List.length_filter_le _ _).trans_lt
    ((X08.budget hl).1.trans_lt (mem_Ico.mp hk).2)
  have h := List.all_eq_true.mp (table ⟨s.length,hlen⟩) s
    (Article169.BG12.mem_words (by decide : 16 ≤ 25) hs rfl hb)
  simp only [verify,ite_eq_right hz,decide_eq_true_eq] at h
  have hu : units s ≤ Article169.A76N10.envelope s := by
    have hw := Article169.BP12.envelope hs hb
    generalize s = t at hb hw ⊢
    match t with
    | [] => exact Article169.V20.empty_table.le
    | [i] => exact (Article169.V20.single_table i (hb i (by simp))).le
    | _::_::_ => exact hw
  have hv := (Int.cast_le (R := ℝ)).mpr h
  have hw := (Int.cast_le (R := ℝ)).mpr hu
  push_cast at hv hw
  have hpay : 0 ≤ pay (charge N) (N-p) := sum_nonneg fun i _ ↦ charge_nonneg N i _
  rw [U20.residual,W,ite_eq_left (mem_filter.mp hl).2.1,V20.units_low]
  change (award s:ℝ)/10^7 ≤
    (Article169.B76N06.unitsDue (s.map BG12.bin):ℝ)/10^7 +
      (Article169.A79N10.coupon s:ℝ)/10^7 - max ((units s:ℝ)/10^7 - pay (charge N) (N-p)) 0
  rw [le_sub_comm]
  exact max_le (by linarith only [hv,hw,hpay,le_max_left (Article169.A76N10.envelope s:ℝ) 0])
    (by linarith only [hv,le_max_right (Article169.A76N10.envelope s:ℝ) 0])

theorem earned (N : ℕ) :
    (∑ p ∈ A79N10.rows N, weight N p) ≤ A85N08.change N :=
  sum_le_sum fun _ hp ↦ earn hp

#print axioms earned

open private Article169.A78N06.block_cross Article169.A78N06.fee_nonneg from A78N06
open private Article169.Next75A17.base Article169.Next75A17.base_id
  Article169.Next75A17.fee from Next75A17
open private Article169.A77N17.new04 Article169.A77N17.new05
  Article169.A77N17.new06 Article169.A77N17.new07 from A77N17
open private Article169.A85N08.short_zero from A85N08

def four (N : ℕ) := ∑ p ∈ V20.survivors N, weight N p

theorem four_eq (N : ℕ) :
    four N = 1.8370622 * cross N 0 4 + 1.119 * cross N 0 5 +
      1.0251573 * cross N 0 6 + 1.27 * cross N 0 7 := by
  unfold four cross
  simp only [mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun p hp ↦ ?_
  simp only [countAt,BN01.band_card hp (by decide : 0 < 16),
    BN01.band_card hp (by decide : 4 < 16),BN01.band_card hp (by decide : 5 < 16),
    BN01.band_card hp (by decide : 6 < 16),BN01.band_card hp (by decide : 7 < 16)]
  unfold weight award
  push_cast
  ring

theorem four_lower (hn : threshold ≤ N) (he : Even N) :
    0.673560192850667571 * H N ≤ four N + 1.8370622 * pairErr N := by
  have hf : (∑ k ∈ ({14,15,16,17} : Finset ℕ), Article169.Next75A17.fee N k)
      ≤ pairErr N := by
    unfold Article169.Next75A17.fee pairErr
    rw [sum_fiberwise_eq_sum_filter]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ abs_nonneg _
  norm_num [sum_insert] at hf
  rw [four_eq,← Article169.A78N06.block_cross (by decide : 4 ∈ Ico 3 12),
    ← Article169.A78N06.block_cross (by decide : 5 ∈ Ico 3 12),
    ← Article169.A78N06.block_cross (by decide : 6 ∈ Ico 3 12),
    ← Article169.A78N06.block_cross (by decide : 7 ∈ Ico 3 12)]
  have hp := P13.hpos (above hn)
  linarith only [Article169.A77N17.new04 hn he,Article169.A77N17.new05 hn he,
    Article169.A77N17.new06 hn he,Article169.A77N17.new07 hn he,hf,
    Article169.A78N06.fee_nonneg N 15,Article169.A78N06.fee_nonneg N 16,
    Article169.A78N06.fee_nonneg N 17,Article169.Next75A17.base_id N,
    R71A08.base_tight hn he,hp,div_nonneg hp.le (log_natCast_nonneg N)]

def unusedTicket (N p : ℕ) :=
  Article169.A80N06.Early.ticket (V20.low N (N-p))

/-- The only remaining liability for the four weights is on rows
outside the low ranks whose weight exceeds their unused coupon. -/
def spill (N : ℕ) := ∑ p ∈ A85N08.unclaimed N, max 0 (weight N p - unusedTicket N p)

theorem cover (hn : threshold ≤ N) :
    four N ≤ A85N08.change N + A85N08.unredeemed N + spill N := by
  have hs : A79N10.rows N ⊆ V20.survivors N := (A79N10.rows_sub hn).trans sdiff_subset
  have hu : A85N08.unclaimed N ⊆ V20.survivors N \ A79N10.rows N := by
    intro p hp
    exact mem_sdiff.mpr ⟨(mem_sdiff.mp hp).1,fun h ↦ (mem_sdiff.mp hp).2 (mem_union_left _ h)⟩
  have hz : ∑ p ∈ A85N08.unclaimed N, weight N p =
      ∑ p ∈ V20.survivors N \ A79N10.rows N, weight N p := by
    refine sum_subset hu fun p hp hq ↦ ?_
    have ha : p ∈ Band59.short N ∪ A76N18.short N := by
      by_contra ht
      exact hq (mem_sdiff.mpr ⟨(mem_sdiff.mp hp).1,fun h ↦ (mem_union.mp h).elim
        (mem_sdiff.mp hp).2 ht⟩)
    simp [weight,award,Article169.A85N08.short_zero hn (by decide : 3 ≤ 4) ha,
      Article169.A85N08.short_zero hn (by decide : 3 ≤ 5) ha,
      Article169.A85N08.short_zero hn (by decide : 3 ≤ 6) ha,
      Article169.A85N08.short_zero hn (by decide : 3 ≤ 7) ha]
  have hu' : (∑ p ∈ A85N08.unclaimed N, weight N p) ≤ A85N08.unredeemed N + spill N := by
    unfold A85N08.unredeemed spill unusedTicket
    rw [← sum_add_distrib]
    exact sum_le_sum fun _ _ ↦ sub_le_iff_le_add'.mp (le_max_right _ _)
  rw [sum_sdiff_eq_sub hs] at hz
  unfold four
  linarith only [hu',hz,earned N]

theorem five_lower (hn : threshold ≤ N) (he : Even N) :
    0.739611388373404628 * H N ≤ earlySaving N + A80N10.otherToll N +
      spill N + 1.8370622 * pairErr N + 2.9056603 * extraErr N := by
  have hp := P13.hpos (above hn)
  have ht := (le_max_right _ _).trans (A85N08.surplus_dominates hn)
  unfold earlySaving
  linarith only [four_lower hn he,cover hn,ht,Merge83.transfer8 N,Merge83.lower8 hn he,
    R71A08.base_tight hn he,hp,div_nonneg hp.le (log_natCast_nonneg N)]

#print axioms four_lower
#print axioms cover
#print axioms five_lower
end Four

def recovered (N : ℕ) := max 0 (0.673560192850667571 * H N - spill N)

def measured (N : ℕ) := reserve N + payment N + book N -
  A78N06.rankSaving N - (benefit N - A80N10.otherToll N) - 18 * A79N10.shortCount N

def retained (N : ℕ) := returns N - 1.8370622 * pairErr N - 2.9056603 * extraErr N

theorem retained_floor (hn : threshold ≤ N) (he : Even N) :
    max 0 (32.63069524345 * H N - emptyCost N) + max 0 (delta N) + unusedBands N +
      2.3773586 * singleErr N + 1.3327491 * pairErr N + 8.1886794 * extraErr N ≤
      retained N := by
  have hp : 0 ≤ pureErr N := (le_max_left _ _).trans (Next75A17.pure_bounds hn he).1
  have hu := (le_max_right _ _).trans (Next75A17.pure_bounds hn he).1
  have ht : highLoss N ≤ peak N := le_max_left _ _
  have hm : mixed N ≤ peak N := le_max_right _ _
  unfold retained returns discount
  linarith only [ht,hm,A85N06.rebate_nonneg hn he,A85N06.tightCredit_nonneg N,
    A80N06.cellCredit_nonneg N,A78N17.plus_nonneg N,A78N06.tripleSlack_nonneg hn he,hu,hp]

theorem retained_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ retained N := by
  have hs : 0 ≤ singleErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  have hp : 0 ≤ pairErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  have hx : 0 ≤ extraErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  have hb : 0 ≤ unusedBands N := (le_max_left _ _).trans (A85N08.bands_floor hn he)
  linarith only [retained_floor hn he,hs,hp,hx,hb,
    le_max_left (0:ℝ) (delta N),le_max_left (0:ℝ) (32.63069524345 * H N - emptyCost N)]

theorem reclaimed (hn : threshold ≤ N) (he : Even N) :
    0.066051195522737057 * H N + recovered N ≤
      earlySaving N + A80N10.otherToll N + 1.8370622 * pairErr N + 2.9056603 * extraErr N := by
  unfold recovered
  rw [add_max]
  refine max_le ?_ (by linarith only [five_lower hn he])
  have hp := P13.hpos (above hn)
  have ht := (le_max_right _ _).trans (A85N08.surplus_dominates hn)
  have hq : 0 ≤ pairErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  unfold earlySaving
  linarith only [hq,ht,A85N08.change_nn N,A85N08.unredeemed_nn N,
    Merge83.transfer8 N,Merge83.lower8 hn he,
    R71A08.base_tight hn he,hp,div_nonneg hp.le (log_natCast_nonneg N)]

/-- No positive discrepancy term on the right. The two
returns include the positive part of the four-band estimate and the
unused part of the original prices. -/
theorem marked (hn : threshold ≤ N) (he : Even N) :
    Close85.marked N + retained N + recovered N + 0.063019076522737057 * H N ≤
      measured N := by
  have h := marked_bound hn he
  unfold counts at h
  unfold measured retained
  linarith only [h,reclaimed hn he]

def remaining (N : ℕ) :=
  min (counts N) (measured N - 0.066051195522737057 * H N - recovered N)

theorem direct (hn : threshold ≤ N) (he : Even N) :
    Close85.marked N ≤ remaining N + 0.003032119 * H N := by
  unfold remaining
  rw [← min_add_add_right]
  exact le_min (by linarith only [marked_bound hn he,returns_nn hn he])
    (by linarith only [marked hn he,retained_nn hn he])

theorem margin (hn : threshold ≤ N) (he : Even N) :
    6.082192694762325765120146187 * H N + retained N + recovered N <
    measured N + 18 * ((D b170 N:ℝ) - (3439258:ℝ)/10^12 * H N) := by
  linarith only [Close85.lower hn he,Close85.margin hn he,Close85.marked_bound hn he,marked hn he]

#print axioms retained_nn
#print axioms marked
#print axioms direct
#print axioms margin

section Exact
open private Article169.A80N10.balance_raw from A80N10

/-- The measured liability after removing all price bounds for the
switched primes. The empty-window rebate and the toll are not reused. -/
def deductions (N : ℕ) := A79N10.deductions N + A80N10.returned N +
  A80N10.otherDebit N + A78N06.rankSaving N + 18 * A79N10.shortCount N

def actual (N : ℕ) :=
  18 * (OffDiagonal.count N:ℝ) + A80N10.expense N - deductions N

theorem actual_upper (hn : threshold ≤ N) (he : Even N) :
    actual N + deductions N + A81N10.excess N + 18 * A81N19.survivors N ≤
    Close85.eighth N := by
  unfold actual Close85.eighth
  linarith only [A85N06.pool hn he,B81N19.settlement hn he]

theorem exact_rows (hn : threshold ≤ N) (he : Even N) :
    Close83.rowBill N + retained N + recovered N ≤
      60.540768041793775844879853813 * H N + reserve N + payment N + actual N := by
  have hm := A85N08.to_marked hn he
  have ha := A85N08.early hn he
  unfold A80N06.Early.bandSlack at ha
  unfold A85N08.highCost at hm
  have hk := fees_paid hn he
  unfold fees at hk
  unfold actual deductions retained returns unusedBands
  unfold unusedEmpty at hk
  linarith only [hm,ha,hk,Article169.A80N10.balance_raw hn,reclaimed hn he]

/-- Surplus available on top of the two earmarked moment payments. -/
def surplus (N : ℕ) := A85N06.priced N - reserve N - payment N -
  62.89464552929802553 * H N

theorem surplus_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ surplus N := by
  have hf : 0 ≤ Third58.refund N := sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  have hp : 0 ≤ pairErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  have hs : 0 ≤ singleErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  have hx : 0 ≤ extraErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  unfold surplus A85N06.priced reserve
  linarith only [hf,hp,hs,hx,A78N06.pairSaving_lower N,A78N06.tripleSlack_nonneg hn he,
    A78N06.splitSaving_nonneg hn he,A78N17.plus_nonneg N,A79N17.singleCredit_nonneg N,
    A80N06.tripleCredit_nonneg N,div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)]

private theorem joint_account (hn : threshold ≤ N) :
    Budget64.S N + Close85.extra N - 2 * (H N / 10^143) ≤
      Close83.rowBill N + 18 * (D b170 N:ℝ) := by
  have h := A85N08.account hn
  unfold A85N08.net Close83.rowBill at h
  unfold Close85.extra Close83.rowBill
  rcases le_total (A85N09.gain N) (A85N08.credit N) with h'|h'
  · rw [max_eq_right h']; linarith only [h]
  rw [max_eq_left h']
  linarith only [A85N09.account hn]

/-- The reserve and the entire padded coupon price cancel against
the same simultaneous lower bound for the budget. -/
theorem actual_margin (hn : threshold ≤ N) (he : Even N) :
    2.35381558086024968512 * H N + retained N + recovered N + Close85.extra N +
      surplus N + A85N06.uplift N <
      actual N + 18 * ((D b170 N:ℝ) - (3439258:ℝ)/10^12 * H N) := by
  unfold surplus
  linarith only [joint_account hn,exact_rows hn he,A85N06.joint hn he,P13.hpos (above hn)]

theorem eighth_margin (hn : threshold ≤ N) (he : Even N) :
    2.35381558086024968512 * H N + retained N + recovered N + Close85.extra N +
      surplus N + A85N06.uplift N + deductions N + A81N10.excess N + 18 * A81N19.survivors N <
    Close85.eighth N + 18 * ((D b170 N:ℝ) - (3439258:ℝ)/10^12 * H N) := by
  linarith only [actual_margin hn he,actual_upper hn he]

#print axioms exact_rows
#print axioms surplus_nn
#print axioms actual_margin
#print axioms eighth_margin
end Exact
end Article169.A86N08
