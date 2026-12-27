import Nodes78

/-! Signed root and singleton tests and row-wise projections before taking
absolute values. All inputs to the terminal test are finite psi sums. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 30000000
open scoped Classical
namespace Article169.A79N12
open Finset Real Sift Charge55 GoldbachBelowTwo.Sieve
open Kernel53 Ideal53
open A78N17 (radius plus00 price00)
open Next75A17 (rows)
open private Article169.A78N17.root_factor Article169.A78N17.level_eq from A78N17
open private Article169.BE15.by_level Article169.BE15.rate_upper Article169.BE15.level_lt from Route56.E15
open private Article169.Next75A17.two Article169.Next75A17.fee from Next75A17
open private Article169.BG17.fits from Route57.G17
open private Article169.R70A12.pre_bound from R70A12
variable {N : ℕ}

def off (N : ℕ) (up : Bool) (d : ℕ) (D : ℝ) (z : ℕ → ℝ) :=
  ∑ q ∈ (modulus (small N ordinary)).divisors,
    Kernel53.coeff up N ordinary D q * z (Nat.lcm d q)

def lin (N : ℕ) (up : Bool) (d : ℕ) (D : ℝ) (z : ℕ → ℝ) :=
  off N up d D z + T04.beta up N ordinary D * z d

theorem lin_real {d : ℕ} (hs : separated N d ordinary) (up : Bool) (D : ℝ) :
    lin N up d D (Ux17.E N) = test up N d ordinary D (realAP N) -
      price up N d ordinary D (T09.X N) := by
  unfold lin off
  rw [← Ux17.test_eq hs, Ux17.center, T04.center]
  unfold Ux17.E
  ring

def one (N : ℕ) (z : ℕ → ℝ) :=
  ∑ q ∈ G19.late N, BD15.rate (Tables.level N q) * lin N true q (R70A12.wide N q) z

def twoRows (N : ℕ) (z : ℕ → ℝ) :=
  ∑ t ∈ rows N, |lin N false (modulus t) (BE07.radius N t) z|

def threeRows (N : ℕ) (z : ℕ → ℝ) :=
  ∑ t ∈ (Duo55.early N).powersetCard 3, |lin N true (modulus t) (BE07.radius N t) z|

def cost (N : ℕ) (z : ℕ → ℝ) :=
  -18 * lin N false 1 (radius N) z + one N z +
    11.6603773 * twoRows N z + 40.5040524 * threeRows N z

private theorem root_lower (hn : threshold ≤ N) (he : Even N) :
    0.99977892596719 * (T09.X N * Q11.density (small N ordinary)) +
      lin N false 1 (radius N) (Ux17.E N) ≤ Book52.sift N ordinary := by
  have hs : separated N 1 ordinary := fun _ _ ↦ Nat.coprime_one_left _
  rw [lin_real hs,price,Nat.totient_one,Nat.cast_one,div_one]
  have hm := mul_le_mul_of_nonneg_right (Article169.A78N17.root_factor hn)
    (mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le)
  linarith only [hm, Test53.root hn he (by norm_num [ordinary] : 0 < ordinary) (radius N)]

section Singles
open Tables Thin Prime55 R70A12
open BD15 (rate)
private theorem single_price (hn : threshold ≤ N) (he : Even N) :
    Duo55.singles N ≤ 13.674564456348 * (T09.X N * Q11.density (small N ordinary)) +
      one N (Ux17.E N) := by
  simp only [Duo55.singles, Band55.count_band]
  change (∑ i ∈ range 16, rate i * ∑ q ∈ J12a.band N i, S14.count N q) ≤ _
  rw [Article169.BE15.by_level hn (S14.count N)]
  refine le_trans ?_ (add_le_add_left (main_upper hn he) _)
  unfold one
  rw [← sum_add_distrib]
  refine sum_le_sum fun q hq ↦ ?_
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (BD19.rate_nonneg _)
  rw [count_eq,lin_real (facts hn hq).2.2.1]
  refine (Test53.tests hn he (by norm_num [ordinary] : 0 < ordinary) q (wide N q)).2.trans ?_
  rw [price,Nat.totient_prime (facts hn hq).1,Nat.cast_sub (facts hn hq).1.one_le,
    Nat.cast_one,div_mul_eq_mul_div]
  unfold scalar
  exact le_of_eq (by ring)
end Singles

open private Article169.Next75A17.base Article169.Next75A17.base_id Article169.Next75A17.full
  Article169.Next75A17.price_loss Article169.Next75A17.together from Next75A17
open private Article169.A77N17.reserve Article169.A77N17.new01 Article169.A77N17.new02
  Article169.A77N17.new11 Article169.A77N17.new12 Article169.A77N17.new22 from A77N17
open Next75A17 (pairErr tripleErr pureErr cap)
set_option maxHeartbeats 30000000
open private Article169.Side75A17.side_explicit_local Article169.Side75A17.tri01_local
  Article169.Side75A17.tri10_local Article169.Side75A17.cube1_local Article169.Side75A17.tri12_local
  Article169.Side75A17.tri20_local Article169.Side75A17.tri21_local from Side75A17
private theorem shared (hn : threshold ≤ N) (he : Even N) :
    10.773594877588378431124400000 * Article169.Next75A17.base N +
      (12.623451302300778458411801056 / 3) * (T09.X N * Q11.density (small N ordinary)) +
      5.3207547 * Third58.refund N + 23.3207546 * plus00 N + 18 * lin N false 1 (radius N) (Ux17.E N) - one N (Ux17.E N) +
      35.7946184 * (cap N - Base58.triples N) + 12.4425897 * pureErr N -
      11.6603773 * pairErr N - 17.1520237 * tripleErr N ≤ Budget64.S N := by
  have h00 : 0.01651472386280223624 * (T09.X N * Q11.density (small N ordinary)) + 2 * plus00 N -
      Article169.Next75A17.fee N 0 ≤ ∑ p ∈ V20.survivors N, ((Anchor57.start N p).card.choose 2 : ℝ) :=
    price00 hn he
  unfold cap Budget64.S
  rw [← BP16.ledger hn, R64A01.price hn]
  linarith only [Tail74.moments hn, Article169.A77N17.reserve hn he, h00,
    Article169.A77N17.new01 hn he, Article169.A77N17.new02 hn he,
    Article169.A77N17.new11 hn he, Article169.A77N17.new12 hn he, Article169.A77N17.new22 hn he,
    Article169.Side75A17.side_explicit_local hn he, Article169.Side75A17.tri01_local hn he, Article169.Side75A17.tri10_local hn he,
    Article169.Side75A17.cube1_local hn he, Article169.Side75A17.tri12_local hn he, Article169.Side75A17.tri20_local hn he, Article169.Side75A17.tri21_local hn he,
    root_lower hn he, single_price hn he, Article169.Next75A17.full hn he,
    Article169.Next75A17.price_loss N, Article169.Next75A17.together N]

/-- The separate charges expose both actual errors and the pure-triple credit. -/
theorem directional (hn : threshold ≤ N) (he : Even N) :
    65.064277384257460908 * (H N + 0.999999999999 * (H N / log N)) +
      5.3207547 * Third58.refund N + 23.3207546 * plus00 N + 18 * lin N false 1 (radius N) (Ux17.E N) - one N (Ux17.E N) +
      35.7946184 * (cap N - Base58.triples N) + 12.4425897 * pureErr N -
      11.6603773 * pairErr N - 17.1520237 * tripleErr N ≤ Budget64.S N := by
  have h := shared hn he
  have hid := Article169.Next75A17.base_id N
  linarith only [h, hid, R71A08.base_tight hn he, P13.hpos (above hn),
    div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)]

theorem signed_sieve (hn : threshold ≤ N) (he : Even N) :
    65.064277384257460908 * (H N + 0.999999999999 * (H N / log N)) +
      5.3207547 * Third58.refund N + 23.3207546 * plus00 N -
      cost N (Ux17.E N) ≤ Budget64.S N := by
  have h2 : twoRows N (Ux17.E N) = pairErr N := by
    refine sum_congr rfl fun t ht ↦ ?_
    have hs : ∃ l, t ∈ Scheme53.eligible N l := by
      rcases mem_union.mp ht with h|h
      · exact BD08.fits_some hn h
      obtain ⟨i,hi,hi'⟩ := mem_biUnion.mp h
      exact ⟨[0,i], BM06.eligible hn ((mem_Ico.mp hi).2.trans (by decide)) hi'⟩
    obtain ⟨_,h⟩ := hs
    rw [lin_real (T02.eligible_separated h)]
    rfl
  have h3 : threeRows N (Ux17.E N) = tripleErr N := by
    refine sum_congr rfl fun t ht ↦ ?_
    obtain ⟨_,_,h⟩ := Article169.BG17.fits hn ht
    rw [lin_real (T02.eligible_separated h)]
    rfl
  obtain ⟨h,h'⟩ := Next75A17.pure_bounds hn he
  rw [cost,h2,h3]
  linarith only [directional hn he,h',(le_max_right _ _).trans h]

theorem pooled_of_signed (hn : threshold ≤ N) (he : Even N)
    (h : cost N (Ux17.E N) ≤ 1.317842114376846792 * H N +
      65.06427 * (H N / log N) + 5.3207547 * Third58.refund N + 23.3207546 * plus00 N) :
    Joint.Pooled N 1.699998 := by
  refine ⟨(small N ordinary).card, ?_⟩
  rw [Joint.full_lower]
  have hs := signed_sieve hn he
  unfold Budget64.S at hs
  unfold R
  have hp := P13.hpos (above hn)
  linarith only [hs,h,hp,div_nonneg hp.le (Real.log_natCast_nonneg N)]
#print axioms signed_sieve

section Supports
open Duo55 (early)
open Scheme53 Ux17
open A77N10 (rest)
open private Article169.A77N10.sep_low from A77N10
variable (z : ℕ → ℝ)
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
    (∑ t ∈ s, |off N (up t) (modulus t) (D t) z|) ≤ ∑ m ∈ rest N, |z m| := by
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
    refine mem_sdiff.mpr ⟨?_,Article169.A77N10.sep_low hte hq'⟩
    refine mem_filter.mpr ⟨?_,fun h ↦ outside hte (hne t ht)
      (dvd_trans (dvd_mul_right _ _) h)⟩
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨T02.modulus_mul_pos hte hq',Nat.le_floor ?_⟩,
      (T02.coprime_mul hte hq').symm⟩
    rw [Nat.cast_mul]
    have hqle := (T17.coeff_bounds (D := D t) hn ho (up t) hq).2 hw
    exact (mul_le_mul_of_nonneg_left hqle.le (Nat.cast_nonneg _)).trans (hu t ht)
  calc
    _ ≤ ∑ x ∈ s ×ˢ P, |w x * z (F x)| := by
      rw [sum_product]
      refine sum_le_sum fun t ht => ?_
      exact abs_sum_le_sum_abs _ _
    _ = ∑ x ∈ R, |w x * z (F x)| := by
      symm
      refine sum_subset (filter_subset _ _) fun x h hx => ?_
      rw [show w x = 0 from not_ne_iff.mp (fun ne => hx (mem_filter.mpr ⟨h,ne⟩)),zero_mul,abs_zero]
    _ ≤ ∑ m ∈ R.image F, |z m| := by
      rw [sum_image hinj]
      refine sum_le_sum fun x hx => ?_
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (T17.coeff_bounds (D := D x.1) hn ho (up x.1)
        (mem_product.mp (mem_filter.mp hx).1).2).1
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => abs_nonneg _

variable {B : ℝ}

private theorem mixed_base (hne : ∀ t ∈ s, 0 < t.card) (hs : ∀ t ∈ s, ∃ l, t ∈ eligible N l)
    (hu : ∀ t ∈ s, (modulus t:ℝ) ≤ (N:ℝ)^(0.4999:ℝ)) :
    (∑ t ∈ s, |z (modulus t)|) ≤ ∑ m ∈ rest N, |z m| := by
  have hsub : s.image modulus ⊆ rest N := by
    intro m hm
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hm
    obtain ⟨_,he⟩ := hs t ht
    refine mem_sdiff.mpr ⟨?_,by simpa only [mul_one] using Article169.A77N10.sep_low he (one_dvd _)⟩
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
    _ = ∑ m ∈ s.image modulus, |z m| := (sum_image hi).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => abs_nonneg _

/-- Bound the absolute corrections before summing, even for varying levels. -/
private theorem mixed_center (hne : ∀ t ∈ s, 0 < t.card) (hs : ∀ t ∈ s, ∃ l, t ∈ eligible N l)
    (hu : ∀ t ∈ s, (modulus t:ℝ) ≤ (N:ℝ)^(0.4999:ℝ))
    (up : Finset ℕ → Bool) (hB : 0 ≤ B) (hb : ∀ t ∈ s, |T04.beta (up t) N ordinary (D t)| ≤ B) :
    (∑ t ∈ s, |T04.beta (up t) N ordinary (D t) * z (modulus t)|) ≤
      B * ∑ m ∈ rest N, |z m| := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (mixed_base z hne hs hu) hB)
  rw [mul_sum]
  refine sum_le_sum fun t ht => ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (hb t ht) (abs_nonneg _)

/-- The tail and the base give a single absolute error estimate for the ideal prices. -/
private theorem mixed_abs_sum (hn : threshold ≤ N)
    (hw : ∀ t ∈ s, (modulus t:ℝ) * T04.width N ordinary (D t) ≤ (N:ℝ)^(0.4999:ℝ)) (hne : ∀ t ∈ s, 0 < t.card) (hs : ∀ t ∈ s, ∃ l, t ∈ eligible N l)
    (hu : ∀ t ∈ s, (modulus t:ℝ) ≤ (N:ℝ)^(0.4999:ℝ))
    (up : Finset ℕ → Bool) (hB : 0 ≤ B) (hb : ∀ t ∈ s, |T04.beta (up t) N ordinary (D t)| ≤ B) :
    (∑ t ∈ s, |lin N (up t) (modulus t) (D t) z|) ≤
      (1 + B) * ∑ m ∈ rest N, |z m| := by
  rw [add_mul, one_mul]
  refine le_trans ?_ (add_le_add (mixed_tail z hn hne hs D hw up)
    (mixed_center z hne hs hu up hB hb))
  rw [← sum_add_distrib]
  exact sum_le_sum fun _ _ => abs_add_le _ _

def oneAbs (N : ℕ) (x : ℕ → ℝ) :=
  ∑ q ∈ G19.late N, |lin N true q (R70A12.wide N q) x|

/-- The mixed-support injection from A77N10 works for arbitrary input vectors. -/
theorem mixed (hn : threshold ≤ N) (he : Even N) :
    oneAbs N z + (twoRows N z + threeRows N z) ≤
      1.00000000000001 * ∑ m ∈ rest N, |z m| := by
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
  have h := mixed_abs_sum z (s := A ∪ U) (D := D) hn (fun t ht ↦ (allInfo t ht).2.2.1)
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
    · rw [show up t = false by simp [up,Article169.Next75A17.two ht],
        show D t = BE07.radius N t by simp [D,Article169.Next75A17.two ht]]
    · rw [show up t = true by simp [up,(mem_powersetCard.mp ht).2],
        show D t = BE07.radius N t by simp [D,(mem_powersetCard.mp ht).2]]
  · ring

open R70A12 (marked)
private theorem root_tail (hn : threshold ≤ N) :
    |off N false 1 (radius N) z| ≤ ∑ q ∈ Wider51.slice N \ marked N, |z q| := by
  let P := (modulus (small N ordinary)).divisors
  let w := Kernel53.coeff false N ordinary (radius N)
  let R := P.filter fun q ↦ w q ≠ 0
  have ho : 0 < ordinary := by norm_num [ordinary]
  have hb : T04.width N ordinary (radius N) ≤ (N:ℝ)^(0.4999:ℝ) := by
    have h0 : 0 < (N:ℝ) := by exact_mod_cast zero_lt_one.trans (above hn)
    change T17.pre N ordinary * Kernel53.level N ordinary (radius N) ≤ _
    rw [Article169.A78N17.level_eq hn,radius]
    refine (mul_le_mul_of_nonneg_right (Article169.R70A12.pre_bound hn) (by positivity)).trans_eq ?_
    rw [← rpow_add h0]
    norm_num
  have hsub : R ⊆ Wider51.slice N \ marked N := by
    intro q hq
    obtain ⟨hp, hw'⟩ := mem_filter.mp hq
    have hd := (Nat.mem_divisors.mp hp).1
    have hpc : (modulus (small N ordinary)).Coprime N :=
      (Sift.coprime (mem_powerset.mpr (Subset.refl _))).symm
    have hle := (T17.coeff_bounds (D := radius N) hn ho false hp).2 hw'
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hp,
      Nat.le_floor (hle.le.trans hb)⟩, Nat.Coprime.of_dvd_left hd hpc⟩,
      fun h ↦ (mem_filter.mp h).2 hd⟩
  unfold off
  simp only [Nat.lcm_one_left]
  calc
    _ ≤ ∑ q ∈ P, |w q * z q| := abs_sum_le_sum_abs _ _
    _ = ∑ q ∈ R, |w q * z q| := by
      symm
      refine sum_subset (filter_subset _ _) fun q h hq ↦ ?_
      rw [show w q = 0 from not_ne_iff.mp (fun ne ↦ hq (mem_filter.mpr ⟨h,ne⟩)),
        zero_mul, abs_zero]
    _ ≤ ∑ q ∈ R, |z q| := by
      refine sum_le_sum fun q hq ↦ ?_
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _)
        (T17.coeff_bounds (D := radius N) hn ho false (mem_filter.mp hq).1).1
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ abs_nonneg _

theorem root_abs (hn : threshold ≤ N) (he : Even N) :
    |lin N false 1 (radius N) z| ≤
      1.00000000000001 * ∑ q ∈ Wider51.slice N \ marked N, |z q| := by
  have hN : (1:ℝ) ≤ N := by exact_mod_cast (show 1 < N from above hn).le
  have hi : 1 ∈ Wider51.slice N := by
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,Nat.le_floor ?_⟩,Nat.coprime_one_left _⟩
    rw [Nat.cast_one]
    exact one_le_rpow hN (by norm_num)
  have hi' : 1 ∈ Wider51.slice N \ marked N :=
    mem_sdiff.mpr ⟨hi,fun h ↦ (mem_filter.mp h).2 (one_dvd _)⟩
  have hj : |z 1| ≤ ∑ q ∈ Wider51.slice N \ marked N, |z q| :=
    single_le_sum (f := fun q ↦ |z q|) (fun _ _ ↦ abs_nonneg _) hi'
  have hb : |T04.beta false N ordinary (radius N)| ≤ 1 / 10^14 := by
    refine (Ux04.beta_small hn he le_rfl _).trans ?_
    exact (div_le_div_of_nonneg_left (by norm_num) (by positivity : (0:ℝ) < 10^15)
      (pow_le_pow_right₀ (by norm_num) (by decide : 15 ≤ 10000))).trans (by norm_num)
  have hk := mul_le_mul hb hj (abs_nonneg _) (by positivity)
  rw [← abs_mul] at hk
  unfold lin
  refine (abs_add_le _ _).trans ?_
  linarith only [root_tail z hn,hk]

theorem cost_bound (hn : threshold ≤ N) (he : Even N) :
    cost N z ≤ 18.00000000000018 * (∑ q ∈ Wider51.slice N \ marked N, |z q|) +
      40.504052400000405040524 * (∑ q ∈ rest N, |z q|) -
      25.6738637 * oneAbs N z - 28.8436751 * twoRows N z := by
  have hs : one N z ≤ 14.8301887 * oneAbs N z := by
    unfold one oneAbs
    rw [mul_sum]
    exact sum_le_sum fun q _ ↦ (mul_le_mul_of_nonneg_left (le_abs_self _)
      (BD19.rate_nonneg _)).trans (mul_le_mul_of_nonneg_right
        (Article169.BE15.rate_upper _) (abs_nonneg _))
  unfold cost
  linarith only [hs,mixed z hn he,(abs_le.mp (root_abs z hn he)).1]

theorem cost_l1 (hn : threshold ≤ N) (he : Even N) :
    cost N z ≤ 40.504052400000405040524 * ∑ q ∈ Wider51.slice N, |z q| := by
  have hd := sum_sdiff_eq_sub (f := fun q ↦ |z q|)
    (show marked N ⊆ Wider51.slice N from filter_subset _ _)
  have hr : ∑ m ∈ rest N, |z m| ≤ ∑ m ∈ marked N, |z m| :=
    sum_le_sum_of_subset_of_nonneg sdiff_subset (fun _ _ _ ↦ abs_nonneg _)
  have hs : 0 ≤ oneAbs N z := sum_nonneg fun _ _ ↦ abs_nonneg _
  have hp : 0 ≤ twoRows N z := sum_nonneg fun _ _ ↦ abs_nonneg _
  have hu : 0 ≤ ∑ q ∈ Wider51.slice N \ marked N, |z q| := sum_nonneg fun _ _ ↦ abs_nonneg _
  linarith only [cost_bound z hn he,hd,hr,hs,hp,hu]

end Supports

private theorem lin_sub (N : ℕ) (u : Bool) (d : ℕ) (D : ℝ) (x y : ℕ → ℝ) :
    lin N u d D (x-y) = lin N u d D x - lin N u d D y := by
  simp only [lin,off,Pi.sub_apply,mul_sub,sum_sub_distrib]
  ring

private theorem lin_scale (N : ℕ) (u : Bool) (d : ℕ) (D a : ℝ) (x : ℕ → ℝ) :
    lin N u d D (fun q ↦ a * x q) = a * lin N u d D x := by
  unfold lin off
  rw [mul_add,mul_sum]
  congr 1
  · exact sum_congr rfl fun _ _ ↦ by ring
  · ring

theorem cost_scale {a : ℝ} (ha : 0 ≤ a) (N : ℕ) (x : ℕ → ℝ) :
    cost N (fun q ↦ a * x q) = a * cost N x := by
  have e : one N (fun q ↦ a * x q) = a * one N x := by
    unfold one
    rw [mul_sum]
    exact sum_congr rfl fun q _ ↦ by rw [lin_scale]; ring
  rw [cost,cost,e,lin_scale]
  simp only [twoRows,threeRows,lin_scale,abs_mul,abs_of_nonneg ha,← mul_sum]
  ring

theorem cost_sub (N : ℕ) (x y : ℕ → ℝ) :
    cost N x ≤ cost N y + cost N (x-y) := by
  have e : one N (x-y) = one N x - one N y := by
    simp only [one,lin_sub,mul_sub,sum_sub_distrib]
  have ht (u : Bool) (s : Finset (Finset ℕ)) :
      ∑ t ∈ s, |lin N u (modulus t) (BE07.radius N t) x| ≤
        (∑ t ∈ s, |lin N u (modulus t) (BE07.radius N t) y|) +
        ∑ t ∈ s, |lin N u (modulus t) (BE07.radius N t) (x-y)| := by
    rw [← sum_add_distrib]
    refine sum_le_sum fun t _ ↦ ?_
    rw [lin_sub,add_comm]
    exact (le_of_eq (congrArg abs (sub_add_cancel _ _).symm)).trans (abs_add_le _ _)
  unfold cost
  rw [e,lin_sub]
  unfold twoRows threeRows
  linarith only [ht false (rows N),ht true ((Duo55.early N).powersetCard 3)]

theorem transport (hn : threshold ≤ N) (he : Even N) (x y : ℕ → ℝ) :
    cost N x ≤ cost N y + 40.504052400000405040524 * ∑ q ∈ Wider51.slice N, |x q - y q| :=
  (cost_sub N x y).trans (add_le_add le_rfl (cost_l1 (x-y) hn he))
#print axioms transport

section Abel
open Wider51 Abel54 Pool54 F20 Side75A12 B76N12
open ArithmeticFunction hiding log id
open A77N12 (cutoff front_estimate middle harmonicError cutoff_lt)
open A78N12 (signed grid_rest_bound)
open private Article169.A77N12.log_floor Article169.A77N12.cn Article169.A77N12.big from A77N12
open private Article169.A78N12.first_grid from A78N12
open private Article169.B76N12.overhead from B76N12
open private Article169.Side75A12.psi_mono from Side75A12
variable {m q : ℕ}

private theorem correction (hn : threshold ≤ N) (hm : m ≤ N-2) :
    ∑ q ∈ slice N, |poolLog N m q - psiAP m q N| ≤ H N / 10^150 := by
  have hc : ∀ q ∈ slice N, |(1:ℝ)| ≤ 54 * Weighted.tau q ^ 3 := by
    intro q hq
    have hp := (mem_Icc.mp (mem_filter.mp hq).1).1
    have hv : 1 ≤ Weighted.tau q := by
      unfold Weighted.tau
      exact_mod_cast (show 1 ≤ q.divisors.card from
        card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd _, Nat.ne_of_gt hp⟩⟩)
    rw [abs_one]
    exact one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hv)
  have h := Wider51.combined (c := fun _ ↦ 1) hn (filter_subset _ _) hc
    (fun _ ↦ N) (fun _ ↦ (m:ℝ)) (fun _ _ ↦ Nat.cast_le.mpr (hm.trans (Nat.sub_le N 2)))
  simp only [abs_one, one_mul, sum_mul] at h
  refine le_trans ?_ h
  rw [← sum_add_distrib]
  refine sum_le_sum fun q _ ↦ ?_
  obtain ⟨hlo,hhi⟩ := thetaAP_sub_logAP hm (above hn) q
  have hh := abs_sub_le (psiAP m q N) (thetaAP m q N) (poolLog N m q)
  rw [abs_of_nonneg hlo] at hh
  rw [abs_sub_comm]
  exact hh.trans (add_le_add le_rfl hhi)

def abel (N : ℕ) (q : ℕ) :=
  ∑ m ∈ cuts N, diff N m * A78N12.signed N m q

theorem abel_error (hn : threshold ≤ N) :
    ∑ q ∈ slice N, |Ux17.E N q - abel N q| ≤ 2 * (H N / 10^150) := by
  have hp := P13.hpos (above hn)
  have hh := sum_le_sum (s := cuts N) fun m hm ↦ mul_le_mul_of_nonneg_left
    (correction hn (cut_bounds hm).2) (pos hm)
  rw [← sum_mul] at hh
  refine le_trans ?_ (hh.trans (mul_le_mul_of_nonneg_right (small_mass N) (by positivity)))
  simp only [Ux17.E,T04.err,← Sharp54.mass_eq (Article169.A77N12.big hn),
    deviation,abel,A78N12.signed,← sum_sub_distrib,← mul_sub,sub_sub_sub_cancel_right,mul_sum]
  rw [sum_comm (s := cuts N)]
  refine sum_le_sum fun q _ ↦ (abs_sum_le_sum_abs _ _).trans ?_
  exact sum_le_sum fun m hm ↦ by rw [abs_mul,abs_of_nonneg (pos hm)]

def atom (N : ℕ) (x : ℕ → ℝ) (q : ℕ) := (1 / log (N-2:ℕ)) * x q

private theorem mem_end (hn : threshold ≤ N) : N-2 ∈ cuts N := by
  have hb := Article169.A77N12.big hn
  exact mem_Ico.mpr ⟨by omega,by omega⟩

private theorem end_diff (N : ℕ) : diff N (N-2) = 1 / log (N-2:ℕ) := by
  rw [diff,invLog,invLog,ite_eq_left le_rfl,ite_eq_right (by omega),sub_zero]

private theorem tail_sum (hn : threshold ≤ N) :
    (∑ q ∈ slice N, |abel N q - atom N (A78N12.signed N (N-2)) q|) ≤
      bill N (cuts N) - A77N12.terminal N := by
  have ht := mem_end hn
  have hb : bill N (cuts N) - A77N12.terminal N = bill N ((cuts N).erase (N-2)) := by
    rw [bill,← add_sum_erase _ _ ht,end_diff,A77N12.terminal,bill]
    ring
  rw [hb,bill]
  simp only [discrepancy,mul_sum]
  rw [sum_comm (s := (cuts N).erase (N-2))]
  refine sum_le_sum fun q _ ↦ ?_
  rw [abel,← add_sum_erase _ _ ht,end_diff,atom,add_sub_cancel_left]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun m hm ↦ ?_)
  rw [abs_mul,abs_of_nonneg (pos (mem_of_mem_erase hm))]
  exact le_rfl

/-- Only the nonterminal part pays an L1 error. -/
theorem peel (hn : threshold ≤ N) (he : Even N) :
    (∑ q ∈ slice N, |Ux17.E N q - atom N (A78N12.signed N (N-2)) q|) ≤
      1.0000001 / log N ^ 2 * harmonicError N 0.000001 +
      0.00000087046 * H N + 4 * (H N / 10^150) := by
  have h := sum_le_sum (s := slice N) fun q _ ↦
    abs_sub_le (Ux17.E N q) (abel N q) (atom N (A78N12.signed N (N-2)) q)
  rw [sum_add_distrib] at h
  have hh := h.trans (add_le_add (abel_error hn) (tail_sum hn))
  have hr := grid_rest_bound hn (a:=0.000001) le_rfl
  have hs : front N (cutoff N 0.000001) ⊆ cuts N := filter_subset _ _
  have hf := front_estimate hn he (a:=0.000001) (by norm_num)
  unfold A77N12.rest at hr
  unfold bill at hr hf hh
  rw [sum_sdiff_eq_sub hs] at hr
  linarith only [hr,hf,hh]

private theorem log_end (hn : threshold ≤ N) :
    0.99999999 * log N ≤ log (N-2:ℕ) :=
  Article169.A77N12.log_floor hn ((Article169.A78N12.first_grid hn le_rfl).trans
    (cutoff_lt hn (a:=0.000001) (by norm_num)).le)

theorem signed_abel (hn : threshold ≤ N) (he : Even N) :
    cost N (Ux17.E N) ≤ cost N (A78N12.signed N (N-2)) / log (N-2:ℕ) +
      40.504052400000405040524 * (1.0000001 / log N ^ 2 * harmonicError N 0.000001 +
      0.00000087046 * H N + 4 * (H N / 10^150)) := by
  have hl : 0 < log (N-2:ℕ) := by linarith only [log_end hn,Sector.at_tower hn]
  refine (transport hn he _ (atom N (A78N12.signed N (N-2)))).trans (add_le_add ?_
    (mul_le_mul_of_nonneg_left (peel hn he) (by norm_num)))
  unfold atom
  rw [cost_scale (by positivity),one_div,inv_mul_eq_div]
#print axioms signed_abel

section Intervals
/- A shifted Selberg square. The support and the denominator from A77N12
are unchanged, but the CRT count is on (a,b] and costs b-a. -/
open private Article169.A77N12.primes_of Article169.A77N12.empty Article169.A77N12.down
  Article169.A77N12.densities Article169.A77N12.size Article169.A77N12.test_prime
  Article169.A77N12.level_pos Article169.A77N12.main_term Article169.A77N12.level_error from A77N12
variable {D a b : ℕ} {s t : Finset ℕ}
def segment (N a b q : ℕ) := (Ioc a b).filter fun n ↦ n ≡ N [MOD q]

private theorem pair_count (hq : 0 < q) (hs : s ∈ A77N12.support q D) (ht : t ∈ A77N12.support q D)
    (N a b : ℕ) :
    |(((segment N a b q).filter fun n ↦ modulus (s ∪ t) ∣ n).card:ℝ)
      - ((b-a:ℕ):ℝ) / q * Y05.rho A77N12.density (s ∪ t)| < 1 := by
  have hp (p : ℕ) (h : p ∈ s ∪ t) : p.Prime :=
    (mem_union.mp h).elim (Article169.A77N12.primes_of hs) (Article169.A77N12.primes_of ht)
  have hd := Moment.mp hp
  have hc : q.Coprime (modulus (s ∪ t)) := by
    refine Nat.coprime_prod_right_iff.mpr fun p h ↦
      ((hp p h).coprime_iff_not_dvd.mpr fun hd' ↦ ?_).symm
    have hf := Nat.mem_primeFactors.mpr ⟨hp p h,hd',hq.ne'⟩
    exact (mem_union.mp h).elim
      (fun ha ↦ disjoint_left.mp (mem_filter.mp hs).2 ha hf)
      (fun ha ↦ disjoint_left.mp (mem_filter.mp ht).2 ha hf)
  obtain ⟨k,hk,hk'⟩ := Nat.chineseRemainder hc N 0
  have heq : ((segment N a b q).filter fun n ↦ modulus (s ∪ t) ∣ n) =
      ((Ioc a b).filter fun n ↦ n ≡ k [MOD q * modulus (s ∪ t)]) := by
    ext n
    simp only [segment,mem_filter,← Nat.modEq_and_modEq_iff_modEq_mul hc,
      ← Nat.modEq_zero_iff_dvd]
    exact ⟨fun ⟨⟨h1,h2⟩,h3⟩ ↦ ⟨h1,h2.trans hk.symm,h3.trans hk'.symm⟩,
      fun ⟨h1,h2,h3⟩ ↦ ⟨⟨h1,h2.trans hk⟩,h3.trans hk'⟩⟩
  have hr : Y05.rho A77N12.density (s ∪ t) = ((modulus (s ∪ t):ℝ))⁻¹ := by
    simp only [Y05.rho,A77N12.density,modulus,Nat.cast_prod,prod_inv_distrib]
  have h := V05.modEq_Ioc_error (Nat.mul_pos hq hd) a b k
  rw [Nat.cast_mul,← div_div,div_eq_mul_inv _ (modulus (s ∪ t):ℝ)] at h
  rwa [heq,hr]

private theorem pair (hq : 0 < q) (hs : s ∈ A77N12.support q D) (ht : t ∈ A77N12.support q D)
    (N a b : ℕ) :
    (∑ n ∈ segment N a b q, (if ∀ p ∈ s, p ∣ n then A77N12.coeff q D s else 0) *
      (if ∀ p ∈ t, p ∣ n then A77N12.coeff q D t else 0)) ≤
      ((b-a:ℕ):ℝ) / q * (A77N12.coeff q D s * A77N12.coeff q D t * Y05.rho A77N12.density (s ∪ t)) + 1 := by
  have hp (p : ℕ) (h : p ∈ s ∪ t) : p.Prime :=
    (mem_union.mp h).elim (Article169.A77N12.primes_of hs) (Article169.A77N12.primes_of ht)
  have he (n : ℕ) : modulus (s ∪ t) ∣ n ↔
      (∀ p ∈ s, p ∣ n) ∧ (∀ p ∈ t, p ∣ n) := by
    rw [modulus,← Q10.forall_dvd_iff_prod_dvd _ _ hp]
    simp only [mem_union]
    grind
  have hh := pair_count hq hs ht N a b
  have hf : |A77N12.coeff q D s * A77N12.coeff q D t| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_mul (Z13.coeff_le (Article169.A77N12.down q D) (Article169.A77N12.densities q D) hs)
      (Z13.coeff_le (Article169.A77N12.down q D) (Article169.A77N12.densities q D) ht) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hu := le_abs_self ((A77N12.coeff q D s * A77N12.coeff q D t) *
    ((((segment N a b q).filter fun n ↦ modulus (s ∪ t) ∣ n).card:ℝ)
      - ((b-a:ℕ):ℝ) / q * Y05.rho A77N12.density (s ∪ t)))
  rw [abs_mul] at hu
  have hc := hu.trans ((mul_le_mul hf hh.le (abs_nonneg _) zero_le_one).trans_eq (one_mul _))
  refine le_trans (b := ∑ _ ∈ (segment N a b q).filter (fun n ↦ modulus (s ∪ t) ∣ n),
    A77N12.coeff q D s * A77N12.coeff q D t) ?_ ?_
  · rw [sum_filter]
    refine le_of_eq (sum_congr rfl fun n _ ↦ ?_)
    simp only [he,mul_ite,ite_mul,mul_zero,zero_mul]
    grind
  · rw [sum_const,nsmul_eq_mul]
    linarith only [hc]

theorem segment_square (hq : 0 < q) (hD : 1 ≤ D) (N a b : ℕ) :
    (∑ n ∈ segment N a b q, (A77N12.test q D n)^2) ≤
      ((b-a:ℕ):ℝ) / q * (1 / Z13.mass A77N12.density (A77N12.support q D)) + (D:ℝ)^2 := by
  have h := Z13.exact_main (Article169.A77N12.empty q hD) (Article169.A77N12.down q D) (Article169.A77N12.densities q D)
  have hsize : ((A77N12.support q D).card:ℝ)^2 ≤ (D:ℝ)^2 := by
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (Article169.A77N12.size q D)) _
  refine le_trans ?_ (add_le_add le_rfl hsize)
  rw [← h]
  have he : ((A77N12.support q D).card:ℝ)^2 =
      ∑ _ ∈ A77N12.support q D, ∑ _ ∈ A77N12.support q D, (1:ℝ) := by simp [sq]
  rw [he]
  simp only [A77N12.test,Z13.test,sq,sum_mul_sum]
  simp only [mul_sum,← sum_add_distrib]
  rw [sum_comm (s := segment N a b q)]
  refine sum_le_sum fun s hs ↦ ?_
  rw [sum_comm (s := segment N a b q)]
  exact sum_le_sum fun t ht ↦ pair hq hs ht N a b


theorem interval_majorant (hq : 0 < q) (hD : 1 ≤ D) (N : ℕ) (hab : a ≤ b) :
    poolLog N b q - poolLog N a q ≤
      (((b-a:ℕ):ℝ) / q * (1 / Z13.mass A77N12.density (A77N12.support q D)) +
        (D:ℝ)^2 + D) * log N := by
  let u := ((pool N).filter (fun p ↦ a < p ∧ p ≤ b)).filter (fun p ↦ p ≡ N [MOD q])
  have facts {p : ℕ} (h : p ∈ u) : p.Prime ∧ p < N ∧ p ∈ segment N a b q := by
    obtain ⟨ha,hb⟩ := mem_filter.mp h
    obtain ⟨hc,hd⟩ := mem_filter.mp ha
    obtain ⟨he,hf⟩ := mem_filter.mp (mem_filter.mp hc).1
    exact ⟨hf,mem_range.mp he,mem_filter.mpr ⟨mem_Ioc.mpr hd,hb⟩⟩
  have hx : (pool N).filter (fun p ↦ p ≤ a) ⊆ (pool N).filter (fun p ↦ p ≤ b) :=
    fun _ hp ↦ mem_filter.mpr ⟨(mem_filter.mp hp).1,(mem_filter.mp hp).2.trans hab⟩
  have hy : (pool N).filter (fun p ↦ p ≤ b) \ (pool N).filter (fun p ↦ p ≤ a) =
      (pool N).filter (fun p ↦ a < p ∧ p ≤ b) := by
    ext p
    simp only [mem_sdiff,mem_filter]
    grind
  rw [poolLog,poolLog,← sum_sdiff_eq_sub hx,hy,← sum_filter]
  refine le_trans (b := ∑ _ ∈ u, log N) (sum_le_sum fun p h ↦ log_le_log
    (Nat.cast_pos.mpr (facts h).1.pos) (Nat.cast_le.mpr (facts h).2.1.le)) ?_
  rw [sum_const,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (log_natCast_nonneg N)
  have hs : u.filter (fun p ↦ ¬ D < p) ⊆ Ioc 0 D := by
    intro p h
    obtain ⟨hu,hp⟩ := mem_filter.mp h
    exact mem_Ioc.mpr ⟨(facts hu).1.pos,le_of_not_gt hp⟩
  have hsm := card_le_card hs
  rw [Nat.card_Ioc,Nat.sub_zero] at hsm
  have hl : u.filter (fun p ↦ D < p) ⊆ segment N a b q :=
    fun p h ↦ (facts (mem_filter.mp h).1).2.2
  rw [← card_filter_add_card_filter_not (s := u) (fun p ↦ D < p),Nat.cast_add]
  refine add_le_add ?_ (Nat.cast_le.mpr hsm)
  refine le_trans ?_ ((sum_le_sum_of_subset_of_nonneg (f := fun n ↦ (A77N12.test q D n)^2)
    hl (fun _ _ _ ↦ sq_nonneg _)).trans (segment_square hq hD N a b))
  have he : (∑ n ∈ u.filter (fun p ↦ D < p), (A77N12.test q D n)^2) =
      ∑ _ ∈ u.filter (fun p ↦ D < p), (1:ℝ) := by
    refine sum_congr rfl fun p h ↦ ?_
    obtain ⟨ha,hb⟩ := mem_filter.mp h
    rw [Article169.A77N12.test_prime hD (facts ha).1 hb,one_pow]
  rw [he,sum_const,nsmul_eq_mul,mul_one]

private theorem local_shift (hn : threshold ≤ N) (hab : a ≤ b) (hq : 0 < q) :
    |A78N12.signed N b q - A78N12.signed N a q| ≤
      3 * (((b-a:ℕ):ℝ) / q.totient) + 6 * √(N:ℝ) * log N +
      |poolLog N b q - psiAP b q N| + |poolLog N a q - psiAP a q N| := by
  have hl := log_natCast_nonneg N
  have hp := Article169.Side75A12.psi_mono (q:=q) (N:=N) hab
  have hu := interval_majorant hq (Article169.A77N12.level_pos hn) N hab
  have hv := Article169.A77N12.main_term hn hq (b-a)
  have hw := mul_le_mul_of_nonneg_right (Article169.A77N12.level_error hn) hl
  have hx : 0 ≤ ((b-a:ℕ):ℝ) / q.totient := by positivity
  have hy : 0 ≤ √(N:ℝ) * log N := by positivity
  unfold A78N12.signed
  rw [abs_le]
  have he : (b:ℝ) / q.totient - (a:ℝ) / q.totient = ((b-a:ℕ):ℝ) / q.totient :=
    by rw [Nat.cast_sub hab,sub_div]
  constructor
  · linarith only [hp,he,hx,hy,abs_nonneg (poolLog N b q - psiAP b q N),
      abs_nonneg (poolLog N a q - psiAP a q N)]
  · linarith only [hu,hv,hw,hy,he,neg_le_abs (poolLog N b q - psiAP b q N),
      le_abs_self (poolLog N a q - psiAP a q N)]

/-- On the whole progression slice the cost of translating an endpoint is
linear in its displacement, with only one logarithm. -/
theorem interval (hn : threshold ≤ N) (he : Even N) (hab : a ≤ b) (hb : b ≤ N-2) :
    (∑ q ∈ slice N, |A78N12.signed N b q - A78N12.signed N a q|) ≤
      0.972063 * ((b-a:ℕ):ℝ) * log N + (N:ℝ) / (1+log N)^136 + 2 * (H N / 10^150) := by
  have hl := log_natCast_nonneg N
  have hc : (slice N).card ≤ capN N := by
    refine (card_le_card (show slice N ⊆ Icc 1 (capN N) from filter_subset _ _)).trans ?_
    rw [Nat.card_Icc]; omega
  have h := sum_le_sum (s := slice N) fun q hq ↦ local_shift hn hab
    (show 0 < q from (mem_Icc.mp (mem_filter.mp hq).1).1)
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul] at h
  rw [two_mul,← add_assoc]
  refine h.trans (add_le_add (add_le_add (add_le_add ?_ ?_) (correction hn hb))
    (correction hn (hab.trans hb)))
  · simp only [div_eq_mul_inv,← mul_sum]
    linarith only [mul_le_mul_of_nonneg_left (A77N12.phi_sum hn he) (Nat.cast_nonneg (b-a))]
  · exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (by positivity)).trans
      (B76N12.power_cost hn)
end Intervals

#print axioms interval

/-- Average the discrepancies first, before the signed sieve and absolute values. -/
def mean (N : ℕ) (s : Finset ℕ) (q : ℕ) :=
  (∑ m ∈ s, A78N12.signed N m q) / s.card

def lag (N : ℕ) (s : Finset ℕ) :=
  (∑ m ∈ s, ((N-2-m:ℕ):ℝ)) / s.card

theorem average_error (hn : threshold ≤ N) (he : Even N) {s : Finset ℕ}
    (hs : s.Nonempty) (hh : ∀ m ∈ s, m ≤ N-2) :
    (∑ q ∈ slice N, |A78N12.signed N (N-2) q - mean N s q|) ≤
      0.972063 * lag N s * log N + (N:ℝ) / (1+log N)^136 + 2 * (H N / 10^150) := by
  have hp : 0 < (s.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr hs)
  have h := sum_le_sum (s:=s) fun m hm ↦ interval hn he (hh m hm) le_rfl
  rw [sum_comm,sum_add_distrib,sum_add_distrib,← sum_mul,← mul_sum,sum_const,sum_const,
    nsmul_eq_mul,nsmul_eq_mul] at h
  unfold lag
  apply le_of_mul_le_mul_left _ hp
  rw [mul_sum]
  refine le_trans ?_ (h.trans_eq ?_)
  · refine sum_le_sum fun q _ ↦ ?_
    rw [← abs_of_pos hp,← abs_mul]
    rw [mean,mul_sub,mul_div_cancel₀ _ hp.ne',
      ← nsmul_eq_mul,← sum_const,← sum_sub_distrib]
    exact abs_sum_le_sum_abs _ _
  · field_simp

/-- Units of the original L1 endpoint bound, with no absolute value on the cost. -/
def risk (N : ℕ) (z : ℕ → ℝ) := cost N z / 40.504052400000405040524

theorem risk_le (hn : threshold ≤ N) (he : Even N) (m : ℕ) :
    risk N (A78N12.signed N m) ≤ discrepancy N m := by
  rw [risk,div_le_iff₀ (by norm_num),mul_comm]
  exact cost_l1 _ hn he

def quoteMean (N : ℕ) (s : Finset ℕ) :=
  risk N (mean N s) + 0.972063 * lag N s * log N

theorem smoothing (hn : threshold ≤ N) (he : Even N) {s : Finset ℕ}
    (hs : s.Nonempty) (hh : ∀ m ∈ s, m ≤ N-2) :
    risk N (A78N12.signed N (N-2)) ≤ quoteMean N s +
      (N:ℝ) / (1+log N)^136 + 2 * (H N / 10^150) := by
  have h := (transport hn he _ _).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (average_error hn he hs hh) (by norm_num)))
  unfold quoteMean risk
  rw [div_le_iff₀ (by norm_num),add_mul,add_mul,add_mul,div_mul_cancel₀ _ (by norm_num)]
  linarith only [h]

/-- Unconditional estimate with all terminal data replaced by an arbitrary
finite average. The average need not include the terminal point. -/
theorem abel_mean (hn : threshold ≤ N) (he : Even N) {s : Finset ℕ}
    (hs : s.Nonempty) (hh : ∀ m ∈ s, m ≤ N-2) :
    risk N (Ux17.E N) ≤ (quoteMean N s + (N:ℝ) / (1+log N)^136) / log (N-2:ℕ) +
      1.0000001 / log N ^ 2 * harmonicError N 0.000001 +
      0.00000087046 * H N + 6 * (H N / 10^150) := by
  have hl : 1 ≤ log (N-2:ℕ) := by linarith only [log_end hn,Sector.at_tower hn]
  have hp := P13.hpos (above hn)
  have h := div_le_div_of_nonneg_right (smoothing hn he hs hh)
    (zero_le_one.trans hl)
  rw [add_div] at h
  have ht := div_le_self (by positivity : 0 ≤ 2 * (H N / 10^150)) hl
  unfold risk at h ⊢
  rw [div_right_comm] at h
  rw [div_le_iff₀ (by norm_num)] at h ⊢
  linarith only [signed_abel hn he,h,mul_le_mul_of_nonneg_right ht (by norm_num : (0:ℝ) ≤ 40.504052400000405040524)]

private theorem tiny (hn : threshold ≤ N) :
    (N:ℝ) / (1+log N)^136 ≤ 0.0000001 * N / log N := by
  have hl := Sector.at_tower hn
  have hp : 0 < log N := by linarith
  have hh : log N ≤ 0.0000001 * (1+log N)^136 := by
    refine le_trans (b:=0.0000001 * (1+log N)^2) ?_ (by gcongr <;> linarith)
    nlinarith only [hp,mul_nonneg (sub_nonneg.mpr hl) hp.le]
  rw [div_le_div_iff₀ (by positivity) hp]
  linarith only [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg N)]

theorem pooled_of_mean (hn : threshold ≤ N) (he : Even N) {s : Finset ℕ}
    (hs : s.Nonempty) (hh : ∀ m ∈ s, m ≤ N-2)
    (hi : harmonicError N 0.000001 ≤ 0.001432853515625 * N)
    (ht : quoteMean N s ≤ 0.02004 * N / log N) :
    Joint.Pooled N 1.699998 := by
  have hl : 0 < log N := by linarith only [Sector.at_tower hn]
  have hl' := log_end hn
  have hv : 0 < log (N-2:ℕ) := by linarith
  have hy : (quoteMean N s + (N:ℝ) / (1+log N)^136) / log (N-2:ℕ) ≤
      0.020040101 * N / log N ^ 2 := by
    refine (div_le_div_of_nonneg_right (add_le_add ht (tiny hn)) hv.le).trans ?_
    field_simp
    linarith only [mul_le_mul_of_nonneg_right hl' (Nat.cast_nonneg N),
      mul_nonneg (Nat.cast_nonneg N) hl.le]
  have hx := mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ 1.0000001 / log N ^ 2)
  have hc : 1.0000001 / log N ^ 2 * (0.001432853515625 * N) +
      0.020040101 * N / log N ^ 2 ≤ 0.032535 * H N := by
    rw [H]
    field_simp
    linarith only [mul_le_mul_of_nonneg_right (Article169.A77N12.cn N) (Nat.cast_nonneg N),
      Nat.cast_nonneg (α:=ℝ) N]
  have hb := abel_mean hn he hs hh
  unfold risk at hb
  have hp := P13.hpos (above hn)
  have hf : 0 ≤ Third58.refund N := sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  apply pooled_of_signed hn he
  rw [div_le_iff₀ (by norm_num)] at hb
  linarith only [hb,hx,hy,hc,hp,hf,A78N17.plus_nonneg N,div_nonneg hp.le hl.le]
#print axioms pooled_of_mean

section Grid
open A78N12 (node mesh cell cells cellMass cell_mem)
open A77N12 (middle_spec)
open private Article169.A78N12.mesh_ge Article169.A78N12.root_sum from A78N12
variable {c : ℕ}

/-- The last node may be capped strictly before N-2. -/
def point (N c k : ℕ) := min c (node N k)

def cellRisk (N c k : ℕ) := ∑ q ∈ slice N,
  max (-A78N12.signed N (point N c k) q) (A78N12.signed N (point N c (k+1)) q)

def gridRisk (N c : ℕ) := ∑ k ∈ cells N, cellMass N k * cellRisk N c k

theorem gridRisk_eq (hn : threshold ≤ N) (c : ℕ) :
    gridRisk N c = ∑ m ∈ middle N 0.000001, cellRisk N c (cell N m) / m := by
  rw [← sum_fiberwise_of_maps_to (g := cell N) (fun _ h ↦ cell_mem hn h), gridRisk]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [cellMass,sum_mul]
  refine sum_congr rfl fun m h ↦ ?_
  rw [(mem_filter.mp h).2,mul_comm,div_eq_mul_inv]

private theorem mesh_small (hn : threshold ≤ N) (hm : m ∈ middle N 0.000001) :
    10000 * mesh N ≤ √(m:ℝ) := by
  have hl := Sector.at_tower hn
  have hp : 0 < log N := by linarith
  have hh := ((middle_spec 0.000001).mp hm).2.2.le
  rw [cutoff] at hh
  apply Real.le_sqrt_of_sq_le
  rw [mul_pow,mesh,div_pow,Real.sq_sqrt (by positivity),← mul_div_assoc]
  refine le_trans ?_ hh
  rw [div_le_div_iff₀ (by positivity) hp]
  have hu : 10000^2 * log N ≤ 0.000001 * (4096 * log N)^2 := by
    nlinarith only [hl,mul_nonneg (sub_nonneg.mpr hl) hp.le]
  linarith only [mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg N)]

private theorem mesh_width (hn : threshold ≤ N) (hm : m ∈ middle N 0.000001) :
    node N (cell N m) ≤ m ∧ m ≤ node N (cell N m + 1) ∧
    (node N (cell N m + 1):ℝ) - node N (cell N m) ≤ 2.0002 * mesh N * √(m:ℝ) := by
  let k := cell N m
  have hr := Article169.A78N12.mesh_ge hn
  have hp := zero_lt_one.trans_le hr
  have h0 := mesh_small hn hm
  have ht : m ≤ N-2 := ((middle_spec 0.000001).mp hm).2.1.le
  have ha : (k:ℝ) * mesh N ≤ √(m:ℝ) :=
    (le_div_iff₀ hp).mp (Nat.floor_le (by positivity))
  have hb : √(m:ℝ) ≤ ((k:ℝ)+1) * mesh N :=
    (div_le_iff₀ hp).mp (Nat.lt_floor_add_one _).le
  have h1 : ⌊((k:ℝ) * mesh N)^2⌋₊ ≤ m := by
    apply Nat.floor_le_of_le
    exact (pow_le_pow_left₀ (by positivity) ha 2).trans_eq (sq_sqrt (by positivity))
  have h2 : m ≤ ⌊(((k+1:ℕ):ℝ) * mesh N)^2⌋₊ := by
    apply Nat.le_floor
    rw [Nat.cast_add,Nat.cast_one]
    exact (sq_sqrt (Nat.cast_nonneg m)).symm.le.trans (pow_le_pow_left₀ (by positivity) hb 2)
  refine ⟨(min_le_right _ _).trans h1,le_min ht h2,?_⟩
  change (↑(min (N-2) ⌊(((k+1:ℕ):ℝ) * mesh N)^2⌋₊):ℝ) -
    ↑(min (N-2) ⌊((k:ℝ) * mesh N)^2⌋₊) ≤ _
  rw [min_eq_right (h1.trans ht)]
  have hu : (↑(min (N-2) ⌊(((k+1:ℕ):ℝ) * mesh N)^2⌋₊):ℝ) ≤
      (((k:ℝ)+1)*mesh N)^2 := by
    rw [← Nat.cast_succ]
    exact (Nat.cast_le.mpr (min_le_right _ _)).trans (Nat.floor_le (by positivity))
  have hd := Nat.lt_floor_add_one (((k:ℝ) * mesh N)^2)
  linarith only [hu,hd,mul_le_mul_of_nonneg_right ha hp.le,
    mul_le_mul_of_nonneg_left h0 hp.le,one_le_mul_of_one_le_of_one_le hr hr]

private theorem directed {a b : ℕ} (ha : a ≤ m) (hb : m ≤ b) (N q : ℕ) :
    Prefix54.err N m q ≤ max (-A78N12.signed N a q) (A78N12.signed N b q) +
      ((b:ℝ) - a) * (q.totient:ℝ)⁻¹ := by
  have h1 := Article169.Side75A12.psi_mono (q := q) (N := N) ha
  have h2 := Article169.Side75A12.psi_mono (q := q) (N := N) hb
  have h3 := div_le_div_of_nonneg_right (Nat.cast_le.mpr ha : (a:ℝ) ≤ m)
    (Nat.cast_nonneg q.totient : (0:ℝ) ≤ q.totient)
  have h4 := div_le_div_of_nonneg_right (Nat.cast_le.mpr hb : (m:ℝ) ≤ b)
    (Nat.cast_nonneg q.totient : (0:ℝ) ≤ q.totient)
  have h5 := le_max_left (-A78N12.signed N a q) (A78N12.signed N b q)
  have h6 := le_max_right (-A78N12.signed N a q) (A78N12.signed N b q)
  rw [Prefix54.err,abs_le,← div_eq_mul_inv,sub_div]
  unfold A78N12.signed at *
  constructor <;> linarith only [h1,h2,h3,h4,h5,h6]

private theorem interp (hn : threshold ≤ N) (he : Even N) (hc : N-3 ≤ c)
    (hm : m ∈ middle N 0.000001) :
    discrepancy N m / m ≤ cellRisk N c (cell N m) / m +
      2.0002 * mesh N * (0.324021 * log N) * (√(m:ℝ))⁻¹ := by
  let k := cell N m
  have ht := ((middle_spec 0.000001).mp hm).2.1
  have hmc : m ≤ c := by omega
  obtain ⟨ha,hb,hg⟩ := mesh_width hn hm
  have hleft : point N c k = node N k := min_eq_right (ha.trans hmc)
  have hright : m ≤ point N c (k+1) := le_min hmc hb
  have hgap : (point N c (k+1):ℝ) - point N c k ≤ 2.0002 * mesh N * √(m:ℝ) := by
    rw [hleft]
    exact (sub_le_sub (Nat.cast_le.mpr (min_le_right c (node N (k+1)))) le_rfl).trans hg
  have hl : 0 < log N := by linarith only [Sector.at_tower hn]
  have hp : 0 < (m:ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2)
    ((middle_spec 0.000001).mp hm).1)
  have h := sum_le_sum (s:=slice N) fun q _ ↦ directed (m:=m) (hleft.le.trans ha) hright N q
  rw [sum_add_distrib,← mul_sum] at h
  have hmsh : 0 ≤ mesh N := by unfold mesh; positivity
  have hx := mul_le_mul hgap (A77N12.phi_sum hn he)
    (sum_nonneg fun _ _ ↦ by positivity) (by positivity)
  refine (div_le_div_of_nonneg_right (h.trans (add_le_add le_rfl hx)) hp.le).trans_eq ?_
  rw [add_div]
  apply congrArg (fun x ↦ cellRisk N c k / m + x)
  have hr := Real.sqrt_pos.mpr hp
  rw [← div_eq_mul_inv,div_eq_div_iff hp.ne' hr.ne']
  linarith only [congrArg (fun x : ℝ ↦ 2.0002 * mesh N * (0.324021 * log N) * x)
    (sq_sqrt hp.le)]

theorem clipped_grid (hn : threshold ≤ N) (he : Even N) (hc : N-3 ≤ c) :
    harmonicError N 0.000001 ≤ gridRisk N c + 0.00031646 * N := by
  have hl : 0 < log N := by linarith only [Sector.at_tower hn]
  have hmsh : 0 ≤ mesh N := by unfold mesh; positivity
  have hw : 2.0002 * mesh N * (0.324021 * log N) * (2 * √(N:ℝ)) ≤
      0.00031646 * N := by
    rw [mesh]
    field_simp
    nlinarith only [sq_sqrt (Nat.cast_nonneg N), Nat.cast_nonneg (α:=ℝ) N]
  have h := sum_le_sum (s:=middle N 0.000001) fun m hm ↦ interp hn he hc hm
  rw [sum_add_distrib,← mul_sum] at h
  have h1 := mul_le_mul_of_nonneg_left (Article169.A78N12.root_sum N)
    (by positivity : 0 ≤ 2.0002 * mesh N * (0.324021 * log N))
  rw [gridRisk_eq hn]
  exact h.trans (add_le_add le_rfl (h1.trans hw))

#print axioms clipped_grid

/-- The only prime data needed are the two ends of each cell, and the
samples in s. The two directed sums share a single allowance. -/
def nodes (N c : ℕ) (s : Finset ℕ) :=
  (quoteMean N s + (N:ℝ) / (1+log N)^136) / log (N-2:ℕ) +
    1.0000001 / log N ^ 2 * gridRisk N c

theorem effective (hn : threshold ≤ N) (he : Even N) (hc : N-3 ≤ c)
    {s : Finset ℕ} (hs : s.Nonempty) (hh : ∀ m ∈ s, m ≤ N-2) :
    risk N (Ux17.E N) ≤ nodes N c s + 0.0004804 * H N := by
  have hl : 0 < log N := by linarith only [Sector.at_tower hn]
  have hg := mul_le_mul_of_nonneg_left (clipped_grid hn he hc)
    (by positivity : 0 ≤ 1.0000001 / log N ^ 2)
  have h : 1.0000001 / log N ^ 2 * (0.00031646 * N) ≤ 0.0004795 * H N := by
    rw [H]
    field_simp
    linarith only [mul_le_mul_of_nonneg_right (Article169.A77N12.cn N) (Nat.cast_nonneg N),
      Nat.cast_nonneg (α:=ℝ) N]
  unfold nodes
  linarith only [abel_mean hn he hs hh,hg,h,P13.hpos (above hn)]

theorem pooled (hn : threshold ≤ N) (he : Even N) (hc : N-3 ≤ c)
    {s : Finset ℕ} (hs : s.Nonempty) (hh : ∀ m ∈ s, m ≤ N-2)
    (h : nodes N c s ≤ 0.03205565 * H N) :
    Joint.Pooled N 1.699998 ∧ Budget64.rowFee N ≤ 1.699998 := by
  have ha := effective hn he hc hs hh
  rw [risk,div_le_iff₀ (by norm_num)] at ha
  have hp := P13.hpos (above hn)
  have hf : 0 ≤ Third58.refund N := sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  have hj : Joint.Pooled N 1.699998 := pooled_of_signed hn he (by
    linarith only [ha,h,hp,hf,A78N17.plus_nonneg N,div_nonneg hp.le (log_natCast_nonneg N)])
  exact ⟨hj,(Budget64.exact_rows hn _).mp hj⟩

theorem nodes_bound (hn : threshold ≤ N) {s : Finset ℕ}
    (hg : gridRisk N c ≤ 0.000801 * N)
    (ht : quoteMean N s ≤ 0.020356 * N / log N) :
    nodes N c s ≤ 0.03205565 * H N := by
  have hl : 0 < log N := by linarith only [Sector.at_tower hn]
  have hl' := log_end hn
  have hv : 0 < log (N-2:ℕ) := by linarith
  have hy : (quoteMean N s + (N:ℝ) / (1+log N)^136) / log (N-2:ℕ) ≤
      0.020356101 * N / log N ^ 2 := by
    refine (div_le_div_of_nonneg_right (add_le_add ht (tiny hn)) hv.le).trans ?_
    field_simp
    linarith only [mul_le_mul_of_nonneg_right hl' (Nat.cast_nonneg N),
      mul_nonneg (Nat.cast_nonneg N) hl.le]
  refine (add_le_add hy (mul_le_mul_of_nonneg_left hg
    (by positivity : 0 ≤ 1.0000001 / log N ^ 2))).trans ?_
  rw [H]
  field_simp
  linarith only [mul_le_mul_of_nonneg_right (Article169.A77N12.cn N) (Nat.cast_nonneg N),
    Nat.cast_nonneg (α:=ℝ) N]

/-- No sample at N-2, neither for the atom nor for the interior. -/
theorem before_end (hn : threshold ≤ N) (he : Even N) {s : Finset ℕ}
    (hs : s.Nonempty) (hh : ∀ m ∈ s, m ≤ N-3)
    (hd : lag N s ≤ 0.00036 * N / log N ^ 2)
    (hg : gridRisk N (N-3) ≤ 0.000801 * N)
    (ht : risk N (mean N s) ≤ 0.02 * N / log N) :
    Joint.Pooled N 1.699998 ∧ Budget64.rowFee N ≤ 1.699998 := by
  have hl : 0 < log N := by linarith only [Sector.at_tower hn]
  refine pooled hn he le_rfl hs (fun m hm ↦ (hh m hm).trans (by omega))
    (nodes_bound hn hg ?_)
  refine (add_le_add ht (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hd (by norm_num : (0:ℝ) ≤ 0.972063)) hl.le)).trans ?_
  field_simp
  linarith only [Nat.cast_nonneg (α:=ℝ) N]
#print axioms effective
#print axioms before_end

private theorem scale_small (hn : threshold ≤ N) : Nodes78.scale N ≤ log N := by
  have hl := Sector.at_tower hn
  have hp : 0 < log N := by linarith
  rw [Nodes78.scale,log_mul (by norm_num) hp.ne']
  linarith only [hl,Sector.log_cut hl,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<1000000),
    log_le_log hp (by linarith : log N ≤ 1+log N)]

private theorem sq_small (hn : threshold ≤ N) : (4096 * log N)^2 ≤ (N:ℝ) := by
  have hl : 0 < log N := by linarith only [Sector.at_tower hn]
  have hh := Article169.A78N12.mesh_ge hn
  rw [mesh,one_le_div (by positivity)] at hh
  exact (pow_le_pow_left₀ (by positivity) hh 2).trans_eq (sq_sqrt (by positivity))

private theorem clip_cell (hn : threshold ≤ N) (he : Even N) (hi : Nodes78.Interior N)
    (hm : m ∈ middle N 0.000001) :
    cellRisk N (N-3) (cell N m) ≤ 0.0008 * N / Nodes78.scale N + 0.324021 * log N := by
  let k := cell N m
  have hk : k < ⌊4096 * log N⌋₊ + 1 := mem_range.mp (cell_mem hn hm)
  have hu := hi k (mem_range.mpr (by omega))
  have hv := hi (k+1) (mem_range.mpr (by omega))
  have ht := ((middle_spec 0.000001).mp hm).2.1
  have hl : point N (N-3) k = node N k :=
    min_eq_right ((mesh_width hn hm).1.trans (by omega))
  have hr (q : ℕ) : A78N12.signed N (point N (N-3) (k+1)) q ≤
      A78N12.signed N (node N (k+1)) q + (q.totient:ℝ)⁻¹ := by
    have h0 : node N (k+1) ≤ N-2 := min_le_left _ _
    have h1 : point N (N-3) (k+1) ≤ node N (k+1) := min_le_right _ _
    have h2 : node N (k+1) ≤ point N (N-3) (k+1) + 1 := by unfold point; omega
    have h3 := (Nat.cast_le.mpr h2 :
      (node N (k+1):ℝ) ≤ ↑(point N (N-3) (k+1) + 1))
    rw [Nat.cast_add,Nat.cast_one] at h3
    have h4 := mul_le_mul_of_nonneg_right h3 (by positivity : 0 ≤ (q.totient:ℝ)⁻¹)
    simp only [A78N12.signed,div_eq_mul_inv]
    linarith only [h4,Article169.Side75A12.psi_mono (q:=q) (N:=N) h1]
  have hx : discrepancy N (node N k) + discrepancy N (node N (k+1)) ≤
      0.0008 * N / Nodes78.scale N := (add_le_add hu hv).trans_eq (by ring)
  refine le_trans ?_ (add_le_add hx (A77N12.phi_sum hn he))
  change cellRisk N (N-3) k ≤ _
  rw [cellRisk,hl,discrepancy,discrepancy,← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun q _ ↦ ?_
  change max _ _ ≤ |A78N12.signed N (node N k) q| +
    |A78N12.signed N (node N (k+1)) q| + (q.totient:ℝ)⁻¹
  apply max_le
  · exact (neg_le_abs _).trans ((le_add_of_nonneg_right (abs_nonneg _)).trans (le_add_of_nonneg_right (by positivity)))
  · exact (hr q).trans (add_le_add ((le_abs_self _).trans
      (le_add_of_nonneg_left (abs_nonneg _))) le_rfl)

theorem old_grid (hn : threshold ≤ N) (he : Even N) (hi : Nodes78.Interior N) :
    gridRisk N (N-3) ≤ 0.000801 * N := by
  have hl := log_natCast_nonneg N
  have hp := Nodes78.scale_pos hn
  rw [gridRisk_eq hn]
  have h := sum_le_sum (s := middle N 0.000001) fun m hm ↦
    div_le_div_of_nonneg_right (clip_cell hn he hi hm) (Nat.cast_nonneg m)
  refine h.trans ?_
  simp only [div_eq_mul_inv,← mul_sum]
  refine (mul_le_mul_of_nonneg_left (Nodes78.mass hn) (by positivity :
    0 ≤ 0.0008 * N * (Nodes78.scale N)⁻¹ + 0.324021 * log N)).trans ?_
  rw [add_mul,mul_assoc,inv_mul_cancel₀ hp.ne',mul_one]
  linarith only [mul_le_mul_of_nonneg_left (scale_small hn) hl,sq_small hn,
    sq_nonneg (Real.log N)]
#print axioms old_grid

private theorem old_mean (hn : threshold ≤ N) (he : Even N) (ht : Nodes78.Endpoint N)
    {s : Finset ℕ} (hs : s.Nonempty) (hh : ∀ m ∈ s, m ≤ N-2)
    (hd : lag N s ≤ 0.00018 * N / log N ^ 2) :
    quoteMean N s + (N:ℝ) / (1+log N)^136 ≤
      0.020351 * N / log N + 2 * (H N / 10^150) := by
  have hl : 0 < log N := by linarith only [Sector.at_tower hn]
  have hx := transport hn he (mean N s) (A78N12.signed N (N-2))
  simp only [abs_sub_comm (mean N s _) (A78N12.signed N (N-2) _)] at hx
  have hy := hx.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (average_error hn he hs hh) (by norm_num)))
  have h0 := (risk_le hn he (N-2)).trans ht
  rw [risk,div_le_iff₀ (by norm_num)] at h0
  have h1 : risk N (mean N s) ≤ 0.02 * N / log N +
      (0.972063 * lag N s * log N + (N:ℝ) / (1+log N)^136 + 2 * (H N / 10^150)) := by
    rw [risk,div_le_iff₀ (by norm_num)]
    linarith only [hy,h0]
  have h2 : 0.02 * N / log N + 2 * (0.972063 * lag N s * log N) +
      2 * ((N:ℝ) / (1+log N)^136) ≤ 0.020351 * N / log N := by
    refine (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd
        (by norm_num : (0:ℝ) ≤ 0.972063)) hl.le) (by norm_num : (0:ℝ) ≤ 2)))
      (mul_le_mul_of_nonneg_left (tiny hn) (by norm_num : (0:ℝ) ≤ 2))).trans ?_
    field_simp
    linarith only [Nat.cast_nonneg (α:=ℝ) N]
  unfold quoteMean
  linarith only [h1,h2]

/-- R78 implies the new single inequality, even when the average is shifted
to a set strictly before the terminal point. -/
theorem old_nodes (hn : threshold ≤ N) (he : Even N)
    (hi : Nodes78.Interior N) (ht : Nodes78.Endpoint N)
    {s : Finset ℕ} (hs : s.Nonempty) (hh : ∀ m ∈ s, m ≤ N-2)
    (hd : lag N s ≤ 0.00018 * N / log N ^ 2) :
    nodes N (N-3) s ≤ 0.03205565 * H N := by
  have hl : 0 < log N := by linarith only [Sector.at_tower hn]
  have hl' := log_end hn
  have hv : 1 ≤ log (N-2:ℕ) := by linarith only [hl',Sector.at_tower hn]
  have hp := P13.hpos (above hn)
  have ho := div_le_div_of_nonneg_right (old_mean hn he ht hs hh hd) (zero_le_one.trans hv)
  rw [add_div (0.020351 * N / log N)] at ho
  have hy : 0.020351 * N / log N / log (N-2:ℕ) ≤ 0.020352 * N / log N ^ 2 := by
    have hv' : 0 < log (N-2:ℕ) := zero_lt_one.trans_le hv
    field_simp
    linarith only [mul_le_mul_of_nonneg_right hl' (Nat.cast_nonneg N),
      mul_nonneg (Nat.cast_nonneg N) hl.le]
  have hc : 0.020352 * N / log N ^ 2 + 1.0000001 / log N ^ 2 * (0.000801 * N) ≤
      0.032055 * H N := by
    rw [H]
    field_simp
    linarith only [mul_le_mul_of_nonneg_right (Article169.A77N12.cn N) (Nat.cast_nonneg N),
      Nat.cast_nonneg (α:=ℝ) N]
  have hg := mul_le_mul_of_nonneg_left (old_grid hn he hi)
    (by positivity : 0 ≤ 1.0000001 / log N ^ 2)
  unfold nodes
  linarith only [ho,hy,hc,hg,hp,div_le_self (by positivity : 0 ≤ 2 * (H N / 10^150)) hv]

theorem old_before_end (hn : threshold ≤ N) (he : Even N)
    (hi : Nodes78.Interior N) (ht : Nodes78.Endpoint N) :
    nodes N (N-3) {N-3} ≤ 0.03205565 * H N := by
  refine old_nodes hn he hi ht (singleton_nonempty _) (fun m hm ↦ ?_) ?_
  · rw [mem_singleton] at hm
    omega
  · have hN := Article169.A77N12.big hn
    have hl : 0 < log N := by linarith only [Sector.at_tower hn]
    rw [lag,sum_singleton,card_singleton,Nat.cast_one,div_one,
      show N-2-(N-3) = 1 by omega,Nat.cast_one,le_div_iff₀ (by positivity)]
    linarith only [sq_small hn,sq_nonneg (log N)]

theorem pooled_before_end (hn : threshold ≤ N) (he : Even N)
    (h : nodes N (N-3) {N-3} ≤ 0.03205565 * H N) :
    Joint.Pooled N 1.699998 ∧ Budget64.rowFee N ≤ 1.699998 :=
  pooled hn he le_rfl (singleton_nonempty _) (by intro m hm; rw [mem_singleton] at hm; omega) h

#print axioms old_nodes
#print axioms old_before_end
#print axioms pooled_before_end
end Grid
end Abel
end Article169.A79N12
