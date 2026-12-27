import Close84
import A81N16
import Marks79

/-! A single corrected error vector for all ranks.  The fourth moment
uses a smaller prime cutoff. A missing conductor prime forces its
response to vanish; otherwise the tilt works at the reduced cutoff. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 6500000
open scoped Classical
namespace Article169.A85N15
open Finset Real Sift Charge55 GoldbachBelowTwo.Sieve
open A79N16 (layer orient)
variable {N k : ℕ} {c : ℝ} {s : Finset (Finset ℕ)} {D : Finset ℕ → ℝ}
variable {L : Finset ℕ} {Y : ℝ} {f : ℕ → ℝ}

section Tests
open Kernel53 Scheme53 Ideal53 Ux17
open GoldbachBelowTwo.Lower170 GoldbachBelowTwo.Lower170.Decomp
open private Article169.A79N16.beta_bound from A79N16

def residual (N : ℕ) (L : Finset ℕ) (Y : ℝ) (k : ℕ) :=
  ∑ m ∈ layer N k, |Bias79.rest N (modulus L) Y m|

def tail (N : ℕ) (L : Finset ℕ) (Y : ℝ) (up : Bool) (d : ℕ) (c u : ℝ) :=
  ∑ q ∈ (modulus (small N c)).divisors,
    Kernel53.coeff up N c u q * Bias79.rest N (modulus L) Y (Nat.lcm d q)

variable {d : ℕ}
private theorem extends_dvd (hc : c ≤ ordinary) {q : ℕ}
    (hq : q ∣ modulus (small N c)) : q ∣ modulus (small N ordinary) :=
  hq.trans (Finset.prod_dvd_prod_of_subset _ _ (fun p ↦ p) (U09.small_mono N hc))

theorem split (h : Bias79.Model N L Y) (hs : separated N d ordinary)
    (hc : c ≤ ordinary) (up : Bool) (u : ℝ) :
    test up N d c u (realAP N) - center up N d c u =
    tail N L Y up d c u + (Y / d.totient) *
      Moment79.response (small N c) L gShift (Kernel53.coeff up N c u) := by
  rw [test_eq (Ideal53.shrink hs hc),tail,Moment79.response,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun q hq ↦ ?_
  have hm : q ∈ (modulus (small N ordinary)).divisors :=
    Nat.mem_divisors.mpr ⟨extends_dvd hc (Nat.mem_divisors.mp hq).1,
      (Nat.ne_of_gt (Finset.prod_pos fun p hp => (is_prime N ordinary p hp).pos))⟩
  rw [Bias79.rest,Bias79.part h hs hm]
  ring

attribute [local irreducible] Mertens52.start Mertens52.eps

/-- At the actual Page threshold, a single large prime or the product
of the presieved primes gives the same small response. -/
theorem response (hn : threshold ≤ N) (he : Even N) (ho : 0 < c)
    (hx : 10^100 ≤ modulus L) (up : Bool) (u : ℝ) :
    |Moment79.response (small N c) L gShift (Kernel53.coeff up N c u)| ≤
      (3/10^14) * Q11.density (small N c) := by
  by_cases hb : L ⊆ small N c
  · have hv := (positive_density he c).le
    by_cases hsmall : ∀ p ∈ L, p < Mertens52.start
    · refine (Smooth79.weighted hn he ho hb hsmall up u).trans ?_
      have hd : (10:ℝ)^100 ≤ modulus L := by exact_mod_cast hx
      have hu := (mul_le_mul_of_nonneg_right hd (sq_nonneg _)).trans (Smooth79.square he hb)
      apply le_of_sq_le_sq _ (by positivity)
      nlinarith only [hu,sq_nonneg (Q11.density (small N c))]
    push Not at hsmall
    obtain ⟨p,hp,hp'⟩ := hsmall
    exact (Tilt79.large hn he ho hb hp (Smooth79.start_size.trans hp') up u).trans
      (mul_le_mul_of_nonneg_right (by norm_num) hv)
  have hz : Moment79.response (small N c) L gShift (Kernel53.coeff up N c u) = 0 := by
    refine sum_eq_zero fun q hq => ?_
    obtain ⟨hd,hp⟩ := Nat.mem_divisors.mp hq
    have hs := Nat.primeFactors_mono hd hp
    rw [show (modulus (small N c)).primeFactors = small N c from Nat.primeFactors_prod
      (is_prime N c)] at hs
    rw [ite_eq_right (show ¬L ⊆ q.primeFactors from fun hh => hb (hh.trans hs)),mul_zero]
  rw [hz,abs_zero]
  exact mul_nonneg (by norm_num) (positive_density he c).le

private theorem base_le (hn : threshold ≤ N) (he : Even N) (hl : 0.079899 ≤ c)
    (hc : c ≤ ordinary) : T09.X N * Q11.density (small N c) ≤ 15.1 * H N := by
  have ho : 0 < c := lt_of_lt_of_le (by norm_num) hl
  have hL := log_pos (show (1:ℝ) < N by exact_mod_cast (show 1 < N from above hn))
  have hv : Q11.density (small N c) * log N ≤ 15 * CN N := by
    refine (BD10.density_upper hn he (le_trans (by norm_num) hl)
      (hc.trans (by norm_num [ordinary]))).trans ?_
    exact mul_le_mul_of_nonneg_right ((div_le_iff₀ ho).mpr (by linarith only [hl]))
      (by linarith only [Sector.cn N])
  have ha := mul_le_mul (BL01.mass_le hn) ((le_div_iff₀ hL).mpr hv)
    (positive_density he c).le ((BL01.mass_nonneg N).trans (BL01.mass_le hn))
  refine ha.trans ?_
  rw [show 1.000001 * N / log N * (15 * CN N / log N) = (1.000001 * 15)*H N from by
    unfold H;ring]
  exact mul_le_mul_of_nonneg_right (by norm_num) (P13.hpos (above hn)).le

private theorem point (hn : threshold ≤ N) (he : Even N) (h : Bias79.Model N L Y) (hx : 10^100 ≤ modulus L)
    (hl : 0.079899 ≤ c) (hc : c ≤ ordinary) (hs : separated N d ordinary) (up : Bool) (u : ℝ) :
    |test up N d c u (realAP N) - price up N d c u (T09.X N)| ≤
      |tail N L Y up d c u| + 0.00000000000001 * |Bias79.rest N (modulus L) Y d| +
      (3/10^14 * (T09.X N * Q11.density (small N c))) * (1 / d.totient) := by
  rw [add_right_comm,Bias79.zero_base h hs]
  refine (abs_sub_le _ (center up N d c u) _).trans (add_le_add ?_ ?_)
  · rw [split h hs hc]
    refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [abs_mul,abs_div,abs_of_nonneg (Nat.cast_nonneg d.totient : (0:ℝ) ≤ d.totient)]
    refine (mul_le_mul (div_le_div_of_nonneg_right h.amp (Nat.cast_nonneg _))
      (response hn he (lt_of_lt_of_le (by norm_num) hl) hx up u) (abs_nonneg _)
      (div_nonneg (BL01.mass_nonneg N) (Nat.cast_nonneg _))).trans_eq ?_
    ring
  · rw [Ux17.center,T04.center,add_sub_cancel_left,abs_mul]
    exact mul_le_mul_of_nonneg_right (Article169.A79N16.beta_bound hn he hl hc up _) (abs_nonneg _)

-- The injection is the one of A79N16, applied before taking absolute
-- values to the corrected error, not to the two pieces separately.
private theorem mixed_tail (hc : c ≤ ordinary) (ho : 0 < c) (hn : threshold ≤ N) (hs : ∀ t ∈ s, ∃ l, t ∈ eligible N l)
    (hk : ∀ t ∈ s, t.card = k)
    (D : Finset ℕ → ℝ) (hu : ∀ t ∈ s, (modulus t:ℝ) * Kernel53.level N c (D t) ≤
      (N:ℝ)^(0.499899:ℝ)) (up : Finset ℕ → Bool) :
    (∑ t ∈ s, |tail N L Y (up t) (modulus t) c (D t)|) ≤ residual N L Y k := by
  let P := (modulus (small N c)).divisors
  let w (x : Finset ℕ × ℕ) := Kernel53.coeff (up x.1) N c (D x.1) x.2
  let F := fun x : Finset ℕ × ℕ => Nat.lcm (modulus x.1) x.2
  let R := (s ×ˢ P).filter fun x => w x ≠ 0
  have hinj : Set.InjOn F (↑R : Set (Finset ℕ × ℕ)) := by
    rintro ⟨t,q⟩ hx ⟨u,r⟩ hy h
    obtain ⟨ht,hq⟩ := mem_product.mp (mem_filter.mp (show (t,q) ∈ R from hx)).1
    obtain ⟨hu',hr⟩ := mem_product.mp (mem_filter.mp (show (u,r) ∈ R from hy)).1
    obtain ⟨_,hm⟩ := hs t ht
    obtain ⟨_,hn'⟩ := hs u hu'
    have hd := extends_dvd hc (Nat.mem_divisors.mp hq).1
    have hd' := extends_dvd hc (Nat.mem_divisors.mp hr).1
    change Nat.lcm (modulus t) q = Nat.lcm (modulus u) r at h
    rw [(T02.coprime_of_dvd hm hd).lcm_eq_mul,(T02.coprime_of_dvd hn' hd').lcm_eq_mul] at h
    obtain ⟨rfl,rfl⟩ := (T02.modulus_mul_eq_iff hm hn' hd hd').mp h
    rfl
  have hsub : R.image F ⊆ layer N k := by
    intro m hm
    obtain ⟨⟨t,q⟩,hx,rfl⟩ := mem_image.mp hm
    obtain ⟨htq,hw⟩ := mem_filter.mp hx
    obtain ⟨ht,hq⟩ := mem_product.mp htq
    have hq' := extends_dvd hc (Nat.mem_divisors.mp hq).1
    obtain ⟨_,hte⟩ := hs t ht
    change Nat.lcm (modulus t) q ∈ _
    rw [(T02.coprime_of_dvd hte hq').lcm_eq_mul]
    refine mem_filter.mpr ⟨?_,((congrArg Finset.card (T02.recover hte hq')).trans (hk t ht))⟩
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨T02.modulus_mul_pos hte hq',Nat.le_floor ?_⟩,
      (T02.coprime_mul hte hq').symm⟩
    rw [Nat.cast_mul]
    have hqle := (T17.coeff_bounds (D := D t) hn ho (up t) hq).2 hw
    exact (mul_le_mul_of_nonneg_left hqle.le (Nat.cast_nonneg _)).trans (width_le hn (hu t ht))
  calc
    _ ≤ ∑ x ∈ s ×ˢ P, |w x * Bias79.rest N (modulus L) Y (F x)| := by
      rw [sum_product]
      refine sum_le_sum fun t ht => ?_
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



private theorem mixed_base (ho : 0 < c) (hn : threshold ≤ N) (hs : ∀ t ∈ s, ∃ l, t ∈ eligible N l)
    (hk : ∀ t ∈ s, t.card = k)
    (hu : ∀ t ∈ s, (modulus t:ℝ) * level N c (D t) ≤ (N:ℝ)^(0.499899:ℝ)) :
    (∑ t ∈ s, |Bias79.rest N (modulus L) Y (modulus t)|) ≤ residual N L Y k := by
  have hN : (1:ℝ) ≤ N := by exact_mod_cast (show 1 < N from above hn).le
  have hsub : s.image modulus ⊆ layer N k := by
    intro m hm
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hm
    obtain ⟨_,he⟩ := hs t ht
    have hr := T02.recover he (one_dvd (modulus (small N ordinary)))
    rw [mul_one] at hr
    refine mem_filter.mpr ⟨?_,(congrArg Finset.card hr).trans (hk t ht)⟩
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨T02.modulus_pos he, Nat.le_floor ?_⟩,
      (mem_filter.mp he).2.symm⟩
    have hl : 1 ≤ level N c (D t) :=
      (one_le_rpow hN ho.le).trans (le_max_left _ _)
    exact (le_mul_of_one_le_right (Nat.cast_nonneg _) hl).trans
      ((hu t ht).trans (rpow_le_rpow_of_exponent_le hN (by norm_num)))
  have hi : Set.InjOn modulus ↑s := by
    refine V11.modulus_injOn ?_
    intro t ht p hp
    obtain ⟨_,he⟩ := hs t ht
    exact S06.prime (mem_filter.mp (mem_filter.mp he).1).1 hp
  calc
    _ = ∑ m ∈ s.image modulus, |Bias79.rest N (modulus L) Y m| := (sum_image hi).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => abs_nonneg _

theorem corrected (hn : threshold ≤ N) (he : Even N) (hM : Bias79.Model N L Y) (hx : 10^100 ≤ modulus L)
    (hl : 0.079899 ≤ c) (hc : c ≤ ordinary)
    (hs : ∀ t ∈ s, ∃ l, t ∈ eligible N l) (hk : ∀ t ∈ s, t.card = k)
    (hu : ∀ t ∈ s, (modulus t:ℝ) * level N c (D t) ≤ (N:ℝ)^(0.499899:ℝ)) (up : Finset ℕ → Bool) :
    (∑ t ∈ s, |test (up t) N (modulus t) c (D t) (realAP N) -
      price (up t) N (modulus t) c (D t) (T09.X N)|) ≤
      1.00000000000001 * residual N L Y k + 0.000000000005889 * H N := by
  have ho : 0 < c := lt_of_lt_of_le (by norm_num) hl
  have hb := mixed_base (L := L) (Y := Y) ho hn hs hk hu
  have ht := mixed_tail (L := L) (Y := Y) hc ho hn hs hk D hu up
  refine (sum_le_sum (s := s) fun t h => point hn he hM hx hl hc
    (T02.eligible_separated (hs t h).choose_spec) (up t) (D t)).trans ?_
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum]
  refine add_le_add (by linarith only [hb,ht]) ?_
  refine (mul_le_mul_of_nonneg_left (Marks79.sum hn hs) (mul_nonneg (by norm_num)
    (mul_nonneg (BL01.mass_nonneg N) (positive_density he c).le))).trans ?_
  linarith only [base_le hn he hl hc]

open private Article169.A78N17.root_factor from A78N17
open private Article169.Pooled79.root_tail from Pooled79
open A78N17 (radius)

theorem root_lower (hn : threshold ≤ N) (he : Even N) (hM : Bias79.Model N L Y)
    (hx : 10^100 ≤ modulus L) :
    0.99977892596719 * (T09.X N * Q11.density (small N ordinary)) +
      Bias79.hard N (modulus L) Y - 1.00000000000001 * Bias79.error N (modulus L) Y -
      0.00000000000039 * H N ≤ Book52.sift N ordinary := by
  have hN : (1:ℝ) ≤ N := by exact_mod_cast (show 1 < N from above hn).le
  have hi : 1 ∈ Wider51.slice N := by
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,Nat.le_floor ?_⟩,Nat.coprime_one_left _⟩
    rw [Nat.cast_one]
    exact one_le_rpow hN (by norm_num)
  have hj : |Bias79.rest N (modulus L) Y 1| ≤ Bias79.error N (modulus L) Y :=
    single_le_sum (f := fun q ↦ |Bias79.rest N (modulus L) Y q|) (fun _ _ ↦ abs_nonneg _) hi
  have h := (abs_le.mp (point hn he hM hx (by norm_num [ordinary]) le_rfl
    (d := 1) (fun _ _ => Nat.coprime_one_left _) false (radius N))).1
  rw [price,Nat.totient_one,Nat.cast_one,div_one,div_one,mul_one] at h
  have hm := mul_le_mul_of_nonneg_right (Article169.A78N17.root_factor hn)
    (mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le)
  have ht : |tail N L Y false 1 ordinary (radius N)| ≤
      Bias79.error N (modulus L) Y - Bias79.hard N (modulus L) Y :=
    Article169.Pooled79.root_tail L Y hn
  linarith only [h,hm,ht,hj,Bias79.upper hn he,
    Test53.root hn he (by norm_num [ordinary] : 0 < ordinary) (radius N)]

#print axioms root_lower
#print axioms corrected
end Tests

/-- Only one conductor correction is made, before we separate the ranks. -/
theorem partition (N : ℕ) (L : Finset ℕ) (Y : ℝ) :
    residual N L Y 1 + residual N L Y 2 + residual N L Y 3 + residual N L Y 4 ≤
      Bias79.hard N (modulus L) Y := by
  have hd (i j : ℕ) (h : i ≠ j) : Disjoint (layer N i) (layer N j) :=
    disjoint_left.mpr fun _ a b => h ((mem_filter.mp a).2.symm.trans (mem_filter.mp b).2)
  have d3 := disjoint_union_left.mpr ⟨hd 1 3 (by decide),hd 2 3 (by decide)⟩
  have d4 := disjoint_union_left.mpr ⟨disjoint_union_left.mpr
    ⟨hd 1 4 (by decide),hd 2 4 (by decide)⟩,hd 3 4 (by decide)⟩
  have hs (i : ℕ) (hi : 0 < i) : layer N i ⊆ R70A12.marked N := by
    intro m hm
    obtain ⟨hm,he⟩ := mem_filter.mp hm
    refine mem_filter.mpr ⟨hm,fun hd => ?_⟩
    have hp : 0 < modulus (small N ordinary) :=
      prod_pos fun p hp => (is_prime N ordinary p hp).pos
    have sub := Nat.primeFactors_mono hd hp.ne'
    rw [show (modulus (small N ordinary)).primeFactors = small N ordinary from
      Nat.primeFactors_prod (is_prime N ordinary)] at sub
    obtain ⟨p,hp⟩ := card_pos.mp (hi.trans_eq he.symm)
    exact (mem_filter.mp (sub (mem_filter.mp hp).1)).2.1.not_ge (mem_filter.mp hp).2
  unfold residual Bias79.hard
  rw [← sum_union (hd 1 2 (by decide)),← sum_union d3,← sum_union d4]
  exact sum_le_sum_of_subset_of_nonneg
    (union_subset (union_subset (union_subset (hs 1 (by decide)) (hs 2 (by decide)))
      (hs 3 (by decide))) (hs 4 (by decide))) (fun _ _ _ => abs_nonneg _)

open Kernel53 Scheme53 Ideal53 Ux17 in
structure Schedule (N : ℕ) (f : ℕ → ℝ) : Prop where
  nn : ∀ k, 0 ≤ f k
  cap : f 1 + f 2 + f 3 + f 4 ≤ 0.000186004353000004 * H N
  root : 0.99977892596719 * (T09.X N * Q11.density (small N ordinary)) +
    (f 1 + f 2 + f 3 + f 4) - 0.000186004353000004 * H N ≤ Book52.sift N ordinary
  flagged : ∀ {k : ℕ} {s : Finset (Finset ℕ)} {c : ℝ} {D : Finset ℕ → ℝ},
    0.079899 ≤ c → c ≤ ordinary →
    (∀ t ∈ s, ∃ l, t ∈ eligible N l) → (∀ t ∈ s, t.card = k) →
    (∀ t ∈ s, (modulus t:ℝ) * level N c (D t) ≤ (N:ℝ)^(0.499899:ℝ)) → ∀ up : Finset ℕ → Bool,
    (∑ t ∈ s, |test (up t) N (modulus t) c (D t) (realAP N) -
      price (up t) N (modulus t) c (D t) (T09.X N)|) ≤ f k

section Flags
open Kernel53 Scheme53 Ideal53 Ux17
theorem Schedule.bound (hf : Schedule N f)
    (hl : 0.079899 ≤ c) (hc : c ≤ ordinary)
    (hs : ∀ t ∈ s, ∃ l, t ∈ eligible N l) (hk : ∀ t ∈ s, t.card = k)
    (hu : ∀ t ∈ s, (modulus t:ℝ) * level N c (D t) ≤ (N:ℝ)^(0.499899:ℝ)) (up : Bool) :
    (∑ t ∈ s, |test up N (modulus t) c (D t) (realAP N) -
      price up N (modulus t) c (D t) (T09.X N)|) ≤ f k :=
  hf.flagged hl hc hs hk hu (fun _ => up)

theorem Schedule.first_three (hf : Schedule N f)
    (hs : ∀ t ∈ s, ∃ l, t ∈ eligible N l)
    (hk : ∀ t ∈ s, 0 < t.card ∧ t.card ≤ 3)
    (hu : ∀ t ∈ s, (modulus t:ℝ) * level N ordinary (D t) ≤ (N:ℝ)^(0.499899:ℝ))
    (up : Finset ℕ → Bool) :
    (∑ t ∈ s, |test (up t) N (modulus t) ordinary (D t) (realAP N) -
      price (up t) N (modulus t) ordinary (D t) (T09.X N)|) ≤
      f 1 + f 2 + f 3 := by
  let S (i : ℕ) := s.filter fun t => t.card = i
  let g (t : Finset ℕ) := |test (up t) N (modulus t) ordinary (D t) (realAP N) -
      price (up t) N (modulus t) ordinary (D t) (T09.X N)|
  have h (i : ℕ) : (∑ t ∈ S i, g t) ≤ f i :=
    hf.flagged (by norm_num [ordinary]) le_rfl (fun t ht => hs t (mem_filter.mp ht).1)
      (fun _ ht => (mem_filter.mp ht).2) (fun t ht => hu t (mem_filter.mp ht).1) up
  have hd (i j : ℕ) (h : i ≠ j) : Disjoint (S i) (S j) :=
    disjoint_left.mpr fun _ a b => h ((mem_filter.mp a).2.symm.trans (mem_filter.mp b).2)
  have hu' : S 1 ∪ S 2 ∪ S 3 = s := by
    ext t
    simp only [S,mem_union,mem_filter]
    constructor
    · rintro ((⟨h,_⟩|⟨h,_⟩)|⟨h,_⟩) <;> exact h
    intro ht
    have := hk t ht
    simp only [ht,true_and]
    omega
  have a := add_le_add (add_le_add (h 1) (h 2)) (h 3)
  rw [← sum_union (hd 1 2 (by decide)),← sum_union
    (disjoint_union_left.mpr ⟨hd 1 3 (by decide),hd 2 3 (by decide)⟩),hu'] at a
  exact a

end Flags

theorem schedule (hn : threshold ≤ N) (he : Even N) : ∃ f, Schedule N f := by
  have hp := P13.hpos (above hn)
  have plain (hb : totalErr N ≤ 0.000186004353 * H N) : ∃ f, Schedule N f := by
    refine ⟨fun k => 1.00000000000001 * A79N16.fee N k,
      fun k => mul_nonneg (by norm_num) (A79N16.fee_nn N k), ?_, ?_, ?_⟩
    · linarith only [hb,hp,A79N16.split_error N]
    · linarith only [hb,hp,A79N16.split_marked N,R70A12.marked_le N,A78N17.root_lower hn he]
    · intro k s c D hl hc hs hk hu up
      exact A79N16.flagged hn he hl hc hs hk hu up
  by_cases h : ∃ p z, Page81.Candidate N p z
  · obtain ⟨p,z,hc⟩ := h
    obtain ⟨Y,hy,hb⟩ := Floor82.corrected hn he hc
    by_cases hs : p.1.primeFactors ⊆ small N ordinary
    · have hd := (A80N05.active_real he (mem_filter.mp (mem_filter.mp hc.1).1).1
        (mem_filter.mp hc.1).2).1
      have hx : 10^20 ≤ p.1 := le_trans (by norm_num : (10:ℕ)^20 ≤ 10^100) (Page81.large hn hc)
      have hq : modulus p.1.primeFactors = p.1 := Nat.prod_primeFactors_of_squarefree hd
      have hM : Bias79.Model N p.1.primeFactors Y := ⟨hs,by rwa [hq],hy⟩
      have hpart := partition N p.1.primeFactors Y
      rw [hq] at hpart
      have hm : Bias79.hard N p.1 Y ≤ Bias79.error N p.1 Y :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => abs_nonneg _
      have hx100 : 10^100 ≤ modulus p.1.primeFactors := by rw [hq];exact Page81.large hn hc
      have hroot := root_lower hn he hM hx100
      rw [hq] at hroot
      refine ⟨fun k => 1.00000000000001 * residual N p.1.primeFactors Y k + 0.000000000005889 * H N,
        fun k => add_nonneg (mul_nonneg (by norm_num) (sum_nonneg fun _ _ => abs_nonneg _))
          (mul_nonneg (by norm_num) hp.le), ?_, ?_, ?_⟩
      · linarith only [hb,hp,hpart,hm]
      · linarith only [hb,hp,hpart,hm,hroot]
      · intro k s c D hl hc hs hk hu up
        exact corrected hn he hM hx100 hl hc hs hk hu up
    exact plain (by linarith only [hb,Conductor79.outside hn he hs Y])
  exact plain (by linarith only [hp,Floor82.plain_error hn he (.inl ⟨h,rfl⟩)])

#print axioms schedule

section Applications
open private Article169.A79N16.bag_card Article169.A79N16.card00i from A79N16
theorem fourth (hn : threshold ≤ N) (he : Even N) (hf : Schedule N f) :
    Quartic70.fourth N ≤ 0.0018127252336441469372391 * H N +
      f 4 := by
  rw [Quartic70.fourth, Quartic70.anchor_eq]
  have hc : (0.079899:ℝ) ≤ ordinary := by norm_num [ordinary]
  have h := hf.bound (s := Quartic70.window N) (D := BE07.radius N) (k := 4)
    le_rfl hc (fun _ ht ↦ Quartic70.eligible hn ht)
    (fun _ ht => (mem_powersetCard.mp ht).2) (fun _ ht ↦ Quartic70.support hn ht) true
  refine le_trans ?_ (add_le_add (QuarticEnvelope74.price hn he) h)
  rw [← sum_add_distrib]
  refine sum_le_sum fun t _ => (Cut70.monotone N _ hc).trans
    ((Test53.tests hn he (by norm_num : (0:ℝ) < 0.079899) _ (BE07.radius N t)).2.trans ?_)
  rw [add_comm,← sub_le_iff_le_add]
  exact le_abs_self _

section Anchors
open Anchor57 BM19
open private Article169.B76N04.err Article169.B76N04.point_lower from B76N04
open private Article169.R70A14.lowerSum from R70A14
open private Article169.BM15.discrepancy Article169.BM15.weighted from Route57.M15
open private Article169.R70A13.bag_label Article169.R70A13.compare_unit from R70A13
open private Article169.A76N04.combined_model from A76N04

private theorem one_error (hn : threshold ≤ N) (hf : Schedule N f) :
    (∑ r ∈ J12a.band N 0, Article169.B76N04.err N r) ≤
      f 1 := by
  let S := (J12a.band N 0).image fun r => ({r} : Finset ℕ)
  let D := fun t : Finset ℕ => BL18.radius N (modulus t)
  have h : (∑ t ∈ S, Article169.B76N04.err N (modulus t)) ≤
      f 1 := by
    refine hf.bound (s := S) (D := D) (by norm_num [ordinary]) le_rfl ?_ ?_ ?_ false
    · intro t ht
      obtain ⟨r,hr,rfl⟩ := mem_image.mp ht
      exact ⟨[0],(BL03.singleton_mem hn (by decide : 0 < 16)).mpr hr⟩
    · intro t ht
      obtain ⟨r,_,rfl⟩ := mem_image.mp ht
      exact card_singleton _
    · intro t ht
      obtain ⟨r,hr,rfl⟩ := mem_image.mp ht
      simpa only [D,modulus,prod_singleton] using BD19.admissible hn r (mem_filter.mp hr).1
  have hi : Set.InjOn (fun r => ({r} : Finset ℕ)) ↑(J12a.band N 0) :=
    fun _ _ _ _ e => singleton_injective e
  unfold S at h
  rw [sum_image hi] at h
  simpa only [modulus,prod_singleton] using h

theorem anchors (hn : threshold ≤ N) (he : Even N) (hf : Schedule N f) :
    BE11.base N * 0.18684061607285451 - f 1 ≤
      J12a.bandCount N 0 := by
  have hb : 0 ≤ BE11.base N :=
    mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  rw [Band55.count_band]
  refine (sub_le_sub (mul_le_mul_of_nonneg_left (Article169.R70A14.lowerSum hn) hb)
    (one_error hn hf)).trans ?_
  rw [mul_sum,← sum_sub_distrib]
  exact sum_le_sum fun _ hr => Article169.B76N04.point_lower hn he hr

private theorem shared_error (hn : threshold ≤ N) (hf : Schedule N f) :
    orient N ≤ f 2 ∧
    (∑ i ∈ range 16, ∑ z ∈ pairs N i, Article169.BM15.discrepancy N {z.1,z.2}) ≤
      2 * f 2 - orient N := by
  have hd : (↑(range 16) : Set ℕ).PairwiseDisjoint (bag N) := by
    intro i hi j hj hij
    refine disjoint_left.mpr fun t ht ht' ↦ hij ?_
    have a := Article169.R70A13.bag_label hn (mem_range.mp hi) ht
    have b := Article169.R70A13.bag_label hn (mem_range.mp hj) ht'
    simpa using a.symm.trans b
  have h : (∑ t ∈ (range 16).biUnion (bag N), Article169.BM15.discrepancy N t) ≤
      f 2 := by
    refine hf.bound (D := BE07.radius N) (by norm_num [ordinary]) le_rfl ?_ ?_ ?_ true
    · intro t ht
      obtain ⟨i,hi,ht⟩ := mem_biUnion.mp ht
      exact ⟨[0,i],BM06.eligible hn (mem_range.mp hi) ht⟩
    · intro t ht
      obtain ⟨i,hi,ht⟩ := mem_biUnion.mp ht
      exact Article169.A79N16.bag_card hn (mem_range.mp hi) ht
    · intro t ht
      obtain ⟨i,hi,ht⟩ := mem_biUnion.mp ht
      exact BM15.support hn (mem_range.mp hi) ht
  rw [sum_biUnion hd] at h
  have ho : orient N ≤ f 2 := by
    refine le_trans ?_ h
    refine sum_le_sum fun i _ => ?_
    split
    · exact sum_nonneg fun _ _ => abs_nonneg _
    · exact le_rfl
  refine ⟨ho,?_⟩
  rw [le_sub_iff_add_le, orient, ← sum_add_distrib]
  refine le_trans (b := 2 * ∑ i ∈ range 16, ∑ t ∈ bag N i, Article169.BM15.discrepancy N t)
    ?_ (by linarith only [h])
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  split
  · rw [add_zero]
    exact Article169.BM15.weighted N i (Article169.BM15.discrepancy N) (fun _ => abs_nonneg _)
  · next hi =>
    rw [bag,sum_image (R70A01.pair_inj hi),two_mul]

theorem pair_bound (hn : threshold ≤ N) (he : Even N) (hf : Schedule N f) :
    (∑ i ∈ range 16, R66A11.debit N i) ≤
      BE11.base N * 0.139869777641510 + (2 * f 2 - orient N) := by
  have hb : 0 ≤ BE11.base N :=
    mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  refine le_trans (sum_le_sum fun i hi ↦ Article169.R70A13.compare_unit hn he (mem_range.mp hi)) ?_
  rw [sum_add_distrib,← mul_sum]
  exact add_le_add (mul_le_mul_of_nonneg_left (Article169.A76N04.combined_model hn) hb) (shared_error hn hf).2

open Base59 Finish67
open private Article169.Recovery67.active_extra from Recovery67
theorem clean_lower (hn : threshold ≤ N) (he : Even N) (hf : Schedule N f) :
    0.04697083843134451 * BE11.base N - f 1 - 2 * f 2 + orient N - 2 * (H N / 10^150) ≤
      ∑ p ∈ Base57.clean N, R66A11.net N p := by
  have hsub : Base57.clean N ⊆ V20.survivors N := inter_subset_left
  have h := sum_le_sum (s := V20.survivors N \ Base57.clean N) fun p _ => R66A11.net_le_one N p
  rw [sum_sdiff_eq_sub hsub,R66A11.identity,sum_const,nsmul_eq_mul,mul_one] at h
  linarith only [h,anchors hn he hf,pair_bound hn he hf,BN09.exceptional_card hn]

/-- Use the full lower mass after debiting the pairs, retaining the
logarithmic contribution from R71A08. -/
theorem normalized_lower (hn : threshold ≤ N) (he : Even N) (hf : Schedule N f) :
    0.606033677347326 * H N + 0.606033677346720 * (H N / log N) -
      f 1 - 2 * f 2 + orient N + 198 * (H N / 10^150) <
      ∑ p ∈ Base57.clean N, R66A11.net N p := by
  have hb : 12.9023389317 * (H N + 0.999999999999 * (H N / log N)) ≤ BE11.base N :=
    R71A08.base_tight hn he
  have hp := P13.hpos (above hn)
  linarith only [clean_lower hn he hf,hb,hp,div_nonneg hp.le (log_natCast_nonneg N)]

theorem positive (hn : threshold ≤ N) (he : Even N) (hf : Schedule N f) :
    0.606033677347326 * H N + 0.606033677346720 * (H N / log N) + 0.6 * Base58.triples N - f 1 - 2 * f 2 + orient N +
      (∑ p ∈ Base57.clean N, Recovery67.extra N p) < ((BQ19.positive N).card:ℝ) := by
  have hc := Coupled69.clean hn
  rw [BP14.cleanTriples] at hc
  simp only [Recovery67.extra,sum_sub_distrib,← mul_sum]
  linarith only [hc,normalized_lower hn he hf,R66A11.accounting N]

theorem short_raw (hn : threshold ≤ N) (he : Even N) (hf : Schedule N f) :
    0.606033677347326 * H N + 0.606033677346720 * (H N / log N) + 0.6 * Base58.triples N - f 1 - 2 * f 2 + orient N - Finish67.charge N <
      ((Band59.short N).card:ℝ) := by
  have h := positive hn he hf
  have hd : Disjoint (active N 3) (active N 4) := by
    refine disjoint_left.mpr fun p hp hq ↦ ?_
    have h3 := (mem_filter.mp hp).2
    have h4 := (mem_filter.mp hq).2
    omega
  have hs (j : ℕ) : active N j ⊆ Base57.clean N := fun _ hp ↦
    (mem_filter.mp (mem_filter.mp (R64A06.active_positive hp)).1).1
  rw [Finish67.charge,spill,sum_sdiff_eq_sub (union_subset (hs 3) (hs 4)),sum_union hd,
    Article169.Recovery67.active_extra hn,Article169.Recovery67.active_extra hn]
  linarith only [h,BQ19.support_card hn]

end Anchors
open private Article169.A77N16.loss_nn from A77N16
open private Article169.A77N13.third Article169.A77N13.fourth Article169.A77N13.fifth from A77N13
open private Article169.A78N16.mixed_exact from A78N16
open private Article169.BQ14.rows Article169.BQ14.pack Article169.BQ14.first
  Article169.BQ14.side_sub Article169.BQ14.moment Article169.BQ14.transpose from Route60.Q14
open private Article169.Next75A19.marked Article169.Next75A19.subset
  Article169.Next75A19.prices Article169.Next75A19.sub Article169.Next75A19.dis from Next75A19
open private Article169.A77N16.shared Article169.A77N16.loss Article169.A77N16.raw
  Article169.A77N16.exact0 Article169.A77N16.shared_nn Article169.A77N16.separated
  Article169.A77N16.separate0 Article169.A77N16.join Article169.A77N16.Good
  Article169.A77N16.good3 Article169.A77N16.early_good from A77N16
open private Article169.A76N13.family Article169.A76N13.valid from A76N13
open private Article169.Dual69.early from Dual69
open private Article169.R71A12.family Article169.R71A12.subset from R71A12
open private Article169.BQ14.apart from Route60.Q14
open private Article169.BQ13.bands_disjoint from Route60.Q13

theorem lower011 (hn : threshold ≤ N) (he : Even N) (hf : Schedule N f) :
    0.002009511266547 * (H N + 0.99999999999 * (H N / log N)) -
      f 3 < Fine66.tri N 0 1 := by
  have h := Article169.A77N16.early_good hn (Article169.Next75A19.subset N)
  have herr : (∑ t ∈ Article169.Next75A19.marked N, BG08.loss N (BE07.radius N) t) ≤
      f 3 :=
    hf.bound (D := BE07.radius N) (by norm_num [ordinary]) le_rfl h.1
      (fun _ ht => (mem_powersetCard.mp (Article169.Next75A19.subset N ht)).2) h.2 false
  change _ < Article169.BQ14.moment N (J12a.band N 0) (J12a.band N 1)
  rw [Article169.BQ14.transpose (Article169.BQ14.first N)
    ((Article169.Next75A19.sub N).trans (Article169.BQ14.side_sub N)) (Article169.Next75A19.dis N)]
  refine lt_of_lt_of_le ((sub_lt_sub_right (Article169.Next75A19.prices hn he)
    (f 3)).trans_le (sub_le_sub_left herr _)) ?_
  rw [← sum_sub_distrib]
  refine sum_le_sum fun t _ ↦ le_trans ?_
    (Test53.tests hn he (by norm_num [ordinary] : 0 < ordinary) (modulus t) (BE07.radius N t)).1
  rw [BG08.loss,sub_le_comm,abs_sub_comm]
  exact le_abs_self _

theorem lower_error (hn : threshold ≤ N) (hf : Schedule N f) :
    Article169.A77N16.shared N + Article169.A77N16.loss N (Triple67.window N) ≤ f 3 := by
  have hd (i : ℕ) (hi : 3 ≤ i) : Disjoint (Article169.R71A12.family N)
      (Article169.A76N13.family N i) := by
    refine Article169.A77N16.separated (Article169.BQ14.apart N).symm ?_
    refine disjoint_left.mpr fun q h g => ?_
    have hx := (mem_filter.mp (mem_sdiff.mp h).1).2
    have hy := (mem_filter.mp g).2
    omega
  have hh (i j : ℕ) (hi : i ≠ 0) (h : i ≠ j) : Disjoint (Article169.A76N13.family N i)
      (Article169.A76N13.family N j) :=
    Article169.A77N16.separated (Article169.BQ13.bands_disjoint hi) (Article169.BQ13.bands_disjoint h)
  have hz (i : ℕ) (hi : i ≠ 0) : Disjoint (Article169.A76N13.family N i) (Triple67.window N) :=
    Article169.A77N16.separate0 (Article169.BQ13.bands_disjoint hi)
  have hz' : Disjoint (Article169.R71A12.family N) (Triple67.window N) :=
    Article169.A77N16.separate0 (Article169.BQ14.apart N).symm
  have d4 := disjoint_union_left.mpr ⟨hd 4 (by decide),hh 3 4 (by decide) (by decide)⟩
  have d5 := disjoint_union_left.mpr ⟨disjoint_union_left.mpr
    ⟨hd 5 (by decide),hh 3 5 (by decide) (by decide)⟩,hh 4 5 (by decide) (by decide)⟩
  have d0 := disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨disjoint_union_left.mpr
    ⟨hz',hz 3 (by decide)⟩,hz 4 (by decide)⟩,hz 5 (by decide)⟩
  have h4 : Article169.A77N16.Good N (Article169.A76N13.family N 4) := Article169.A76N13.valid hn (Or.inl rfl)
  have h5 : Article169.A77N16.Good N (Article169.A76N13.family N 5) := Article169.A76N13.valid hn (Or.inr rfl)
  have h0 : Article169.A77N16.Good N (Triple67.window N) := Article169.A77N16.early_good hn (fun _ h => Article169.Dual69.early h)
  have h := Article169.A77N16.join (Article169.A77N16.join (Article169.A77N16.join (Article169.A77N16.join (Article169.A77N16.early_good hn (Article169.R71A12.subset N)) (Article169.A77N16.good3 hn)) h4) h5) h0
  unfold Article169.A77N16.shared Article169.A77N16.loss
  rw [← sum_union (hd 3 (by decide)),← sum_union d4,← sum_union d5,← sum_union d0]
  refine hf.bound (D := BE07.radius N) (by norm_num [ordinary]) le_rfl h.1 ?_ h.2 false
  intro t ht
  rcases mem_union.mp ht with ht | ht
  · rcases mem_union.mp ht with ht | ht
    · rcases mem_union.mp ht with ht | ht
      · rcases mem_union.mp ht with ht | ht
        · exact (mem_powersetCard.mp (Article169.R71A12.subset N ht)).2
        · exact Article169.A79N16.card00i (by decide : 3 ≠ 0) ht
      · exact Article169.A79N16.card00i (by decide : 4 ≠ 0) ht
    · exact Article169.A79N16.card00i (by decide : 5 ≠ 0) ht
  · exact (mem_powersetCard.mp (Article169.Dual69.early ht)).2


/-- The measured losses of the two inner strips can use the very same
rank-two budget even though their radii differ from the panel radii. -/
private theorem inner (hn : threshold ≤ N) (hf : Schedule N f) {j : ℕ}
    (hj : j = 1 ∨ j = 2) : Anchor57.loss N j ≤ f 2 := by
  have hj' : j < 16 := by omega
  rw [show Anchor57.loss N j = ∑ t ∈ Anchor57.bag N j, Anchor57.err N j t by
    rw [Anchor57.bag,sum_image (R70A01.pair_inj (show j ≠ 0 by omega))]
    rfl]
  exact hf.bound (D := fun _ => Anchor57.levelD N j) (by norm_num [ordinary]) le_rfl
    (fun _ ht => ⟨[0,j],BM06.eligible hn hj' ht⟩)
    (fun _ ht => Article169.A79N16.bag_card hn hj' ht)
    (fun _ ht => BM07.size hn hj' ht) true

open private Article169.A81N16.priced Article169.A81N16.paid Article169.A81N16.strip_data
  Article169.A81N16.pair_price Article169.A81N16.left_short from A81N16
open private Article169.A80N14.Exclusion.aggregate from A80N14
open private Article169.A79N08.early_price from A79N08
open A80N14.Exclusion (released)
open Window78 (cost credit shortCredit shortNet)
open A81N16 (kept)

private theorem panel (hn : threshold ≤ N) (hf : Schedule N f) :
    Article169.A81N16.paid N + (41/1698) * Anchor57.loss N 1 ≤
      orient N + 0.593 * f 2 := by
  have hc : 0 ≤ B76N08.error N := sum_nonneg fun _ _ => abs_nonneg _
  unfold Article169.A81N16.paid
  linarith only [Article169.A81N16.strip_data hn,Article169.A79N08.early_price N,
    A79N08.early_nn N,hc,A79N08.err_nn N 0.216 0.22975,(shared_error hn hf).1,
    inner hn hf (Or.inl rfl : 1 = 1 ∨ 1 = 2),inner hn hf (Or.inr rfl : 2 = 1 ∨ 2 = 2),hf.nn 2]

/-- Use the A80 exclusion before the mark errors have been multiplied
out. The raw fourth moment therefore costs only its own rank. -/
theorem raw (hn : threshold ≤ N) (he : Even N) (hf : Schedule N f) :
    0.60745515064932234 * H N + 0.61495043238485576 * (H N / log N) +
      3 * Base58.triples N - (f 1 + 2.593*f 2 + 0.00003*f 3 + 4*f 4) -
      0.6142 * Article169.A77N16.shared N - Short76.cost N + A78N16.rebate N +
      Article169.A81N16.paid N + released N < ((Band59.short N).card:ℝ) := by
  have ha := short_raw hn he hf
  unfold Finish67.charge at ha
  unfold Short76.cost Count75.cost Rank75.credit
  have hq := div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)
  have h3 := Article169.A77N13.third hn he
  have h4 := Article169.A77N13.fourth hn he
  have h5 := Article169.A77N13.fifth hn he
  change _ ≤ _ + Article169.A77N16.loss N (Article169.A76N13.family N 3) at h3
  change _ ≤ _ + Article169.A77N16.loss N (Article169.A76N13.family N 4) at h4
  change _ ≤ _ + Article169.A77N16.loss N (Article169.A76N13.family N 5) at h5
  unfold Article169.A77N16.shared
  linarith only [ha,Article169.A80N14.Exclusion.aggregate hn,Article169.A78N16.mixed_exact hn he,h3,h4,h5,
    Article169.A77N16.loss_nn N (Article169.A76N13.family N 3),
    Article169.A77N16.loss_nn N (Article169.A76N13.family N 4),
    Article169.A77N16.loss_nn N (Article169.A76N13.family N 5),lower011 hn he hf,
    fourth hn he hf,Article169.A81N16.priced hn he,panel hn hf,P13.hpos (above hn),hq]

open private Article169.BE15.level_lt from Route56.E15

private theorem single_le (hn : threshold ≤ N) (hf : Schedule N f) :
    A78N17.singleCost N ≤ f 1 := by
  let S := (G19.late N).image fun q => ({q} : Finset ℕ)
  have h := hf.bound (s := S) (D := BE07.radius N) (k := 1) (by norm_num [ordinary]) le_rfl
    (by
      intro t ht
      obtain ⟨q,hq,rfl⟩ := mem_image.mp ht
      exact ⟨[Tables.level N q],(BL03.singleton_mem hn (Article169.BE15.level_lt hn hq)).mpr
        (mem_filter.mpr ⟨hq,rfl⟩)⟩)
    (by
      intro t ht
      obtain ⟨q,_,rfl⟩ := mem_image.mp ht
      exact card_singleton _)
    (by
      intro t ht
      obtain ⟨q,hq,rfl⟩ := mem_image.mp ht
      rw [BE07.radius,show modulus {q} = q by simp [modulus]]
      exact BD19.admissible hn _ hq) true
  unfold S at h
  rw [sum_image (by intro a _ b _ hab; simpa using hab)] at h
  refine le_trans ?_ h
  unfold A78N17.singleCost
  refine sum_le_sum fun q _ => ?_
  rw [BE07.radius,show modulus {q} = q by simp [modulus]]
  exact le_rfl

open private Article169.BG17.fits from Route57.G17
open Duo55

def pairs (N : ℕ) := max (orient N) (A78N15.pairBudget N)

def triples (N : ℕ) := max (Next75A17.tripleErr N)
  (Article169.A77N16.shared N + Article169.A77N16.loss N (Triple67.window N))

theorem pairs_le (hn : threshold ≤ N) (hf : Schedule N f) : pairs N ≤ f 2 := by
  refine max_le (shared_error hn hf).1 ?_
  exact hf.bound (s := duo N) (D := BE07.radius N) (by norm_num [ordinary]) le_rfl
    (fun _ ht => BD08.fits_some hn ht) (fun _ ht => (mem_powersetCard.mp ht).2)
    (fun _ ht => BE07.support hn ht) true

theorem triples_le (hn : threshold ≤ N) (hf : Schedule N f) : triples N ≤ f 3 := by
  refine max_le ?_ (lower_error hn hf)
  refine hf.bound (s := (early N).powersetCard 3) (D := BE07.radius N)
    (by norm_num [ordinary]) le_rfl ?_ (fun _ ht => (mem_powersetCard.mp ht).2)
    (fun _ ht => BG17.support hn ht) true
  intro t ht
  obtain ⟨l,_,hl⟩ := Article169.BG17.fits hn ht
  exact ⟨l,hl⟩

/-- A simultaneous numerical bound for the two directions at rank three,
the observed excess of the reduced-cutoff quartic and both lower ranks. -/
theorem rank34 (hn : threshold ≤ N) (he : Even N) :
    A78N17.singleCost N + pairs N +
      max (triples N) (0.002009511266547 * (H N + 0.99999999999 * (H N / log N)) -
        Fine66.tri N 0 1) +
      max 0 (Quartic70.fourth N - 0.0018127252336441469372391 * H N) ≤
      0.000186004353000004 * H N := by
  obtain ⟨f,hf⟩ := schedule hn he
  refine le_trans (add_le_add (add_le_add (add_le_add (single_le hn hf) (pairs_le hn hf))
    (max_le (triples_le hn hf) ?_)) (max_le (hf.nn 4) ?_)) hf.cap
  · linarith only [lower011 hn he hf]
  · linarith only [fourth hn he hf]

/-- Spare multiplicities after pricing the quartic term at four
and the signed root at minus one on the fourth layer. -/
def saved (N : ℕ) := 2 * A78N17.singleCost N + 0.407 * pairs N + 0.99997 * triples N

theorem saved_nn (N : ℕ) : 0 ≤ saved N := by
  have hs : 0 ≤ A78N17.singleCost N := sum_nonneg fun _ _ => abs_nonneg _
  have hp : 0 ≤ pairs N := (A79N16.orient_nn N).trans (le_max_left _ _)
  have ht : 0 ≤ triples N := (A78N15.tripleBudget_nn N).trans (le_max_left _ _)
  unfold saved
  positivity

theorem saved_le (hn : threshold ≤ N) (hf : Schedule N f) :
    saved N ≤ 2 * f 1 + 0.407 * f 2 + 0.99997 * f 3 := by
  unfold saved
  linarith only [single_le hn hf,pairs_le hn hf,triples_le hn hf]

#print axioms rank34

theorem short (hn : threshold ≤ N) (he : Even N) :
    0.0016939372473823 * H N + 0.63745000412080076 * (H N / log N) -
      shortNet N + A79N08.shortChoice N + kept N + saved N < ((Band59.short N).card:ℝ) := by
  obtain ⟨f,hf⟩ := schedule hn he
  have hp := P13.hpos (above hn)
  unfold shortNet shortCredit A78N16.saved kept
  linarith only [raw hn he hf,Article169.A77N16.exact0 hn he,Article169.A77N16.shared_nn N,
    lower_error hn hf,Article169.A81N16.left_short hn he,saved_le hn hf,hf.cap,hf.nn 1,hf.nn 2,hf.nn 3,
    hp,div_nonneg hp.le (log_natCast_nonneg N)]

#print axioms raw
#print axioms short
end Applications

-- Use the mixed A79 labels, now priced together with the root term.
open Finset Sift Base57 BQ16 Anchor57 Charge55 Filter
open Real Base60 GoldbachBelowTwo.Sieve
open A79N04.Estimate (newFee signedPick ids)
open private Article169.A79N04.Estimate.cell Article169.A79N04.Estimate.cell_key Article169.A79N04.Estimate.cell_sum Article169.A79N04.Estimate.two Article169.A79N04.Estimate.three Article169.A79N04.Estimate.idx Article169.A79N04.Estimate.support Article169.A79N04.Estimate.signed_rows from A79N04
open A78N17 (singleCost plus00)
open private Article169.A77N04.coreFee Article169.A77N04.tailFee Article169.A77N04.tail_nn
  Article169.A77N04.early_pairs Article169.A77N04.innerRows Article169.A77N04.cell
  Article169.A77N04.cell_key Article169.A77N04.cell_sum Article169.A77N04.support
  Article169.A77N04.up Article169.A77N04.levy Article169.A77N04.mixed
  Article169.A77N04.two Article169.A77N04.three from A77N04
open private Article169.R66A14.ids Article169.R66A14.idx from R66A14
open private Article169.BE15.level_lt from Route56.E15
open private Article169.Next75A17.price00 Article169.Next75A17.fee from Next75A17
open private Article169.A77N17.root_lower from A77N17
section Joint
open Duo55 Kernel53 Scheme53 Ideal53
open private Article169.BG17.fits from Route57.G17
open private Article169.Next75A17.mixed_abs_sum from Next75A17
local notation "labels" => Article169.R66A14.ids

open private Article169.A79N13.pure00 Article169.A79N13.inner Article169.A79N13.levy
  Article169.A79N13.price00 from A79N13
open private Article169.BP12.sub from Route59.P12
open A79N13 (sideErr)

theorem joint (hn : threshold ≤ N) (hf : Schedule N f) :
    singleCost N + (Article169.A79N13.pure00 N + sideErr N + Next75A17.tripleErr N + Article169.A77N04.tailFee N + newFee N) ≤ (f 1 + f 2 + f 3) := by
  let old := Article169.A77N04.innerRows N ∪ (labels).biUnion (Article169.A77N04.cell N)
  let U := old ∪ ids.biUnion (Article169.A79N04.Estimate.cell N)
  have dp : (↑ids : Set ℕ).PairwiseDisjoint (Article169.A79N04.Estimate.cell N) := by
    refine Finset.pairwiseDisjoint_iff.mpr ?_
    rintro i hi j _ ⟨t,ht⟩
    obtain ⟨ha,hb⟩ := mem_inter.mp ht
    obtain ⟨q,hq,hlev⟩ := (Article169.A79N04.Estimate.cell_key hn ha).1
    have h := (Article169.A79N04.Estimate.cell_key hn hb).2 q hq
    have hi' := Article169.A79N04.Estimate.idx hi
    omega
  have dd : Disjoint old (ids.biUnion (Article169.A79N04.Estimate.cell N)) := by
    refine disjoint_left.mpr fun t ha hb ↦ ?_
    obtain ⟨i,hi,ht⟩ := mem_biUnion.mp hb
    obtain ⟨q,hq,hlev⟩ := (Article169.A79N04.Estimate.cell_key hn ht).1
    have hi' := Article169.A79N04.Estimate.idx hi
    rcases mem_union.mp ha with h|h
    · have hsub : t ⊆ early N := by
        rcases mem_union.mp h with h|h <;> exact (mem_powersetCard.mp h).1
      have ht' := (mem_filter.mp (hsub hq)).2
      omega
    obtain ⟨j,hj,ha⟩ := mem_biUnion.mp h
    have h := (Article169.A77N04.cell_key ha).2 q hq
    have hj' := Article169.R66A14.idx hj
    omega
  have hd : Disjoint (Article169.A77N04.innerRows N) ((labels).biUnion (Article169.A77N04.cell N)) := by
    refine disjoint_left.mpr fun t ha hb ↦ ?_
    obtain ⟨i,hi,ht⟩ := mem_biUnion.mp hb
    obtain ⟨q,hq,hlev⟩ := (Article169.A77N04.cell_key ht).1
    have hsub : t ⊆ early N := by
      rcases mem_union.mp ha with h|h <;> exact (mem_powersetCard.mp h).1
    exact (Article169.R66A14.idx hi).1.not_gt (hlev ▸ (mem_filter.mp (hsub hq)).2)
  have hp : (↑labels : Set ℕ).PairwiseDisjoint (Article169.A77N04.cell N) := by
    refine Finset.pairwiseDisjoint_iff.mpr ?_
    rintro i hi j _ ⟨t,ht⟩
    obtain ⟨ha,hb⟩ := mem_inter.mp ht
    obtain ⟨q,hq,hlev⟩ := (Article169.A77N04.cell_key ha).1
    have h := (Article169.A77N04.cell_key hb).2 q hq
    have hi' := Article169.R66A14.idx hi
    omega
  have info (t : Finset ℕ) (ht : t ∈ U) :
      0 < t.card ∧ (∃ l, t ∈ eligible N l) ∧
      (modulus t:ℝ) * level N ordinary (BE07.radius N t) ≤ (N:ℝ)^(0.499899:ℝ) := by
    rcases mem_union.mp ht with h|h
    case inr =>
      obtain ⟨i,hi,hit⟩ := mem_biUnion.mp h
      exact Article169.A79N04.Estimate.support hn hi hit
    rcases mem_union.mp h with h|h
    · rcases mem_union.mp h with h|h
      · exact ⟨by rw [(mem_powersetCard.mp h).2]; decide,BD08.fits_some hn h, BE07.support hn h⟩
      obtain ⟨l,_,hl⟩ := Article169.BG17.fits hn h
      exact ⟨by rw [(mem_powersetCard.mp h).2]; decide, ⟨l,hl⟩, BG17.support hn h⟩
    obtain ⟨i,hi,hit⟩ := mem_biUnion.mp h
    exact Article169.A77N04.support hn hi hit
  let A := (G19.late N).image fun q ↦ ({q} : Finset ℕ)
  let flag (t : Finset ℕ) := if t.card = 1 then true else if t ∈ (BP12.middle N).powersetCard 2 then true else Article169.A77N04.up t
  have nd (t : Finset ℕ) (ht : t ∈ U) : t.card ≠ 1 := by
    rcases mem_union.mp ht with ha|ha
    case inr =>
      obtain ⟨i,hi,hit⟩ := mem_biUnion.mp ha
      rcases mem_union.mp hit with h|h
      · rw [Article169.A79N04.Estimate.two h]; decide
      · rw [Article169.A79N04.Estimate.three hn hi h]; decide
    rcases mem_union.mp ha with ha|ha
    · rcases mem_union.mp ha with h|h
      · rw [(mem_powersetCard.mp h).2]; decide
      · rw [(mem_powersetCard.mp h).2]; decide
    obtain ⟨i,hi,hit⟩ := mem_biUnion.mp ha
    rcases mem_union.mp hit with h|h
    · rw [Article169.A77N04.two h]; decide
    · rw [Article169.A77N04.three hi h]; decide
  have ha : Disjoint A U := disjoint_left.mpr fun t h h' ↦ by
    obtain ⟨q,_,rfl⟩ := mem_image.mp h
    exact nd _ h' (card_singleton _)
  have jointInfo (t : Finset ℕ) (ht : t ∈ A ∪ U) :
      0 < t.card ∧ (∃ l, t ∈ eligible N l) ∧
      (modulus t:ℝ) * level N ordinary (BE07.radius N t) ≤ (N:ℝ)^(0.499899:ℝ) := by
    rcases mem_union.mp ht with h|h
    · obtain ⟨q,hq,rfl⟩ := mem_image.mp h
      refine ⟨by simp, ⟨[Tables.level N q], (BL03.singleton_mem hn (Article169.BE15.level_lt hn hq)).mpr
        (mem_filter.mpr ⟨hq,rfl⟩)⟩, ?_⟩
      rw [BE07.radius,show modulus {q} = q by simp [modulus]]
      exact BD19.admissible hn _ hq
    exact info t h
  have sz (t : Finset ℕ) (ht : t ∈ A ∪ U) : 0 < t.card ∧ t.card ≤ 3 := by
    refine ⟨(jointInfo t ht).1,?_⟩
    rcases mem_union.mp ht with ha|ha
    · obtain ⟨q,_,rfl⟩ := mem_image.mp ha
      simp
    rcases mem_union.mp ha with h|h
    case inr =>
      obtain ⟨i,hi,hit⟩ := mem_biUnion.mp h
      rcases mem_union.mp hit with h|h
      · rw [Article169.A79N04.Estimate.two h]; decide
      · rw [Article169.A79N04.Estimate.three hn hi h]
    rcases mem_union.mp h with h|h
    · rcases mem_union.mp h with ht|ht
      · rw [(mem_powersetCard.mp ht).2]; decide
      · rw [(mem_powersetCard.mp ht).2]
    obtain ⟨i,hi,hit⟩ := mem_biUnion.mp h
    rcases mem_union.mp hit with h|h
    · rw [Article169.A77N04.two h]; decide
    · rw [Article169.A77N04.three hi h]
  have h := hf.first_three (s := A ∪ U) (D := BE07.radius N)
    (fun t ht ↦ (jointInfo t ht).2.1) sz (fun t ht ↦ (jointInfo t ht).2.2) flag
  rw [sum_union ha] at h
  unfold A at h
  rw [sum_image (by intro a _ b _ hab; simpa using hab)] at h
  have hb' : singleCost N + (∑ t ∈ U, Article169.A79N13.levy N t) ≤
      (f 1 + f 2 + f 3) := by
    refine le_trans ?_ h
    · refine add_le_add (sum_le_sum fun q _ ↦ ?_) (sum_le_sum fun t ht ↦ ?_)
      · rw [show flag {q} = true by simp [flag],BE07.radius,show modulus {q} = q by simp [modulus]]
        exact le_rfl
      · simp only [flag,ite_eq_right (nd t ht),Article169.A79N13.levy]
        split <;> exact le_rfl
  clear h
  have h := hb'
  have h23 : Disjoint (duo N) ((early N).powersetCard 3) :=
    disjoint_left.mpr fun t h₂ h₃ ↦ by
      have := (mem_powersetCard.mp h₂).2
      have := (mem_powersetCard.mp h₃).2
      omega
  unfold U old at h
  rw [sum_union dd,sum_biUnion dp,sum_union hd,sum_biUnion hp,Article169.A77N04.innerRows,sum_union h23] at h
  refine le_trans (add_le_add le_rfl (add_le_add (add_le_add (add_le_add (Article169.A79N13.inner N) ?_) ?_) ?_)) h
  · refine sum_le_sum fun t ht ↦ ?_
    have hn2 : t ∉ (BP12.middle N).powersetCard 2 := fun h2 ↦ by
      have := (mem_powersetCard.mp ht).2
      have := (mem_powersetCard.mp h2).2
      omega
    rw [Article169.A79N13.levy,ite_eq_right hn2,Article169.A77N04.levy,
      show Article169.A77N04.up t = true by simp [Article169.A77N04.up,(mem_powersetCard.mp ht).2]]
    exact le_rfl
  · refine sum_le_sum fun i hi ↦ ?_
    refine le_trans (le_of_eq (Article169.A77N04.cell_sum N hi).symm) (sum_le_sum fun t ht ↦ ?_)
    have hn2 : t ∉ (BP12.middle N).powersetCard 2 := fun h2 ↦ by
      obtain ⟨q,hq,hlev⟩ := (Article169.A77N04.cell_key ht).1
      have hearly := (Article169.BP12.sub N) ((mem_powersetCard.mp h2).1 hq)
      exact (Article169.R66A14.idx hi).1.not_gt (hlev ▸ (mem_filter.mp hearly).2)
    rw [Article169.A79N13.levy,ite_eq_right hn2]
  refine sum_le_sum fun i hi ↦ ?_
  refine le_trans (Article169.A79N04.Estimate.cell_sum hn hi) (sum_le_sum fun t ht ↦ ?_)
  have hn2 : t ∉ (BP12.middle N).powersetCard 2 := fun h2 ↦ by
    obtain ⟨q,hq,hlev⟩ := (Article169.A79N04.Estimate.cell_key hn ht).1
    have hearly := (Article169.BP12.sub N) ((mem_powersetCard.mp h2).1 hq)
    have h1 := Article169.A79N04.Estimate.idx hi
    have h2 := (mem_filter.mp hearly).2
    omega
  rw [Article169.A79N13.levy,ite_eq_right hn2]
end Joint


-- The refined late partition needs its own injection. It is compared
-- with the preceding partition, never added to it.
section Fine
open Duo55 Kernel53 Scheme53 Ideal53
open private Article169.BG17.fits from Route57.G17
open private Article169.A79N13.pure00 Article169.A79N13.inner Article169.A79N13.levy from A79N13
open private Article169.BP12.sub from Route59.P12
open A79N13 (sideErr)
local notation "labels" => Article169.R66A14.ids
open private Article169.A80N04.cell Article169.A80N04.subQ Article169.A80N04.idx Article169.A80N04.panels_disjoint Article169.A80N04.cell_key Article169.A80N04.support Article169.A80N04.two Article169.A80N04.three Article169.A80N04.cell_sum from A80N04
theorem fine_joint (hn : threshold ≤ N) (hf : Schedule N f) :
    singleCost N + (Article169.A79N13.pure00 N + sideErr N + Next75A17.tripleErr N + Article169.A77N04.tailFee N + A80N04.newFee N) ≤ (f 1 + f 2 + f 3) := by
  let old := Article169.A77N04.innerRows N ∪ (labels).biUnion (Article169.A77N04.cell N)
  let U := old ∪ A80N04.ids.biUnion (Article169.A80N04.cell N)
  have dp : (↑A80N04.ids : Set ℕ).PairwiseDisjoint (Article169.A80N04.cell N) := by
    refine Finset.pairwiseDisjoint_iff.mpr ?_
    rintro i hi j hj ⟨t,ht⟩
    obtain ⟨ha,hb⟩ := mem_inter.mp ht
    obtain ⟨q,hq,hmem⟩ := (Article169.A80N04.cell_key hn ha).1
    have hlev := (mem_filter.mp (Article169.A80N04.subQ hn hi hmem)).2
    have hi' := Article169.A80N04.idx hi
    rcases (Article169.A80N04.cell_key hn hb).2 q hq with h|h
    · omega
    exact Finset.pairwiseDisjoint_iff.mp (Article169.A80N04.panels_disjoint hn) hi hj
      ⟨q,mem_inter.mpr ⟨hmem,h⟩⟩
  have dd : Disjoint old (A80N04.ids.biUnion (Article169.A80N04.cell N)) := by
    refine disjoint_left.mpr fun t ha hb ↦ ?_
    obtain ⟨i,hi,ht⟩ := mem_biUnion.mp hb
    obtain ⟨q,hq,hmem⟩ := (Article169.A80N04.cell_key hn ht).1
    have hlev := (mem_filter.mp (Article169.A80N04.subQ hn hi hmem)).2
    have hi' := Article169.A80N04.idx hi
    rcases mem_union.mp ha with h|h
    · have hsub : t ⊆ early N := by
        rcases mem_union.mp h with h|h <;> exact (mem_powersetCard.mp h).1
      have ht' := (mem_filter.mp (hsub hq)).2
      omega
    obtain ⟨j,hj,ha⟩ := mem_biUnion.mp h
    have h := (Article169.A77N04.cell_key ha).2 q hq
    have hj' := Article169.R66A14.idx hj
    omega
  have hd : Disjoint (Article169.A77N04.innerRows N) ((labels).biUnion (Article169.A77N04.cell N)) := by
    refine disjoint_left.mpr fun t ha hb ↦ ?_
    obtain ⟨i,hi,ht⟩ := mem_biUnion.mp hb
    obtain ⟨q,hq,hlev⟩ := (Article169.A77N04.cell_key ht).1
    have hsub : t ⊆ early N := by
      rcases mem_union.mp ha with h|h <;> exact (mem_powersetCard.mp h).1
    exact (Article169.R66A14.idx hi).1.not_gt (hlev ▸ (mem_filter.mp (hsub hq)).2)
  have hp : (↑labels : Set ℕ).PairwiseDisjoint (Article169.A77N04.cell N) := by
    refine Finset.pairwiseDisjoint_iff.mpr ?_
    rintro i hi j _ ⟨t,ht⟩
    obtain ⟨ha,hb⟩ := mem_inter.mp ht
    obtain ⟨q,hq,hlev⟩ := (Article169.A77N04.cell_key ha).1
    have h := (Article169.A77N04.cell_key hb).2 q hq
    have hi' := Article169.R66A14.idx hi
    omega
  have info (t : Finset ℕ) (ht : t ∈ U) :
      0 < t.card ∧ (∃ l, t ∈ eligible N l) ∧
      (modulus t:ℝ) * level N ordinary (BE07.radius N t) ≤ (N:ℝ)^(0.499899:ℝ) := by
    rcases mem_union.mp ht with h|h
    case inr =>
      obtain ⟨i,hi,hit⟩ := mem_biUnion.mp h
      exact Article169.A80N04.support hn hi hit
    rcases mem_union.mp h with h|h
    · rcases mem_union.mp h with h|h
      · exact ⟨by rw [(mem_powersetCard.mp h).2]; decide,BD08.fits_some hn h, BE07.support hn h⟩
      obtain ⟨l,_,hl⟩ := Article169.BG17.fits hn h
      exact ⟨by rw [(mem_powersetCard.mp h).2]; decide, ⟨l,hl⟩, BG17.support hn h⟩
    obtain ⟨i,hi,hit⟩ := mem_biUnion.mp h
    exact Article169.A77N04.support hn hi hit
  let A := (G19.late N).image fun q ↦ ({q} : Finset ℕ)
  let flag (t : Finset ℕ) := if t.card = 1 then true else if t ∈ (BP12.middle N).powersetCard 2 then true else Article169.A77N04.up t
  have nd (t : Finset ℕ) (ht : t ∈ U) : t.card ≠ 1 := by
    rcases mem_union.mp ht with ha|ha
    case inr =>
      obtain ⟨i,hi,hit⟩ := mem_biUnion.mp ha
      rcases mem_union.mp hit with h|h
      · rw [Article169.A80N04.two hn hi h]; decide
      · rw [Article169.A80N04.three hn hi h]; decide
    rcases mem_union.mp ha with ha|ha
    · rcases mem_union.mp ha with h|h
      · rw [(mem_powersetCard.mp h).2]; decide
      · rw [(mem_powersetCard.mp h).2]; decide
    obtain ⟨i,hi,hit⟩ := mem_biUnion.mp ha
    rcases mem_union.mp hit with h|h
    · rw [Article169.A77N04.two h]; decide
    · rw [Article169.A77N04.three hi h]; decide
  have ha : Disjoint A U := disjoint_left.mpr fun t h h' ↦ by
    obtain ⟨q,_,rfl⟩ := mem_image.mp h
    exact nd _ h' (card_singleton _)
  have jointInfo (t : Finset ℕ) (ht : t ∈ A ∪ U) :
      0 < t.card ∧ (∃ l, t ∈ eligible N l) ∧
      (modulus t:ℝ) * level N ordinary (BE07.radius N t) ≤ (N:ℝ)^(0.499899:ℝ) := by
    rcases mem_union.mp ht with h|h
    · obtain ⟨q,hq,rfl⟩ := mem_image.mp h
      refine ⟨by simp, ⟨[Tables.level N q], (BL03.singleton_mem hn (Article169.BE15.level_lt hn hq)).mpr
        (mem_filter.mpr ⟨hq,rfl⟩)⟩, ?_⟩
      rw [BE07.radius,show modulus {q} = q by simp [modulus]]
      exact BD19.admissible hn _ hq
    exact info t h
  have sz (t : Finset ℕ) (ht : t ∈ A ∪ U) : 0 < t.card ∧ t.card ≤ 3 := by
    refine ⟨(jointInfo t ht).1,?_⟩
    rcases mem_union.mp ht with ha|ha
    · obtain ⟨q,_,rfl⟩ := mem_image.mp ha
      simp
    rcases mem_union.mp ha with h|h
    case inr =>
      obtain ⟨i,hi,hit⟩ := mem_biUnion.mp h
      rcases mem_union.mp hit with h|h
      · rw [Article169.A80N04.two hn hi h]; decide
      · rw [Article169.A80N04.three hn hi h]
    rcases mem_union.mp h with h|h
    · rcases mem_union.mp h with ht|ht
      · rw [(mem_powersetCard.mp ht).2]; decide
      · rw [(mem_powersetCard.mp ht).2]
    obtain ⟨i,hi,hit⟩ := mem_biUnion.mp h
    rcases mem_union.mp hit with h|h
    · rw [Article169.A77N04.two h]; decide
    · rw [Article169.A77N04.three hi h]
  have h := hf.first_three (s := A ∪ U) (D := BE07.radius N)
    (fun t ht ↦ (jointInfo t ht).2.1) sz (fun t ht ↦ (jointInfo t ht).2.2) flag
  rw [sum_union ha] at h
  unfold A at h
  rw [sum_image (by intro a _ b _ hab; simpa using hab)] at h
  have hb' : singleCost N + (∑ t ∈ U, Article169.A79N13.levy N t) ≤
      (f 1 + f 2 + f 3) := by
    refine le_trans ?_ h
    · refine add_le_add (sum_le_sum fun q _ ↦ ?_) (sum_le_sum fun t ht ↦ ?_)
      · rw [show flag {q} = true by simp [flag],BE07.radius,show modulus {q} = q by simp [modulus]]
        exact le_rfl
      · simp only [flag,ite_eq_right (nd t ht),Article169.A79N13.levy]
        split <;> exact le_rfl
  clear h
  have h := hb'
  have h23 : Disjoint (duo N) ((early N).powersetCard 3) :=
    disjoint_left.mpr fun t h₂ h₃ ↦ by
      have := (mem_powersetCard.mp h₂).2
      have := (mem_powersetCard.mp h₃).2
      omega
  unfold U old at h
  rw [sum_union dd,sum_biUnion dp,sum_union hd,sum_biUnion hp,Article169.A77N04.innerRows,sum_union h23] at h
  refine le_trans (add_le_add le_rfl (add_le_add (add_le_add (add_le_add (Article169.A79N13.inner N) ?_) ?_) ?_)) h
  · refine sum_le_sum fun t ht ↦ ?_
    have hn2 : t ∉ (BP12.middle N).powersetCard 2 := fun h2 ↦ by
      have := (mem_powersetCard.mp ht).2
      have := (mem_powersetCard.mp h2).2
      omega
    rw [Article169.A79N13.levy,ite_eq_right hn2,Article169.A77N04.levy,
      show Article169.A77N04.up t = true by simp [Article169.A77N04.up,(mem_powersetCard.mp ht).2]]
    exact le_rfl
  · refine sum_le_sum fun i hi ↦ ?_
    refine le_trans (le_of_eq (Article169.A77N04.cell_sum N hi).symm) (sum_le_sum fun t ht ↦ ?_)
    have hn2 : t ∉ (BP12.middle N).powersetCard 2 := fun h2 ↦ by
      obtain ⟨q,hq,hlev⟩ := (Article169.A77N04.cell_key ht).1
      have hearly := (Article169.BP12.sub N) ((mem_powersetCard.mp h2).1 hq)
      exact (Article169.R66A14.idx hi).1.not_gt (hlev ▸ (mem_filter.mp hearly).2)
    rw [Article169.A79N13.levy,ite_eq_right hn2]
  refine sum_le_sum fun i hi ↦ ?_
  refine le_trans (Article169.A80N04.cell_sum hn hi) (sum_le_sum fun t ht ↦ ?_)
  have hn2 : t ∉ (BP12.middle N).powersetCard 2 := fun h2 ↦ by
    obtain ⟨q,hq,hmem⟩ := (Article169.A80N04.cell_key hn ht).1
    have hlev := (mem_filter.mp (Article169.A80N04.subQ hn hi hmem)).2
    have hearly := (Article169.BP12.sub N) ((mem_powersetCard.mp h2).1 hq)
    have h1 := Article169.A80N04.idx hi
    have h2 := (mem_filter.mp hearly).2
    omega
  rw [Article169.A79N13.levy,ite_eq_right hn2]

end Fine

section Balance
open B81N20 (signed_rows gain_rows recovered delta margin)
open A81N04 (earlyRebate retainedRebate rebate)
open private Article169.A81N13.net from A81N13
open private Article169.A79N13.pure00 Article169.A79N13.price00 from A79N13
open Base57 Anchor57
open A78N17 (plus00 singleCost netCost)
theorem net_lower (hn : threshold ≤ N) (he : Even N) (hf : Schedule N f) :
    0.9900791898361499766 * (H N + 0.999999999999 * (H N / Real.log N)) +
      0.356 * plus00 N + 0.178 * A79N13.sideErr N + 0.178 * Next75A17.tripleErr N + 0.018 * Article169.A77N04.tailFee N + 0.0788125 * newFee N +
      earlyRebate N + retainedRebate N -
      0.178 * (0.000186004353000004 * H N - f 4) - 0.178 * Base58.triples N ≤ Exact78.total N + signedPick N := by
  rw [Exact78.identity,Unified77.identity,BG01.transpose hn,← J11a.rough_eq hn]
  rw [show sumAP N (Sift.small N ordinary) (fun _ ↦ 1) = Book52.sift N ordinary from rfl]
  have h0 : 0.01651472386280223624 * (T09.X N * Q11.density (Sift.small N ordinary)) +
      2 * plus00 N - Article169.A79N13.pure00 N ≤
      ∑ p ∈ V20.survivors N, ((start N p).card.choose 2:ℝ) := Article169.A79N13.price00 hn he
  have hfee (i : ℕ) : 0 ≤ Article169.Next75A17.fee N i := sum_nonneg fun _ _ ↦ abs_nonneg _
  have hp := P13.hpos (above hn)
  linarith only [h0,A78N17.net_eq N,Net78.price hn he,hp,div_nonneg hp.le (Real.log_natCast_nonneg N),
    hfee 1,hfee 2,hfee 4,hfee 5,hfee 8,Article169.A77N04.early_pairs N,
    joint hn hf,signed_rows hn he,gain_rows hn he,hf.root,
    R71A08.base_tight hn he]

theorem fine_net (hn : threshold ≤ N) (he : Even N) (hf : Schedule N f) :
    0.9902181740600399766 * (H N + 0.999999999999 * (H N / Real.log N)) +
      0.356 * plus00 N + 0.178 * A79N13.sideErr N + 0.178 * Next75A17.tripleErr N + 0.018 * Article169.A77N04.tailFee N + 0.0788125 * A80N04.newFee N +
      earlyRebate N + rebate N -
      0.178 * (0.000186004353000004 * H N - f 4) - 0.178 * Base58.triples N ≤ Exact78.total N + A80N04.signedPick N := by
  rw [Exact78.identity,Unified77.identity,BG01.transpose hn,← J11a.rough_eq hn]
  rw [show sumAP N (Sift.small N ordinary) (fun _ ↦ 1) = Book52.sift N ordinary from rfl]
  have h0 : 0.01651472386280223624 * (T09.X N * Q11.density (Sift.small N ordinary)) +
      2 * plus00 N - Article169.A79N13.pure00 N ≤
      ∑ p ∈ V20.survivors N, ((start N p).card.choose 2:ℝ) := Article169.A79N13.price00 hn he
  have hfee (i : ℕ) : 0 ≤ Article169.Next75A17.fee N i := sum_nonneg fun _ _ ↦ abs_nonneg _
  have hp := P13.hpos (above hn)
  linarith only [h0,A78N17.net_eq N,Net78.price hn he,hp,div_nonneg hp.le (Real.log_natCast_nonneg N),
    hfee 1,hfee 2,hfee 4,hfee 5,hfee 8,Article169.A77N04.early_pairs N,
    fine_joint hn hf,B81N20.Fine.signed_rows hn he,gain_rows hn he,hf.root,
    R71A08.base_tight hn he]

theorem balance (hn : threshold ≤ N) (he : Even N) (hf : Schedule N f) :
    0.9568625335572738966 * H N + 0.99004106448698993551 * (H N / log N) +
      0.356 * A78N17.plus00 N + 0.178 * (Window79.extra N + A80N13.uplift N + recovered N) -
      0.178 * (0.000186004353000004 * H N - f 4) - 0.178 * Base58.triples N ≤
      Exact78.total N + A79N04.refund N - Balance78.spent N := by
  have hp := P13.hpos (above hn)
  have hh := div_nonneg hp.le (log_natCast_nonneg N)
  unfold recovered
  rcases max_choice (B81N20.margin N + (500/89) * retainedRebate N)
    (A80N04.extra N - Window79.extra N + delta N + (500/89) * rebate N) with h|h
  · rw [h]
    unfold B81N20.margin A81N13.extra Window79.extra A80N13.uplift A79N13.returned
    linarith only [net_lower hn he hf,A79N04.reserve_identity hn,Article169.A81N13.net hn he,hh,hp]
  rw [h]
  unfold A81N13.extra A80N04.extra A80N13.uplift A79N13.returned delta
  linarith only [fine_net hn he hf,A80N04.reserve_identity hn,Article169.A81N13.net hn he,hh,hp]

end Balance
open Window78 (cost shortNet credit shortCredit)
open private Article169.A77N16.exact0 from A77N16
open private Article169.A81N16.pair_price Article169.A81N16.paid from A81N16

/-- Keep the actual cut chosen in the strip bound. Neither branch of
the old pairGain, which can contain an uncorrected error, is needed. -/
def refunds (N : ℕ) := credit N + Window79.extra N + A80N13.uplift N +
  A79N08.choice N + B81N19.combined N + B81N20.recovered N + A81N16.kept N + saved N

theorem effective (hn : threshold ≤ N) (he : Even N) :
    0.2009741723825437 * H N + 6.191978599049586524147227031460674157 * (H N / log N) -
      Window78.cost N + refunds N < (Article169.D b170 N:ℝ) := by
  obtain ⟨f,hf⟩ := schedule hn he
  have hp := P13.hpos (above hn)
  have hh := div_nonneg hp.le (log_natCast_nonneg N)
  unfold refunds Window78.cost Window78.credit shortCredit A78N16.saved A81N16.kept
  linarith only [balance hn he hf,A79N04.book hn,Balance78.separate hn,raw hn he hf,
    Article169.A77N16.exact0 hn he,lower_error hn hf,Article169.A81N16.pair_price hn he,
    B81N19.off_diagonal hn he,hp,hh,saved_le hn hf,hf.cap,hf.nn 1,hf.nn 2,hf.nn 3]

theorem count (hn : threshold ≤ N) (he : Even N)
    (h : Window78.cost N ≤ 0.2009707331245437 * H N +
      6.191978599049586524147227031460674157 * (H N / log N) + refunds N) :
    (3439258:ℝ)/10^12 * H N < (Article169.D b170 N:ℝ) := by
  linarith only [effective hn he,h]

#print axioms saved_nn
#print axioms count
#print axioms balance
#print axioms effective
end Article169.A85N15
