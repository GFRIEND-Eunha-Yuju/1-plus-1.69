import Close84

/-! Correct the progression sums before assigning losses to the one-, two-,
three- and four-prime layers of the short sieve.  The same signed amplitude
is used for every test, including the reduced cutoff for quartics. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 18000000
open scoped Classical
namespace Article169.A85N12
open Finset Real Sift Charge55 GoldbachBelowTwo.Sieve
open A79N16 (layer orient)
variable {N k : ℕ} {c : ℝ} {s : Finset (Finset ℕ)} {D : Finset ℕ → ℝ}

/-- One account for both outcomes of the Page alternative. -/
structure Account (N : ℕ) where
  B : Finset ℕ
  Y : ℝ
  sub : B ⊆ small N 0.079899
  spec : Y = 0 ∨ (Bias79.Model N B Y ∧ 10^100 ≤ modulus B)
  cost : Bias79.error N (modulus B) Y ≤ 0.000186 * H N

theorem small_conductor (hn : threshold ≤ N) {p : A80N05.Pair} {z : ℂ}
    (hc : Page81.Candidate N p z) : p.1.primeFactors ⊆ small N 0.079899 := by
  obtain ⟨ha,hq⟩ := mem_filter.mp (mem_filter.mp hc.1).1
  have hL := K15.huge hn
  have hl : 0 < log N := by linarith only [hL]
  have hu : (p.1:ℝ) < exp (0.079899 * log N) := by
    refine lt_of_le_of_lt hq ?_
    refine lt_of_lt_of_le ?_ (pow_div_factorial_le_exp (0.079899 * log N) (by positivity) 8)
    norm_num [Nat.factorial]
    linarith only [mul_le_mul_of_nonneg_right hL (show 0 ≤ log N ^ 7 by positivity),
      show 0 < log N ^ 7 by positivity]
  intro q hq'
  obtain ⟨hp,hd,hne⟩ := Nat.mem_primeFactors.mp hq'
  have hlt : (q:ℝ) < exp (0.079899 * log N) :=
    lt_of_le_of_lt (Nat.cast_le.mpr (Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hd)) hu
  have hs : log q < 0.079899 * log N := (log_lt_iff_lt_exp (Nat.cast_pos.mpr hp.pos)).mpr hlt
  have hN : 0 < (N:ℝ) := Nat.cast_pos.mpr (zero_lt_one.trans (above hn))
  have hqn : q < N := Nat.cast_lt.mp ((log_lt_log_iff (Nat.cast_pos.mpr hp.pos) hN).mp
    (by linarith only [hs,hl]))
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr hqn,hp⟩,(div_lt_iff₀ hl).mpr hs,
    hp.coprime_iff_not_dvd.mp (Nat.Coprime.of_dvd_left hd (mem_filter.mp ha).2)⟩

theorem exists_account (hn : threshold ≤ N) (he : Even N) : Nonempty (Account N) := by
  by_cases h : ∃ p z, Page81.Candidate N p z
  · obtain ⟨p,z,hc⟩ := h
    obtain ⟨Y,hy,hb⟩ := Floor82.corrected hn he hc
    have hd := (A80N05.active_real he (mem_filter.mp (mem_filter.mp hc.1).1).1
      (mem_filter.mp hc.1).2).1
    have hx : 10^20 ≤ p.1 := le_trans (by norm_num : (10:ℕ)^20 ≤ 10^100) (Page81.large hn hc)
    have hq : modulus p.1.primeFactors = p.1 := Nat.prod_primeFactors_of_squarefree hd
    have hs := small_conductor hn hc
    refine ⟨⟨_,Y,hs,Or.inr ⟨⟨hs.trans (U09.small_mono N (by norm_num [ordinary])),?_,hy⟩,?_⟩,?_⟩⟩
    · rwa [hq]
    · rw [hq]; exact Page81.large hn hc
    rwa [hq]
  refine ⟨⟨∅,0,empty_subset _,Or.inl rfl,?_⟩⟩
  simpa [Bias79.error,Bias79.rest,Bias79.bias,totalErr] using
    Floor82.plain_error hn he (.inl ⟨h,rfl⟩)

variable (a : Account N)
def net (a : Account N) (k : ℕ) :=
  ∑ m ∈ layer N k, |Bias79.rest N (modulus a.B) a.Y m|

def fee (a : Account N) (k : ℕ) := net a k + 0.000000000006032 * H N

theorem fee_nn (hn : threshold ≤ N) (k : ℕ) : 0 ≤ fee a k :=
  add_nonneg (sum_nonneg fun _ _ => abs_nonneg _)
    (mul_nonneg (by norm_num) (P13.hpos (above hn)).le)
theorem split_net :
    net a 1 + net a 2 + net a 3 + net a 4 ≤ Bias79.error N (modulus a.B) a.Y := by
  have hd (i j : ℕ) (h : i ≠ j) : Disjoint (layer N i) (layer N j) :=
    disjoint_left.mpr fun _ a b => h ((mem_filter.mp a).2.symm.trans (mem_filter.mp b).2)
  have d3 := disjoint_union_left.mpr ⟨hd 1 3 (by decide),hd 2 3 (by decide)⟩
  have d4 := disjoint_union_left.mpr ⟨disjoint_union_left.mpr
    ⟨hd 1 4 (by decide),hd 2 4 (by decide)⟩,hd 3 4 (by decide)⟩
  have hs (i) : layer N i ⊆ Wider51.slice N := filter_subset _ _
  unfold net Bias79.error
  rw [← sum_union (hd 1 2 (by decide)),← sum_union d3,← sum_union d4]
  exact sum_le_sum_of_subset_of_nonneg
    (union_subset (union_subset (union_subset (hs 1) (hs 2)) (hs 3)) (hs 4))
    (fun _ _ _ => abs_nonneg _)


theorem split_fee : fee a 1 + fee a 2 + fee a 3 + fee a 4 ≤ 0.000186000024128 * H N := by
  unfold fee
  linarith only [split_net a,a.cost]

#print axioms exists_account
section Sieve
open Kernel53 Ideal53 Scheme53 Ux17 Moment79
open GoldbachBelowTwo.Lower170 GoldbachBelowTwo.Lower170.Decomp
open private Article169.A79N16.beta_bound Article169.A79N16.extends_dvd from A79N16
open Bias79 (bias rest)
variable {d q : ℕ}

def change (a : Account N) (c : ℝ) (up : Bool) (D : ℝ) (d : ℕ) :=
  ∑ q ∈ (modulus (small N c)).divisors,
    Kernel53.coeff up N c D q * rest N (modulus a.B) a.Y (Nat.lcm d q)

/- The actual Page lower bound is stronger than the generic model's.
On the smooth branch use the square estimate at the full conductor. -/
attribute [local irreducible] Mertens52.start Mertens52.eps
theorem response_bound {B : Finset ℕ} (hn : threshold ≤ N) (he : Even N) (hc : 0 < c)
    (hb : B ⊆ small N c) (hd : 10^100 ≤ modulus B) (up : Bool) (D : ℝ) :
    |response (small N c) B gShift (Kernel53.coeff up N c D)| ≤
      (29 / 10^15) * Q11.density (small N c) := by
  have hv := (positive_density he c).le
  by_cases h : ∀ p ∈ B, p < Mertens52.start
  · refine (Smooth79.weighted hn he hc hb h up D).trans ?_
    have hd' : (10:ℝ)^100 ≤ modulus B := by exact_mod_cast hd
    have hu := (mul_le_mul_of_nonneg_right hd' (sq_nonneg _)).trans (Smooth79.square he hb)
    apply le_of_sq_le_sq _ (by positivity)
    nlinarith only [hu,sq_nonneg (Q11.density (small N c))]
  push Not at h
  obtain ⟨p,hp,hp'⟩ := h
  exact Tilt79.large hn he hc hb hp (Smooth79.start_size.trans hp') up D

theorem estimate (hn : threshold ≤ N) (he : Even N) (hl : 0.079899 ≤ c) (hc : c ≤ ordinary)
    (hs : separated N d ordinary) (up : Bool) (D : ℝ) :
    |test up N d c D (realAP N) - center up N d c D| ≤
      |change a c up D d| + (29/10^15 * (T09.X N * Q11.density (small N c))) *
        (1 / d.totient) := by
  have ho : 0 < c := by linarith
  have hsplit : test up N d c D (realAP N) - center up N d c D =
      change a c up D d + (a.Y / d.totient) *
        response (small N c) a.B gShift (Kernel53.coeff up N c D) := by
    rw [test_eq (Ideal53.shrink hs hc),change,response,mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun q hq => ?_
    rcases a.spec with h|⟨h,hbig⟩
    · simp [rest,bias,h]
    have hd := Article169.A79N16.extends_dvd hc (Nat.mem_divisors.mp hq).1
    have ht : q ∈ (modulus (small N ordinary)).divisors :=
      Nat.mem_divisors.mpr ⟨hd,by
        unfold modulus
        exact prod_ne_zero_iff.mpr fun p hp => (is_prime N ordinary p hp).ne_zero⟩
    rw [rest,Bias79.part h hs ht]
    ring
  rw [hsplit]
  refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
  rcases a.spec with h|⟨h,hbig⟩
  · rw [h,zero_div,zero_mul,abs_zero]
    exact mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg (BL01.mass_nonneg _)
      (positive_density he c).le)) (by positivity)
  rw [abs_mul,abs_div,abs_of_nonneg (Nat.cast_nonneg d.totient : (0:ℝ) ≤ d.totient)]
  refine (mul_le_mul (div_le_div_of_nonneg_right h.amp (Nat.cast_nonneg _))
    (response_bound hn he ho (a.sub.trans (U09.small_mono N hl)) hbig up D) (abs_nonneg _)
    (div_nonneg (BL01.mass_nonneg N) (Nat.cast_nonneg _))).trans_eq ?_
  ring

private theorem mixed_tail (hc : c ≤ ordinary) (ho : 0 < c) (hn : threshold ≤ N) (hs : ∀ t ∈ s, ∃ l, t ∈ eligible N l)
    (hk : ∀ t ∈ s, t.card = k)
    (D : Finset ℕ → ℝ) (hu : ∀ t ∈ s, (modulus t:ℝ) * Kernel53.level N c (D t) ≤
      (N:ℝ)^(0.499899:ℝ)) (up : Finset ℕ → Bool) :
    (∑ t ∈ s, |change a c (up t) (D t) (modulus t)|) ≤ net a k := by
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
    have hd := Article169.A79N16.extends_dvd hc (Nat.mem_divisors.mp hq).1
    have hd' := Article169.A79N16.extends_dvd hc (Nat.mem_divisors.mp hr).1
    change Nat.lcm (modulus t) q = Nat.lcm (modulus u) r at h
    rw [(T02.coprime_of_dvd hm hd).lcm_eq_mul,(T02.coprime_of_dvd hn' hd').lcm_eq_mul] at h
    obtain ⟨rfl,rfl⟩ := (T02.modulus_mul_eq_iff hm hn' hd hd').mp h
    rfl
  have hsub : R.image F ⊆ layer N k := by
    intro m hm
    obtain ⟨⟨t,q⟩,hx,rfl⟩ := mem_image.mp hm
    obtain ⟨htq,hw⟩ := mem_filter.mp hx
    obtain ⟨ht,hq⟩ := mem_product.mp htq
    have hq' := Article169.A79N16.extends_dvd hc (Nat.mem_divisors.mp hq).1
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
    _ ≤ ∑ x ∈ s ×ˢ P, |w x * rest N (modulus a.B) a.Y (F x)| := by
      rw [sum_product]
      refine sum_le_sum fun t ht => ?_
      exact abs_sum_le_sum_abs _ _
    _ = ∑ x ∈ R, |w x * rest N (modulus a.B) a.Y (F x)| := by
      symm
      refine sum_subset (filter_subset _ _) fun x h hx => ?_
      rw [show w x = 0 from not_ne_iff.mp (fun ne => hx (mem_filter.mpr ⟨h,ne⟩)),zero_mul,abs_zero]
    _ ≤ ∑ m ∈ R.image F, |rest N (modulus a.B) a.Y m| := by
      rw [sum_image hinj]
      refine sum_le_sum fun x hx => ?_
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (T17.coeff_bounds (D := D x.1) hn ho (up x.1)
        (mem_product.mp (mem_filter.mp hx).1).2).1
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => abs_nonneg _



private theorem mixed_base (ho : 0 < c) (hn : threshold ≤ N) (hs : ∀ t ∈ s, ∃ l, t ∈ eligible N l)
    (hk : ∀ t ∈ s, t.card = k)
    (hu : ∀ t ∈ s, (modulus t:ℝ) * level N c (D t) ≤ (N:ℝ)^(0.499899:ℝ)) :
    (∑ t ∈ s, |rest N (modulus a.B) a.Y (modulus t)|) ≤ net a k := by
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
    _ = ∑ m ∈ s.image modulus, |rest N (modulus a.B) a.Y m| := (sum_image hi).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => abs_nonneg _



private theorem base_le (hn : threshold ≤ N) (he : Even N) (hl : 0.079899 ≤ c) (hc : c ≤ ordinary) :
    T09.X N * Q11.density (small N c) ≤ 16*H N := by
  have ho : 0 < c := by linarith
  have hL := log_pos (show (1:ℝ) < N by exact_mod_cast (show 1 < N from above hn))
  have hv : Q11.density (small N c) * log N ≤ 15 * CN N := by
    refine (BD10.density_upper hn he (le_trans (by norm_num) hl)
      (hc.trans (by norm_num [ordinary]))).trans ?_
    exact mul_le_mul_of_nonneg_right ((div_le_iff₀ ho).mpr (by linarith only [hl]))
      (by linarith only [Sector.cn N])
  have hd := (le_div_iff₀ hL).mpr hv
  have ha := mul_le_mul (BL01.mass_le hn) hd (positive_density he c).le
    ((BL01.mass_nonneg N).trans (BL01.mass_le hn))
  refine ha.trans ?_
  rw [show 1.000001 * N / log N * (15 * CN N / log N) = (1.000001 * 15)*H N by unfold H; ring]
  exact mul_le_mul_of_nonneg_right (by norm_num) (P13.hpos (above hn)).le


theorem flagged (hn : threshold ≤ N) (he : Even N) (hl : 0.079899 ≤ c) (hc : c ≤ ordinary)
    (hs : ∀ t ∈ s, ∃ l, t ∈ eligible N l) (hk : ∀ t ∈ s, t.card = k)
    (hu : ∀ t ∈ s, (modulus t:ℝ) * level N c (D t) ≤ (N:ℝ)^(0.499899:ℝ)) (up : Finset ℕ → Bool) :
    (∑ t ∈ s, |test (up t) N (modulus t) c (D t) (realAP N) -
      price (up t) N (modulus t) c (D t) (T09.X N)|) ≤ 1.00000000000001 * fee a k := by
  have ho : 0 < c := lt_of_lt_of_le (by norm_num) hl
  have hb := mixed_base a ho hn hs hk hu
  have ht := mixed_tail a hc ho hn hs hk D hu up
  let K := 29/10^15 * (T09.X N * Q11.density (small N c))
  have hK : 0 ≤ K := mul_nonneg (by norm_num) (mul_nonneg (BL01.mass_nonneg N) (positive_density he c).le)
  have hx : (∑ t ∈ s, K * (1 / (modulus t).totient)) ≤ 0.000000000006032 * H N := by
    rw [← mul_sum]
    refine (mul_le_mul_of_nonneg_left (Marks79.sum hn hs) hK).trans ?_
    unfold K
    linarith only [base_le hn he hl hc]
  refine le_trans ?_ (le_trans (add_le_add (add_le_add ht hx)
    (mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ) ≤ 0.00000000000001))) ?_)
  · rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun t ht' => ?_
    obtain ⟨_,hte⟩ := hs t ht'
    refine (abs_sub_le _ (Ux17.center (up t) N (modulus t) c (D t)) _).trans (add_le_add
      (estimate a hn he hl hc (T02.eligible_separated hte) (up t) _) ?_)
    rw [Ux17.center,T04.center,add_sub_cancel_left,abs_mul]
    have hz : rest N (modulus a.B) a.Y (modulus t) = Ux17.E N (modulus t) := by
      rcases a.spec with h|⟨h,hbig⟩
      · simp [rest,bias,h]
      exact Bias79.zero_base h (T02.eligible_separated hte)
    rw [hz]
    exact mul_le_mul_of_nonneg_right (Article169.A79N16.beta_bound hn he hl hc (up t) _) (abs_nonneg _)
  unfold fee
  linarith only [P13.hpos (above hn)]

theorem localized (hn : threshold ≤ N) (he : Even N) (hl : 0.079899 ≤ c) (hc : c ≤ ordinary)
    (hs : ∀ t ∈ s, ∃ l, t ∈ eligible N l) (hk : ∀ t ∈ s, t.card = k)
    (hu : ∀ t ∈ s, (modulus t:ℝ) * level N c (D t) ≤ (N:ℝ)^(0.499899:ℝ)) (up : Bool) :
    (∑ t ∈ s, |test up N (modulus t) c (D t) (realAP N) -
      price up N (modulus t) c (D t) (T09.X N)|) ≤ 1.00000000000001 * fee a k := by
  exact flagged a hn he hl hc hs hk hu (fun _ => up)

end Sieve

#print axioms localized

theorem quartic (hn : threshold ≤ N) (he : Even N) :
    Quartic70.fourth N ≤ 0.0018127252336441469372391 * H N +
      1.00000000000001 * fee a 4 := by
  rw [Quartic70.fourth, Quartic70.anchor_eq]
  have hc : (0.079899:ℝ) ≤ ordinary := by norm_num [ordinary]
  have h := localized a (s := Quartic70.window N) (D := BE07.radius N) (k := 4)
    hn he le_rfl hc (fun _ ht ↦ Quartic70.eligible hn ht)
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

private theorem one_error (hn : threshold ≤ N) (he : Even N) :
    (∑ r ∈ J12a.band N 0, Article169.B76N04.err N r) ≤
      1.00000000000001 * fee a 1 := by
  let S := (J12a.band N 0).image fun r => ({r} : Finset ℕ)
  let D := fun t : Finset ℕ => BL18.radius N (modulus t)
  have h : (∑ t ∈ S, Article169.B76N04.err N (modulus t)) ≤
      1.00000000000001 * fee a 1 := by
    refine localized a (s := S) (D := D) hn he (by norm_num [ordinary]) le_rfl ?_ ?_ ?_ false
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

theorem anchors (hn : threshold ≤ N) (he : Even N) :
    BE11.base N * 0.18684061607285451 - 1.00000000000001 * fee a 1 ≤
      J12a.bandCount N 0 := by
  have hb : 0 ≤ BE11.base N :=
    mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  rw [Band55.count_band]
  refine (sub_le_sub (mul_le_mul_of_nonneg_left (Article169.R70A14.lowerSum hn) hb)
    (one_error a hn he)).trans ?_
  rw [mul_sum,← sum_sub_distrib]
  exact sum_le_sum fun _ hr => Article169.B76N04.point_lower hn he hr

end Anchors

open private Article169.A77N16.shared Article169.A77N16.loss Article169.A77N16.raw
  Article169.A77N16.exact0 Article169.A77N16.shared_nn Article169.A77N16.separated
  Article169.A77N16.separate0 Article169.A77N16.join Article169.A77N16.Good
  Article169.A77N16.good3 Article169.A77N16.early_good from A77N16
open private Article169.A76N13.family Article169.A76N13.valid from A76N13
open private Article169.Dual69.early from Dual69
open private Article169.R71A12.family Article169.R71A12.subset from R71A12
open private Article169.BQ14.apart from Route60.Q14
open private Article169.BQ13.bands_disjoint from Route60.Q13
open private Article169.A79N16.card00i from A79N16
open private Article169.A81N18.Reserve.noPair Article169.A81N18.Reserve.noTriple from A81N18
open private Article169.A76N15.support from A76N15

/-- Add the 011 family disjointly, without paying a second third-layer fee. -/
theorem lower_error (hn : threshold ≤ N) (he : Even N) :
    Article169.A77N16.shared N + Article169.A77N16.loss N (Triple67.window N) + Article169.A81N18.Reserve.third N ≤ 1.00000000000001 * fee a 3 := by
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
  have hh' := Article169.A77N16.join h (Article169.A77N16.early_good hn (Article169.A76N15.support hn))
  unfold Article169.A81N18.Reserve.third Article169.A77N16.shared Article169.A77N16.loss
  rw [← sum_union (hd 3 (by decide)),← sum_union d4,← sum_union d5,← sum_union d0]
  rw [← sum_union (show Disjoint (Article169.R71A12.family N ∪ Article169.A76N13.family N 3 ∪ Article169.A76N13.family N 4 ∪ Article169.A76N13.family N 5 ∪ Triple67.window N) (A76N15.triples N) from disjoint_union_left.mpr
    ⟨disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨disjoint_union_left.mpr
      ⟨Article169.A81N18.Reserve.noPair hn (Base60.other N),Article169.A81N18.Reserve.noPair hn (J12a.band N 3)⟩,Article169.A81N18.Reserve.noPair hn (J12a.band N 4)⟩,
      Article169.A81N18.Reserve.noPair hn (J12a.band N 5)⟩,Article169.A81N18.Reserve.noTriple hn⟩)]
  refine localized a (D := BE07.radius N) hn he (by norm_num [ordinary]) le_rfl hh'.1 ?_ hh'.2 false
  intro t ht
  rcases mem_union.mp ht with ht | ht
  case inr => exact (mem_powersetCard.mp (Article169.A76N15.support hn ht)).2
  rcases mem_union.mp ht with ht | ht
  · rcases mem_union.mp ht with ht | ht
    · rcases mem_union.mp ht with ht | ht
      · rcases mem_union.mp ht with ht | ht
        · exact (mem_powersetCard.mp (Article169.R71A12.subset N ht)).2
        · exact Article169.A79N16.card00i (by decide : 3 ≠ 0) ht
      · exact Article169.A79N16.card00i (by decide : 4 ≠ 0) ht
    · exact Article169.A79N16.card00i (by decide : 5 ≠ 0) ht
  · exact (mem_powersetCard.mp (Article169.Dual69.early ht)).2


section Reprice
open Real Anchor57 BM19
open private Article169.A79N16.bag_card from A79N16
open private Article169.BM15.discrepancy Article169.BM15.weighted from Route57.M15
open private Article169.R64A03.price_pair from R64A03
open private Article169.R66A11.model Article169.R66A11.cost Article169.R66A11.fee_bounds from R66A11
open private Article169.R70A13.bag_label from R70A13
open private Article169.A76N04.combined_model from A76N04
open private Article169.A81N16.rate Article169.A81N16.compare_rate Article169.A81N16.labelErr
  Article169.A81N16.outside Article169.A81N16.buffer from A81N16
/-- Change the radius only on label j before applying the sieve.
On the other fifteen labels the old discrepancies survive unchanged. -/
theorem exchange (hn : threshold ≤ N) (he : Even N) {j : ℕ} (hj : j = 1 ∨ j = 2) :
    (∑ i ∈ range 16, Article169.A81N16.labelErr N i) + Anchor57.loss N j + B76N08.error N ≤
      1.00000000000001 * fee a 2 + orient N := by
  let S := (range 16).erase j
  let T := S.biUnion (bag N)
  let D := fun t ↦ if t ∈ bag N j then levelD N j else BE07.radius N t
  have hj' : j < 16 := by omega
  have hd : (↑(range 16) : Set ℕ).PairwiseDisjoint (bag N) := by
    intro i hi k hk hik
    refine disjoint_left.mpr fun t ht ht' ↦ hik ?_
    have a := Article169.R70A13.bag_label hn (mem_range.mp hi) ht
    have b := Article169.R70A13.bag_label hn (mem_range.mp hk) ht'
    simpa using a.symm.trans b
  have ds : (↑S : Set ℕ).PairwiseDisjoint (bag N) := fun i hi k hk hik =>
    hd (mem_erase.mp hi).2 (mem_erase.mp hk).2 hik
  have dt : Disjoint (bag N j) T := by
    refine disjoint_left.mpr fun t ht h ↦ ?_
    obtain ⟨i,hi,hi'⟩ := mem_biUnion.mp h
    exact disjoint_left.mp (hd (mem_range.mpr hj') (mem_erase.mp hi).2
      (Ne.symm (mem_erase.mp hi).1)) ht hi'
  have sub (t : Finset ℕ) (ht : t ∈ bag N j ∪ T) : ∃ i, i < 16 ∧ t ∈ bag N i := by
    rcases mem_union.mp ht with h|h
    · exact ⟨j,hj',h⟩
    obtain ⟨i,hi,h'⟩ := mem_biUnion.mp h
    exact ⟨i,mem_range.mp (mem_erase.mp hi).2,h'⟩
  have h := localized a (s := bag N j ∪ T) (D := D) (k := 2) hn he
    (by norm_num [ordinary]) le_rfl
    (by
      intro t ht
      obtain ⟨i,hi,h⟩ := sub t ht
      exact ⟨[0,i],BM06.eligible hn hi h⟩)
    (by
      intro t ht
      obtain ⟨i,hi,h⟩ := sub t ht
      exact Article169.A79N16.bag_card hn hi h)
    (by
      intro t ht
      unfold D
      split
      · next h => exact BM07.size hn hj' h
      · obtain ⟨i,hi,h⟩ := sub t ht
        exact BM15.support hn hi h) true
  rw [sum_union dt] at h
  have h' : Anchor57.loss N j + (∑ i ∈ S, Article169.A81N16.labelErr N i) ≤
      1.00000000000001 * fee a 2 := by
    refine le_trans (le_of_eq (congrArg₂ (· + ·) ?_ ?_)) h
    · rw [show Anchor57.loss N j = ∑ t ∈ bag N j, Anchor57.err N j t by
        rw [bag,sum_image (R70A01.pair_inj (show j ≠ 0 by omega))]
        rfl]
      exact sum_congr rfl fun t ht => by rw [show D t = levelD N j by simp [D,ht]]; rfl
    · unfold T
      rw [sum_biUnion ds]
      refine sum_congr rfl fun i hi => sum_congr rfl fun t ht => ?_
      have ht' : t ∉ bag N j :=
        fun h => disjoint_left.mp dt h (mem_biUnion.mpr ⟨i,hi,ht⟩)
      rw [show D t = BE07.radius N t by simp [D,ht']]
      rfl
  have ht : (∑ i ∈ S, Article169.A81N16.labelErr N i) + Article169.A81N16.labelErr N j = ∑ i ∈ range 16, Article169.A81N16.labelErr N i :=
    sum_erase_add _ _ (mem_range.mpr hj')
  linarith only [h',ht,Article169.A81N16.outside hn hj]

#print axioms exchange
private theorem weighted_error (hn : threshold ≤ N) (he : Even N) :
    (∑ i ∈ range 16, Article169.A81N16.rate i * ∑ z ∈ pairs N i, Article169.BM15.discrepancy N {z.1,z.2}) ≤
      2.00000000000002 * fee a 2 - 1.284 * orient N - Article169.A81N16.buffer N := by
  have hd : (↑(range 16) : Set ℕ).PairwiseDisjoint (bag N) := by
    intro i hi j hj hij
    refine disjoint_left.mpr fun t ht ht' ↦ hij ?_
    have a := Article169.R70A13.bag_label hn (mem_range.mp hi) ht
    have b := Article169.R70A13.bag_label hn (mem_range.mp hj) ht'
    simpa using a.symm.trans b
  have h : (∑ t ∈ (range 16).biUnion (bag N), Article169.BM15.discrepancy N t) ≤
      1.00000000000001 * fee a 2 := by
    refine localized a (D := BE07.radius N) hn he (by norm_num [ordinary]) le_rfl ?_ ?_ ?_ true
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
  have hb : 2 * (∑ i ∈ range 16, Article169.A81N16.labelErr N i) ≤ 2.00000000000002 * fee a 2 - Article169.A81N16.buffer N := by
    change (∑ i ∈ range 16, Article169.A81N16.labelErr N i) ≤ _ at h
    unfold Article169.A81N16.buffer
    linarith only [h,exchange a hn he (Or.inl rfl : 1 = 1 ∨ 1 = 2),
      exchange a hn he (Or.inr rfl : 2 = 1 ∨ 2 = 2)]
  rw [sub_right_comm,le_sub_iff_add_le, orient, mul_sum, ← sum_add_distrib]
  refine le_trans (b := 2 * ∑ i ∈ range 16, ∑ t ∈ bag N i, Article169.BM15.discrepancy N t)
    ?_ hb
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  by_cases hz : i = 0
  · rw [Article169.A81N16.rate,ite_eq_left hz,ite_eq_left hz,one_mul,mul_zero,add_zero]
    exact Article169.BM15.weighted N i (Article169.BM15.discrepancy N) (fun _ => abs_nonneg _)
  · rw [Article169.A81N16.rate,ite_eq_right hz,ite_eq_right hz,bag,sum_image (R70A01.pair_inj hz)]
    exact le_of_eq (by ring)

private theorem pair_bound (hn : threshold ≤ N) (he : Even N) :
    (∑ i ∈ range 16, R66A11.debit N i) ≤
      BE11.base N * 0.139869777641510 + (2.00000000000002 * fee a 2 - 1.284 * orient N - Article169.A81N16.buffer N) := by
  have hb : 0 ≤ BE11.base N :=
    mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  refine le_trans (sum_le_sum fun i hi ↦ Article169.A81N16.compare_rate hn he (mem_range.mp hi)) ?_
  rw [sum_add_distrib,← mul_sum]
  exact add_le_add (mul_le_mul_of_nonneg_left (Article169.A76N04.combined_model hn) hb) (weighted_error a hn he)

open Base59 Finish67
open private Article169.Recovery67.active_extra from Recovery67
private theorem clean_lower (hn : threshold ≤ N) (he : Even N) :
    0.04697083843134451 * BE11.base N - 1.00000000000001 * fee a 1 - 2.00000000000002 * fee a 2 + 1.284 * orient N + Article169.A81N16.buffer N - 2 * (H N / 10^150) ≤
      ∑ p ∈ Base57.clean N, R66A11.net N p := by
  have hsub : Base57.clean N ⊆ V20.survivors N := inter_subset_left
  have h := sum_le_sum (s := V20.survivors N \ Base57.clean N) fun p _ => R66A11.net_le_one N p
  rw [sum_sdiff_eq_sub hsub,R66A11.identity,sum_const,nsmul_eq_mul,mul_one] at h
  linarith only [h,anchors a hn he,pair_bound a hn he,BN09.exceptional_card hn]

/-- Use the full lower mass after debiting the pairs, retaining the
logarithmic contribution from R71A08. -/
private theorem normalized_lower (hn : threshold ≤ N) (he : Even N) :
    0.606033677347326 * H N + 0.606033677346720 * (H N / log N) -
      1.00000000000001 * fee a 1 - 2.00000000000002 * fee a 2 + 1.284 * orient N + Article169.A81N16.buffer N + 198 * (H N / 10^150) <
      ∑ p ∈ Base57.clean N, R66A11.net N p := by
  have hb : 12.9023389317 * (H N + 0.999999999999 * (H N / log N)) ≤ BE11.base N :=
    R71A08.base_tight hn he
  have hp := P13.hpos (above hn)
  linarith only [clean_lower a hn he,hb,hp,div_nonneg hp.le (log_natCast_nonneg N)]

private theorem positive (hn : threshold ≤ N) (he : Even N) :
    0.606033677347326 * H N + 0.606033677346720 * (H N / log N) + 0.6 * Base58.triples N - 1.00000000000001 * fee a 1 - 2.00000000000002 * fee a 2 + 1.284 * orient N + Article169.A81N16.buffer N +
      (∑ p ∈ Base57.clean N, Recovery67.extra N p) < ((BQ19.positive N).card:ℝ) := by
  have hc := Coupled69.clean hn
  rw [BP14.cleanTriples] at hc
  simp only [Recovery67.extra,sum_sub_distrib,← mul_sum]
  linarith only [hc,normalized_lower a hn he,R66A11.accounting N]

private theorem short_raw (hn : threshold ≤ N) (he : Even N) :
    0.606033677347326 * H N + 0.606033677346720 * (H N / log N) + 0.6 * Base58.triples N - 1.00000000000001 * fee a 1 - 2.00000000000002 * fee a 2 + 1.284 * orient N + Article169.A81N16.buffer N - Finish67.charge N <
      ((Band59.short N).card:ℝ) := by
  have h := positive a hn he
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

end Reprice


open B81N14 (carry free singles excess third side fourth)
open A81N14 (shortfall)
open private Article169.B81N14.actual_bound Article169.B81N14.mixed_price from B81N14
theorem before (hn : threshold ≤ N) (he : Even N) :
    0.062858989659594 * H N + 0.606033677346720 * (H N / Real.log N) +
      0.6 * Base58.triples N - 1.00000000000001 * fee a 1 -
      2.00000000000002 * fee a 2 + carry N + A78N03.credit N 0.222 +
      A79N08.choice N + shortfall N - A81N14.signed N + A81N14.unused N + Finish67.spill N <
        ((Band59.short N).card:ℝ) := by
  have h := short_raw a hn he
  unfold Finish67.charge at h
  linarith only [h,A81N14.exact_ranks hn,Article169.B81N14.actual_bound hn he]

#print axioms before


/-- The correction is paid with multiplicities 1+2+3+4 while the
absolute residual is charged at most four times in total. -/
theorem weighted (hn : threshold ≤ N) :
    1.00000000000001 * fee a 1 + 2.00000000000002 * fee a 2 +
    3.00000000000003 * fee a 3 + 4.00000000000004 * fee a 4 ≤
    0.00074400006032000745 * H N := by
  have h (k) : 0 ≤ net a k := sum_nonneg fun _ _ => abs_nonneg _
  unfold fee
  linarith only [h 1,h 2,h 3,split_net a,a.cost,P13.hpos (above hn)]

/-- Difference between the triple and mixed-row multipliers. -/
def sharedCredit (N : ℕ) :=
  2.6052 * Article169.A77N16.shared N + 3 * A81N18.Reserve.third N

theorem sharedCredit_nn (N : ℕ) : 0 ≤ sharedCredit N :=
  add_nonneg (mul_nonneg (by norm_num) (Article169.A77N16.shared_nn N))
    (mul_nonneg (by norm_num) (A81N18.Reserve.third_nn N))


theorem island_short {N : ℕ}
    (hn : threshold ≤ N) (he : Even N) :
    0.083846192291857 * H N +
    0.634271780913277 * (H N / Real.log N) -
    0.00074400006032000745 * H N -
    A81N14.residual N + A81N14.returned N +
    carry N + A78N03.credit N 0.222 +
    A79N08.choice N + A81N14.shortfall N +
    excess true N + free N + singles N + sharedCredit N <
    (Article169.D b170 N : ℝ) := by
  obtain ⟨a⟩ := exists_account hn he
  unfold sharedCredit
  refine lt_of_lt_of_le ?_ (Nat.cast_le.mpr
    (Band59.lower_count hn
      (show Band59.index ≤ b170 by
        norm_num [Band59.index,b170])))
  have ha := B81N14.aggregate true hn
  norm_num [third,side,fourth] at ha
  have hp := P13.hpos (above hn)
  have hh := div_nonneg hp.le (Real.log_natCast_nonneg N)
  linarith only [before a hn he,ha,Island83.draw_four N,
    Article169.B81N14.mixed_price hn he,
    Article169.A77N16.exact0 hn he,
    lower_error a hn he,quartic a hn he,weighted a hn,
    A81N14.signed_eq N,hp,hh]

def limit (N : ℕ) := Close83.islandLimit N - 0.00074400006032000745 * H N + sharedCredit N

theorem margin (hn : threshold ≤ N) (he : Even N) :
    limit N < A81N14.residual N +
      ((Article169.D b170 N:ℝ) - (3439258:ℝ)/10^12 * H N) := by
  unfold limit Close83.islandLimit
  linarith only [island_short hn he]

#print axioms lower_error
#print axioms sharedCredit_nn
#print axioms weighted
#print axioms island_short
#print axioms margin


/-! The rank estimate also needs a lower bound on the unmarked root.
The four nets occur within the hard part subtracted from the root charge. -/
set_option maxHeartbeats 48000000
def hard (a : Account N) := Bias79.hard N (modulus a.B) a.Y
def full (a : Account N) := Bias79.error N (modulus a.B) a.Y + 0.000000000000377 * H N

section Root
open Kernel53 Ideal53 Ux17
open A78N17 (radius)
open private Article169.A78N17.root_factor from A78N17
open private Article169.Pooled79.root_tail from Pooled79
theorem root (hn : threshold ≤ N) (he : Even N) :
    0.99977892596719 * (T09.X N * Q11.density (small N ordinary)) + hard a -
      1.00000000000001 * full a ≤ Book52.sift N ordinary := by
  have hN : (1:ℝ) ≤ N := by exact_mod_cast (show 1 < N from above hn).le
  have hi : 1 ∈ Wider51.slice N := by
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,Nat.le_floor ?_⟩,Nat.coprime_one_left _⟩
    rw [Nat.cast_one]
    exact one_le_rpow hN (by norm_num)
  have hj : |T04.err (realAP N) (T09.X N) 1| ≤ Bias79.error N (modulus a.B) a.Y := by
    have h0 := single_le_sum (f := fun q ↦ |Bias79.rest N (modulus a.B) a.Y q|) (fun _ _ ↦ abs_nonneg _) hi
    have hz : Bias79.rest N (modulus a.B) a.Y 1 = Ux17.E N 1 := by
      rcases a.spec with h|⟨h,_⟩
      · simp [Bias79.rest,Bias79.bias,h]
      exact Bias79.zero_base h (d:=1) (fun _ _ ↦ Nat.coprime_one_left _)
    rw [hz] at h0
    exact h0
  have hb : |T04.beta false N ordinary (radius N)| ≤ 1 / 10^14 := by
    refine (Ux04.beta_small hn he le_rfl _).trans ?_
    exact (div_le_div_of_nonneg_left (by norm_num) (by positivity : (0:ℝ) < 10^15)
      (pow_le_pow_right₀ (by norm_num) (by decide : 15 ≤ 10000))).trans (by norm_num)
  have hk := mul_le_mul hb hj (abs_nonneg _) (by positivity)
  rw [← abs_mul] at hk
  have h₁ := estimate a hn he (by norm_num [ordinary]) le_rfl (d:=1)
    (fun _ _ ↦ Nat.coprime_one_left _) false (radius N)
  rw [Nat.totient_one,Nat.cast_one,div_one,mul_one] at h₁
  have h := (abs_le.mp h₁).1
  rw [Ux17.center,T04.center,price,Nat.totient_one,Nat.cast_one,div_one] at h
  have hm := mul_le_mul_of_nonneg_right (Article169.A78N17.root_factor hn)
    (mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le)
  have ht : |change a ordinary false (radius N) 1| ≤
      Bias79.error N (modulus a.B) a.Y - hard a := Article169.Pooled79.root_tail a.B a.Y hn
  unfold full
  linarith only [h,hm,ht,Bias79.upper hn he,(abs_le.mp hk).1,P13.hpos (above hn),
    Test53.root hn he (by norm_num [ordinary] : 0 < ordinary) (radius N)]
end Root

theorem hard_le (hn : threshold ≤ N) : hard a ≤ full a := by
  unfold hard full Bias79.error Bias79.hard
  refine le_trans ?_ (le_add_of_nonneg_right (mul_nonneg (by norm_num) (P13.hpos (above hn)).le))
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => abs_nonneg _


theorem split_marked :
    net a 1 + net a 2 + net a 3 + net a 4 ≤ hard a := by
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
  unfold net hard Bias79.hard
  rw [← sum_union (hd 1 2 (by decide)),← sum_union d3,← sum_union d4]
  exact sum_le_sum_of_subset_of_nonneg
    (union_subset (union_subset (union_subset (hs 1 (by decide)) (hs 2 (by decide)))
      (hs 3 (by decide))) (hs 4 (by decide))) (fun _ _ _ => abs_nonneg _)



section UpDown
open Kernel53 Scheme53 Ideal53
theorem first_three (hn : threshold ≤ N) (he : Even N)
    (hs : ∀ t ∈ s, ∃ l, t ∈ eligible N l)
    (hk : ∀ t ∈ s, 0 < t.card ∧ t.card ≤ 3)
    (hu : ∀ t ∈ s, (modulus t:ℝ) * level N ordinary (D t) ≤ (N:ℝ)^(0.499899:ℝ))
    (up : Finset ℕ → Bool) :
    (∑ t ∈ s, |test (up t) N (modulus t) ordinary (D t) (realAP N) -
      price (up t) N (modulus t) ordinary (D t) (T09.X N)|) ≤
      1.00000000000001 * (fee a 1 + fee a 2 + fee a 3) := by
  let S (i : ℕ) := s.filter fun t => t.card = i
  let f (t : Finset ℕ) := |test (up t) N (modulus t) ordinary (D t) (realAP N) -
      price (up t) N (modulus t) ordinary (D t) (T09.X N)|
  have h (i : ℕ) : (∑ t ∈ S i, f t) ≤ 1.00000000000001 * fee a i :=
    flagged a hn he (by norm_num [ordinary]) le_rfl (fun t ht => hs t (mem_filter.mp ht).1)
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
    (disjoint_union_left.mpr ⟨hd 1 3 (by decide),hd 2 3 (by decide)⟩),hu',
    ← mul_add,← mul_add] at a
  exact a

end UpDown


section Rank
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

theorem joint_coarse (hn : threshold ≤ N) (he : Even N) :
    singleCost N + (Article169.A79N13.pure00 N + sideErr N + Next75A17.tripleErr N + Article169.A77N04.tailFee N + newFee N) ≤ 1.00000000000001 * (fee a 1 + fee a 2 + fee a 3) := by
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
  have h := first_three a (s := A ∪ U) (D := BE07.radius N) hn he
    (fun t ht ↦ (jointInfo t ht).2.1) sz (fun t ht ↦ (jointInfo t ht).2.2) flag
  rw [sum_union ha] at h
  unfold A at h
  rw [sum_image (by intro a _ b _ hab; simpa using hab)] at h
  have hb' : singleCost N + (∑ t ∈ U, Article169.A79N13.levy N t) ≤
      1.00000000000001 * (fee a 1 + fee a 2 + fee a 3) := by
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


section Joint
open Duo55 Kernel53 Scheme53 Ideal53
open private Article169.BG17.fits from Route57.G17
open private Article169.Next75A17.mixed_abs_sum from Next75A17
local notation "labels" => Article169.R66A14.ids

open private Article169.A79N13.pure00 Article169.A79N13.inner Article169.A79N13.levy
  Article169.A79N13.price00 from A79N13
open private Article169.BP12.sub from Route59.P12
open A79N13 (sideErr)
open private Article169.A80N04.cell Article169.A80N04.cell_key Article169.A80N04.idx Article169.A80N04.two Article169.A80N04.three Article169.A80N04.support Article169.A80N04.cell_sum Article169.A80N04.subQ Article169.A80N04.panels_disjoint from A80N04
theorem joint_fine (hn : threshold ≤ N) (he : Even N) :
    singleCost N + (Article169.A79N13.pure00 N + sideErr N + Next75A17.tripleErr N + Article169.A77N04.tailFee N + Article169.A80N04.newFee N) ≤ 1.00000000000001 * (fee a 1 + fee a 2 + fee a 3) := by
  let old := Article169.A77N04.innerRows N ∪ (labels).biUnion (Article169.A77N04.cell N)
  let U := old ∪ Article169.A80N04.ids.biUnion (Article169.A80N04.cell N)
  have dp : (↑Article169.A80N04.ids : Set ℕ).PairwiseDisjoint (Article169.A80N04.cell N) := by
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
  have dd : Disjoint old (Article169.A80N04.ids.biUnion (Article169.A80N04.cell N)) := by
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
  have h := first_three a (s := A ∪ U) (D := BE07.radius N) hn he
    (fun t ht ↦ (jointInfo t ht).2.1) sz (fun t ht ↦ (jointInfo t ht).2.2) flag
  rw [sum_union ha] at h
  unfold A at h
  rw [sum_image (by intro a _ b _ hab; simpa using hab)] at h
  have hb' : singleCost N + (∑ t ∈ U, Article169.A79N13.levy N t) ≤
      1.00000000000001 * (fee a 1 + fee a 2 + fee a 3) := by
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
end Joint


open A81N04 (earlyRebate retainedRebate rebate)
section Balance
open private Article169.A79N13.pure00 Article169.A79N13.price00 from A79N13
open Base57 Anchor57
open A78N17 (plus00 singleCost netCost)
theorem net_lower (hn : threshold ≤ N) (he : Even N) :
    0.9900791898361499766 * (H N + 0.999999999999 * (H N / Real.log N)) +
      0.356 * plus00 N + 0.178 * A79N13.sideErr N + 0.178 * Next75A17.tripleErr N + 0.018 * Article169.A77N04.tailFee N + 0.0788125 * newFee N +
      earlyRebate N + retainedRebate N -
      0.17800000000000178 * (full a + (fee a 1 + fee a 2 + fee a 3)) +
      0.178 * hard a - 0.178 * Base58.triples N ≤ Exact78.total N + signedPick N := by
  rw [Exact78.identity,Unified77.identity,BG01.transpose hn,← J11a.rough_eq hn]
  rw [show sumAP N (Sift.small N ordinary) (fun _ ↦ 1) = Book52.sift N ordinary from rfl]
  have h0 : 0.01651472386280223624 * (T09.X N * Q11.density (Sift.small N ordinary)) +
      2 * plus00 N - Article169.A79N13.pure00 N ≤
      ∑ p ∈ V20.survivors N, ((start N p).card.choose 2:ℝ) := Article169.A79N13.price00 hn he
  have hfee (i : ℕ) : 0 ≤ Article169.Next75A17.fee N i := sum_nonneg fun _ _ ↦ abs_nonneg _
  have hp := P13.hpos (above hn)
  linarith only [h0,A78N17.net_eq N,Net78.price hn he,hp,div_nonneg hp.le (Real.log_natCast_nonneg N),
    hfee 1,hfee 2,hfee 4,hfee 5,hfee 8,Article169.A77N04.early_pairs N,
    joint_coarse a hn he,B81N20.signed_rows hn he,B81N20.gain_rows hn he,root a hn he,
    hard_le a hn,R71A08.base_tight hn he,Band55.total_nonneg N]

theorem fine_net (hn : threshold ≤ N) (he : Even N) :
    0.9902181740600399766 * (H N + 0.999999999999 * (H N / Real.log N)) +
      0.356 * plus00 N + 0.178 * A79N13.sideErr N + 0.178 * Next75A17.tripleErr N + 0.018 * Article169.A77N04.tailFee N + 0.0788125 * A80N04.newFee N +
      earlyRebate N + rebate N -
      0.17800000000000178 * (full a + (fee a 1 + fee a 2 + fee a 3)) +
      0.178 * hard a - 0.178 * Base58.triples N ≤ Exact78.total N + A80N04.signedPick N := by
  rw [Exact78.identity,Unified77.identity,BG01.transpose hn,← J11a.rough_eq hn]
  rw [show sumAP N (Sift.small N ordinary) (fun _ ↦ 1) = Book52.sift N ordinary from rfl]
  have h0 : 0.01651472386280223624 * (T09.X N * Q11.density (Sift.small N ordinary)) +
      2 * plus00 N - Article169.A79N13.pure00 N ≤
      ∑ p ∈ V20.survivors N, ((start N p).card.choose 2:ℝ) := Article169.A79N13.price00 hn he
  have hfee (i : ℕ) : 0 ≤ Article169.Next75A17.fee N i := sum_nonneg fun _ _ ↦ abs_nonneg _
  have hp := P13.hpos (above hn)
  linarith only [h0,A78N17.net_eq N,Net78.price hn he,hp,div_nonneg hp.le (Real.log_natCast_nonneg N),
    hfee 1,hfee 2,hfee 4,hfee 5,hfee 8,Article169.A77N04.early_pairs N,
    joint_fine a hn he,B81N20.Fine.signed_rows hn he,B81N20.gain_rows hn he,root a hn he,
    hard_le a hn,R71A08.base_tight hn he,Band55.total_nonneg N]

end Balance
open private Article169.A81N13.net Article169.A81N13.current from A81N13
theorem balance (hn : threshold ≤ N) (he : Even N) :
    0.9568625335572738966 * H N + 0.99004106448698993551 * (H N / log N) +
      0.356 * A78N17.plus00 N + 0.178 * (Window79.extra N + A80N13.uplift N + B81N20.recovered N) -
      0.17800000000000178 * (full a + (fee a 1 + fee a 2 + fee a 3)) +
      0.178 * hard a - 0.178 * Base58.triples N ≤
      Exact78.total N + A79N04.refund N - Balance78.spent N := by
  have hp := P13.hpos (above hn)
  have hh := div_nonneg hp.le (log_natCast_nonneg N)
  unfold B81N20.recovered
  rcases max_choice (B81N20.margin N + (500/89) * retainedRebate N)
    (A80N04.extra N - Window79.extra N + B81N20.delta N + (500/89) * rebate N) with h|h
  · rw [h]
    unfold B81N20.margin A81N13.extra Window79.extra A80N13.uplift A79N13.returned
    linarith only [net_lower a hn he,A79N04.reserve_identity hn,Article169.A81N13.net hn he,hh,hp]
  rw [h]
  unfold A81N13.extra A80N04.extra A80N13.uplift A79N13.returned B81N20.delta
  linarith only [fine_net a hn he,A80N04.reserve_identity hn,Article169.A81N13.net hn he,hh,hp]

#print axioms root
#print axioms split_marked
#print axioms balance
end Rank

/-- The root returns one full copy of the marked residual. -/
theorem grouped (hn : threshold ≤ N) :
    2.00000000000002 * fee a 1 + 3.00000000000003 * fee a 2 +
    3.00000000000003 * fee a 3 + 3.00000000000003 * fee a 4 +
    1.00000000000001 * full a - hard a ≤ 0.000558000066730 * H N := by
  have h1 : 0 ≤ net a 1 := sum_nonneg fun _ _ => abs_nonneg _
  unfold fee full
  linarith only [h1,split_net a,split_marked a,a.cost,P13.hpos (above hn)]

def rankCredit (N : ℕ) :=
  A81N14.returned N + B81N14.common N + excess true N +
    1.6052 * Article169.A77N16.shared N + 2 * A81N18.Reserve.third N +
    (B81N20.recovered N - A81N20.recovered N) +
    (B81N19.combined N - A80N19.offGain80 N)

theorem rankCredit_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ rankCredit N := by
  have ht : 0 ≤ A81N14.returned N := sum_nonneg fun _ _ => le_max_left _ _
  unfold rankCredit
  linarith only [ht,B81N14.common_nn hn he,B81N14.excess_nn true hn,
    Article169.A77N16.shared_nn N,A81N18.Reserve.third_nn N,B81N20.recovered_le hn,
    A81N19.retained_gain hn,B81N19.keeps N]

theorem rank (hn : threshold ≤ N) (he : Even N) :
    0.200352862590663046 * H N +
    6.188800375842063396 * (H N / Real.log N) -
    0.000558000066730 * H N -
    B81N14.remaining N + rankCredit N < (Article169.D b170 N : ℝ) := by
  obtain ⟨a⟩ := exists_account hn he
  have hp := P13.hpos (above hn)
  have hh := div_nonneg hp.le (Real.log_natCast_nonneg N)
  have ha := B81N14.aggregate true hn
  norm_num [third, fourth, side] at ha
  unfold rankCredit B81N14.remaining B81N14.common A79N08.higher
  linarith only [hp,hh,ha,grouped a hn,before a hn he,
    balance a hn he,B81N19.off_diagonal hn he,
    A79N04.book hn,Balance78.separate hn,
    Article169.B81N14.mixed_price hn he,Article169.A77N16.exact0 hn he,
    lower_error a hn he,quartic a hn he,A81N14.signed_eq N]

#print axioms response_bound
#print axioms grouped
#print axioms rankCredit_nn
#print axioms rank

/-- Cash out the first alternative of the two-partition estimate while
keeping the increase whenever the other partition wins. -/
def saved (N : ℕ) := rankCredit N - B81N20.margin N

theorem saved_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ saved N := by
  have hr := B81N14.rent_nn N
  unfold B81N14.rent at hr
  have ht : 0 ≤ A81N14.returned N := sum_nonneg fun _ _ => le_max_left _ _
  have hb : 0 ≤ B76N08.error N := sum_nonneg fun _ _ => abs_nonneg _
  have hs : 0 ≤ shortfall N :=
    sum_nonneg fun _ _ => mul_nonneg (le_max_left _ _) (le_max_left _ _)
  have hj : 0 ≤ Next75A15.singlePairs N := sum_nonneg fun _ _ => Nat.cast_nonneg _
  have ho : B81N20.margin N ≤ B81N20.recovered N := by
    unfold B81N20.recovered
    have hm := le_max_left (B81N20.margin N + (500/89) * A81N04.retainedRebate N)
      (A80N04.extra N - Window79.extra N + B81N20.delta N + (500/89) * A81N04.rebate N)
    linarith only [hm,A81N13.extra_nonneg hn,A81N04.earlyRebate_nonneg N,
      A81N04.retainedRebate_nonneg N]
  unfold saved rankCredit B81N14.common carry Window79.extra singles
  linarith only [ht,hj,A79N16.orient_nn N,A79N08.early_nn N,hb,hs,
    A78N03.credit_nonneg N 0.222,A79N08.choice_nonneg N,A79N13.returned_nonneg N,
    A79N13.anchorErr_nonneg N,A79N13.gain_nonneg N,hr,A79N04.Estimate.fee_nonneg N,
    A80N13.uplift_nonneg hn he,Nat.cast_nonneg (α:=ℝ) (Side75A15.collisions N).card,
    B81N14.free_nn N,B81N14.excess_nn true hn,Article169.A77N16.shared_nn N,A81N18.Reserve.third_nn N,
    ho,A81N19.retained_gain hn,B81N19.keeps N]

/-- Unconditional margin for the rank bill, at the printed threshold. -/
theorem rank_margin (hn : threshold ≤ N) (he : Even N) :
    0.200005610615202708 * H N + 6.189014563191332844 * (H N / log N) + saved N <
    B81N14.remaining N + ((Article169.D b170 N : ℝ) - (3439258:ℝ)/10^12 * H N) := by
  have hp := P13.hpos (above hn)
  unfold saved B81N20.margin
  linarith only [hp,div_nonneg hp.le (Real.log_natCast_nonneg N),rank hn he]

theorem point (hn : threshold ≤ N) (he : Even N)
    (h : B81N14.remaining N ≤ 0.200005610615202708 * H N) :
    (3439258:ℝ)/10^12 * H N < (Article169.D b170 N:ℝ) := by
  linarith only [rank_margin hn he,saved_nn hn he,h,
    div_nonneg (P13.hpos (above hn)).le (Real.log_natCast_nonneg N)]

#print axioms saved_nn
#print axioms rank_margin
#print axioms point
end Article169.A85N12
