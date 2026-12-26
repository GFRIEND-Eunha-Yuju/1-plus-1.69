import Route57.Anchor57
import Route57.G17
import Route56.E15

/-! Triple reciprocal sums, a common progression error for all early triples,
and integration of the upper sieve factor on the first prime band. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 24576
open scoped Classical
namespace Article169.BM17
open Finset Real Sift Duo55 Charge55 GoldbachBelowTwo.Sieve
variable {N p q r : ℕ} {t : Finset ℕ}

/-- Exact diagonal correction for the third elementary symmetric sum. -/
theorem reciprocal_exact (S : Finset ℕ) (hp : ∀ p ∈ S, p.Prime) :
    6 * Z10.layer S 3 = Z10.mass S ^ 3 -
      3 * Z10.mass S * (∑ p ∈ S, (Z13.a p)^2) + 2 * ∑ p ∈ S, (Z13.a p)^3 := by
  suffices Z10.layer S 1 = Z10.mass S ∧
      2 * Z10.layer S 2 = Z10.mass S ^ 2 - (∑ p ∈ S, (Z13.a p)^2) ∧
      6 * Z10.layer S 3 = Z10.mass S ^ 3 -
      3 * Z10.mass S * (∑ p ∈ S, (Z13.a p)^2) + 2 * ∑ p ∈ S, (Z13.a p)^3 from this.2.2
  induction S using Finset.induction_on with
  | empty =>
    have h (k : ℕ) (hk : 0 < k) : Z10.layer ∅ k = 0 := by
      simp [Z10.layer, powersetCard_eq_empty.mpr (show (∅ : Finset ℕ).card < k by simpa using hk)]
    simp [h 1 (by decide), h 2 (by decide), h 3 (by decide), Z10.mass]
  | @insert p S h ih =>
    have hS : ∀ q ∈ S, q.Prime := fun q hq => hp q (mem_insert_of_mem hq)
    have he := hp p (mem_insert_self _ _)
    obtain ⟨h1,h2,h3⟩ := ih hS
    have hm : Z10.mass (insert p S) = Z13.a p + Z10.mass S := sum_insert h
    rw [Z10.layer_insert he h hS 0,Z10.layer_insert he h hS 1,Z10.layer_insert he h hS 2,
      Z10.layer_zero,hm,h1,sum_insert h,sum_insert h]
    unfold Z13.a at *
    refine ⟨by ring, ?_, ?_⟩
    · linear_combination h2
    · linear_combination h3 + 3 * (1 / ((p:ℝ)-1)) * h2

theorem reciprocal_upper (hn : threshold ≤ N) :
    (∑ t ∈ (early N).powersetCard 3, 1 / ((modulus t).totient:ℝ)) ≤
      (0.435286014:ℝ)^3 / 6 := by
  have h := pow_le_pow_left₀ (Z10.mass_nonneg _ (BD05.early_prime N)) (BD05.early_mass hn) 3
  refine (Z10.layer_le _ (BD05.early_prime N) 3).trans ?_
  simpa only [show ((3:ℕ).factorial:ℝ) = 6 by norm_num [Nat.factorial]] using
    (div_le_div_of_nonneg_right h (by norm_num : (0:ℝ) ≤ 6))

private theorem in_early (hp : p ∈ J12a.band N 0) : p ∈ early N :=
  mem_filter.mpr ⟨(mem_filter.mp hp).1, by rw [(mem_filter.mp hp).2]; decide⟩

/-- The anchor set selects exactly the hitting primes in the first band. -/
theorem anchor_eq (N : ℕ) :
    (∑ p ∈ V20.survivors N, ((Anchor57.start N p).card.choose 3 : ℝ)) =
    ∑ t ∈ (J12a.band N 0).powersetCard 3, V04.restricted N ordinary (fun _ => 1) (modulus t) := by
  simp only [← Prime55.count_eq,S14.count,← sum_boole]
  rw [sum_comm (s := (J12a.band N 0).powersetCard 3)]
  refine sum_congr rfl fun p _ => ?_
  rw [sum_boole,← card_powersetCard]
  have hpr (q : ℕ) (hq : q ∈ J12a.band N 0) := BD05.early_prime N q (in_early hq)
  congr 2
  ext t
  rw [mem_filter,mem_powersetCard,mem_powersetCard]
  constructor
  · rintro ⟨hs,hc⟩
    have h : t ⊆ J12a.band N 0 := hs.trans (filter_subset _ _)
    exact ⟨⟨h,hc⟩,(Q10.forall_dvd_iff_prod_dvd t _ (fun q hq => hpr q (h hq))).mp
      (fun _ hq => (mem_filter.mp (hs hq)).2)⟩
  · rintro ⟨⟨hs,hc⟩,hd⟩
    have h := (Q10.forall_dvd_iff_prod_dvd t _ (fun q hq => hpr q (hs hq))).mpr hd
    exact ⟨fun q hq => mem_filter.mpr ⟨hs hq,h q hq⟩,hc⟩

section Mixed
open Kernel53 Scheme53 Ideal53 Ux17

variable {s : Finset (Finset ℕ)} {D : Finset ℕ → ℝ}

/-- Across different label lists, the large prime factors still determine the whole mark. -/
private theorem mixed_tail (hn : threshold ≤ N) (hs : ∀ t ∈ s, ∃ l, t ∈ eligible N l)
    (D : Finset ℕ → ℝ) (hu : ∀ t ∈ s, (modulus t:ℝ) * Kernel53.level N ordinary (D t) ≤
      (N:ℝ)^(0.499899:ℝ)) (up : Bool) :
    (∑ t ∈ s, |test up N (modulus t) ordinary (D t) (realAP N) -
      center up N (modulus t) ordinary (D t)|) ≤ ∑ m ∈ Wider51.slice N, |Ux17.E N m| := by
  let P := (modulus (small N ordinary)).divisors
  let w (x : Finset ℕ × ℕ) := Kernel53.coeff up N ordinary (D x.1) x.2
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
  have hsub : R.image F ⊆ Wider51.slice N := by
    intro m hm
    obtain ⟨⟨t,q⟩,hx,rfl⟩ := mem_image.mp hm
    obtain ⟨htq,hw⟩ := mem_filter.mp hx
    obtain ⟨ht,hq⟩ := mem_product.mp htq
    have hq' := (Nat.mem_divisors.mp hq).1
    obtain ⟨_,hte⟩ := hs t ht
    change Nat.lcm (modulus t) q ∈ _
    rw [(T02.coprime_of_dvd hte hq').lcm_eq_mul]
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨T02.modulus_mul_pos hte hq',Nat.le_floor ?_⟩,
      (T02.coprime_mul hte hq').symm⟩
    rw [Nat.cast_mul]
    have hqle := (T17.coeff_bounds (D := D t) hn ho up hq).2 hw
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
      exact mul_le_of_le_one_left (abs_nonneg _) (T17.coeff_bounds (D := D x.1) hn ho up
        (mem_product.mp (mem_filter.mp hx).1).2).1
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => abs_nonneg _

variable {B : ℝ}

private theorem mixed_base (hn : threshold ≤ N) (hs : ∀ t ∈ s, ∃ l, t ∈ eligible N l)
    (hu : ∀ t ∈ s, (modulus t:ℝ) * level N ordinary (D t) ≤ (N:ℝ)^(0.499899:ℝ)) :
    (∑ t ∈ s, |Ux17.E N (modulus t)|) ≤ ∑ m ∈ Wider51.slice N, |Ux17.E N m| := by
  have hN : (1:ℝ) ≤ N := by exact_mod_cast (show 1 < N from above hn).le
  have hsub : s.image modulus ⊆ Wider51.slice N := by
    intro m hm
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hm
    obtain ⟨_,he⟩ := hs t ht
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
private theorem mixed_center (hn : threshold ≤ N) (hs : ∀ t ∈ s, ∃ l, t ∈ eligible N l)
    (hu : ∀ t ∈ s, (modulus t:ℝ) * level N ordinary (D t) ≤ (N:ℝ)^(0.499899:ℝ))
    (up : Bool) (hB : 0 ≤ B) (hb : ∀ t ∈ s, |T04.beta up N ordinary (D t)| ≤ B) :
    (∑ t ∈ s, |Ux17.center up N (modulus t) ordinary (D t) -
      price up N (modulus t) ordinary (D t) (T09.X N)|) ≤
      B * ∑ m ∈ Wider51.slice N, |Ux17.E N m| := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (mixed_base hn hs hu) hB)
  rw [mul_sum]
  refine sum_le_sum fun t ht => ?_
  rw [Ux17.center, T04.center, add_sub_cancel_left, abs_mul]
  exact mul_le_mul_of_nonneg_right (hb t ht) (abs_nonneg _)

/-- The tail and the base give a single absolute error estimate for the ideal prices. -/
theorem mixed_abs_sum (hn : threshold ≤ N) (hs : ∀ t ∈ s, ∃ l, t ∈ eligible N l)
    (hu : ∀ t ∈ s, (modulus t:ℝ) * level N ordinary (D t) ≤ (N:ℝ)^(0.499899:ℝ))
    (up : Bool) (hB : 0 ≤ B) (hb : ∀ t ∈ s, |T04.beta up N ordinary (D t)| ≤ B) :
    (∑ t ∈ s, |test up N (modulus t) ordinary (D t) (realAP N) -
      price up N (modulus t) ordinary (D t) (T09.X N)|) ≤
      (1 + B) * ∑ m ∈ Wider51.slice N, |Ux17.E N m| := by
  rw [add_mul, one_mul]
  refine le_trans ?_ (add_le_add (mixed_tail hn hs D hu up)
    (mixed_center hn hs hu up hB hb))
  rw [← sum_add_distrib]
  exact sum_le_sum fun _ _ => abs_sub_le _ _ _

end Mixed

open BG17
open private Article169.BG17.fits from Route57.G17

/-- The ten label classes together spend a single tail and a single base budget. -/
theorem error (hn : threshold ≤ N) (he : Even N) :
    (∑ t ∈ (early N).powersetCard 3, BG17.err N t) ≤ 3 * totalErr N := by
  rw [show (3:ℝ) = 1 + 2 by norm_num]
  refine mixed_abs_sum (D := BE07.radius N) hn ?_ (fun _ ht => support hn ht)
    true (by norm_num) (fun _ _ => BL17.beta_le_two hn he _ _)
  intro t ht
  obtain ⟨l,_,hl⟩ := Article169.BG17.fits hn ht
  exact ⟨l,hl⟩

private def x (N p : ℕ) := log p / log N

private theorem in_band (hn : threshold ≤ N) (hp : p ∈ J12a.band N 0) :
    100/1149 ≤ x N p ∧ x N p ≤ 0.105 := by
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have h0 := zero_lt_one.trans hN
  have hpr := BD05.early_prime N _ (in_early hp)
  obtain ⟨hr,ho⟩ := mem_sdiff.mp (BL09.band_subset hn (by decide : 0 < 16) hp)
  have hlo : Cut.z N (Range52.edge 0) ≤ p := le_of_not_gt fun h =>
    ho (mem_filter.mpr ⟨mem_range.mpr h,hpr⟩)
  have hu : p < Cut.z N (Range52.edge (0+1)) := mem_range.mp (mem_filter.mp hr).1
  rw [show Range52.edge 0 = 100/1149 by norm_num [Range52.edge,Tables.edges,List.getD]] at hlo
  rw [show Range52.edge (0+1) = 0.105 by norm_num [Range52.edge,Tables.edges,List.getD]] at hu
  rw [x,le_div_iff₀ (log_pos hN),div_le_iff₀ (log_pos hN),← log_rpow h0,← log_rpow h0]
  exact ⟨log_le_log (by positivity) (Nat.ceil_le.mp hlo),
    log_le_log (by exact_mod_cast hpr.pos) (Nat.lt_ceil.mp hu).le⟩

private def line (u : ℝ) := 7.02218607 * u - 0.53507276

/-- A secant for the reciprocal on the entire three-prime interval. -/
private theorem secant {u : ℝ} (hl : 3*(100/1149) ≤ u) (hr : u ≤ 0.315) :
    3.562588 / ((0.499899-u)*1149/100) + 1/10^6 ≤ line u := by
  have h : 0 < (0.499899-u)*1149/100 := by linarith only [hr]
  rw [← le_sub_iff_add_le, div_le_iff₀ h, line]
  linarith only [hl,hr,mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hr)]

/-- Use the actual product in the sieve radius, with all three labels zero. -/
theorem factor000 (hn : threshold ≤ N) (hp : p ∈ J12a.band N 0)
    (hq : q ∈ J12a.band N 0) (hr : r ∈ J12a.band N 0)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    Kernel53.factor true N ordinary (BE07.radius N {p,q,r}) ≤
      7.02218607 * (log p / log N + log q / log N + log r / log N) - 0.53507276 := by
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have h0 := zero_lt_one.trans hN
  let u := x N p + x N q + x N r
  have hl : 3*(100/1149) ≤ u := by
    unfold u
    linarith only [(in_band hn hp).1,(in_band hn hq).1,(in_band hn hr).1]
  have hu : u ≤ 0.315 := by
    unfold u
    linarith only [(in_band hn hp).2,(in_band hn hq).2,(in_band hn hr).2]
  have pow (l : ℕ) (h : l ∈ J12a.band N 0) : (N:ℝ) ^ x N l = l := by
    have hpos := (BD05.early_prime N l (in_early h)).pos
    rw [rpow_def_of_pos h0,x,mul_div_cancel₀ _ (log_pos hN).ne',exp_log (by exact_mod_cast hpos)]
  have hd : (N:ℝ)^(0.499899-u) ≤ BE07.radius N {p,q,r} := by
    rw [BE07.radius,modulus,prod_insert (by simp [hpq,hpr] : p ∉ ({q,r} : Finset ℕ)),
      prod_pair hqr,Nat.cast_mul,Nat.cast_mul,rpow_sub h0]
    unfold u
    rw [rpow_add h0,rpow_add h0,pow _ hp,pow _ hq,pow _ hr,mul_assoc]
  have ha : 0 < (0.499899-u)*1149/100 := by linarith only [hu]
  refine le_trans (BL07.ordinary_le hn hd ha ?_ ?_) (secant hl hu)
  · unfold ordinary
    exact le_of_eq (by ring)
  · rw [buchstabF_on_zero_three _ ha (by linarith only [hl])]
    exact div_le_div_of_nonneg_right BD07.constant_upper ha.le

private def major (N : ℕ) (z : BG17.Triple) :=
  line (x N z.1 + x N z.2.1 + x N z.2.2) * Z13.a z.1 * Z13.a z.2.1 * Z13.a z.2.2

private theorem integrate (N : ℕ) (S : Finset ℕ) :
    (∑ z ∈ S ×ˢ S ×ˢ S, major N z) =
    (3 * 7.02218607 * (∑ p ∈ S, x N p * Z13.a p) - 0.53507276 * Z10.mass S) *
      Z10.mass S ^ 2 := by
  have h (p q r : ℕ) : major N (p,q,r) =
      7.02218607 * ((x N p * Z13.a p) * Z13.a q * Z13.a r) +
      7.02218607 * (Z13.a p * (x N q * Z13.a q) * Z13.a r) +
      7.02218607 * (Z13.a p * Z13.a q * (x N r * Z13.a r)) -
      0.53507276 * (Z13.a p * Z13.a q * Z13.a r) := by
    unfold major line
    ring
  simp only [sum_product, h, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul]
  change _ = (3 * 7.02218607 * (∑ p ∈ S, x N p * Z13.a p) -
    0.53507276 * (∑ p ∈ S, Z13.a p)) * (∑ p ∈ S, Z13.a p) ^ 2
  ring

private theorem integral (hn : threshold ≤ N) :
    (∑ z ∈ J12a.band N 0 ×ˢ J12a.band N 0 ×ˢ J12a.band N 0, major N z) ≤
      6 * 0.001632636786 := by
  rw [integrate]
  have hu : Z10.mass (J12a.band N 0) ≤ 0.187682164 := by
    refine le_trans (BL09.band_numeric hn (by decide : 0 < 16)) ?_
    norm_num [BL09.width,List.getD]
  have hl : 0.187682162 ≤ Z10.mass (J12a.band N 0) := BD11.band0 hn
  have hm : (∑ p ∈ J12a.band N 0, x N p * Z13.a p) ≤ 0.105 - 100/1149 + 1/10^12 := by
    have h := BE15.moment hn (by decide : 0 < 16)
    rw [show Range52.edge 0 = 100/1149 by norm_num [Range52.edge,Tables.edges,List.getD],
      show Range52.edge (0+1) = 0.105 by norm_num [Range52.edge,Tables.edges,List.getD]] at h
    simpa only [x,Z13.a,div_eq_mul_inv,one_mul] using h
  have hc : 3 * 7.02218607 * (∑ p ∈ J12a.band N 0, x N p * Z13.a p) -
      0.53507276 * Z10.mass (J12a.band N 0) ≤ 0.278096051867 := by
    linarith only [hl,hm]
  exact (mul_le_mul hc (pow_le_pow_left₀ (by linarith only [hl]) hu 2) (sq_nonneg _)
    (by norm_num)).trans (by norm_num)

private theorem major_nonneg (hn : threshold ≤ N) {z : BG17.Triple}
    (hz : z ∈ J12a.band N 0 ×ˢ J12a.band N 0 ×ˢ J12a.band N 0) : 0 ≤ major N z := by
  rcases z with ⟨p,q,r⟩
  simp only [mem_product] at hz
  obtain ⟨hp,hq,hr⟩ := hz
  have ha (d : ℕ) (hd : d ∈ J12a.band N 0) : 0 ≤ Z13.a d :=
    div_nonneg zero_le_one (sub_nonneg.mpr
      (by exact_mod_cast (BD05.early_prime N _ (in_early hd)).one_le))
  refine mul_nonneg (mul_nonneg (mul_nonneg ?_ (ha p hp)) (ha q hq)) (ha r hr)
  change 0 ≤ line (x N p + x N q + x N r)
  unfold line
  linarith only [(in_band hn hp).1,(in_band hn hq).1,(in_band hn hr).1]

/-- Integrated upper price on the unordered class with labels [0,0,0]. -/
theorem main000 (hn : threshold ≤ N) (he : Even N) :
    (∑ t ∈ (J12a.band N 0).powersetCard 3, BG17.main N t) ≤
      0.001632636786 * (T09.X N * Q11.density (small N ordinary)) := by
  let X := T09.X N * Q11.density (small N ordinary)
  have hX : 0 ≤ X := mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  have h := BG17.ordered (J12a.band N 0) (BG17.main N) (fun z => X * major N z)
    (fun _ hz => mul_nonneg hX (major_nonneg hn hz))
    (fun _ hp _ hq _ hr hpq hpr hqr => BG17.price_le he (in_early hp) (in_early hq)
      (in_early hr) hpq hpr hqr (factor000 hn hp hq hr hpq hpr hqr))
  rw [← mul_sum] at h
  change _ ≤ 0.001632636786 * X
  linarith only [h, mul_le_mul_of_nonneg_left (integral hn) hX]

/-- Every subfamily can use the same discrepancy bound, regardless of its labels. -/
theorem sieve (hn : threshold ≤ N) (he : Even N) {S : Finset (Finset ℕ)}
    (hs : S ⊆ (early N).powersetCard 3) :
    (∑ t ∈ S, V04.restricted N ordinary (fun _ => 1) (modulus t)) ≤
      (∑ t ∈ S, BG17.main N t) + 3 * totalErr N := by
  have h : (∑ t ∈ S, BG17.err N t) ≤ 3 * totalErr N :=
    (sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => abs_nonneg _).trans (error hn he)
  refine le_trans ?_ (add_le_add le_rfl h)
  rw [← sum_add_distrib]
  refine sum_le_sum fun t _ => (Test53.tests hn he (by norm_num [ordinary] : 0 < ordinary)
    (modulus t) (BE07.radius N t)).2.trans ?_
  rw [add_comm,← sub_le_iff_le_add]
  exact le_abs_self _

/-- The actual third binomial moment of the anchor count, retaining the error. -/
theorem explicit000 (hn : threshold ≤ N) (he : Even N) :
    (∑ p ∈ V20.survivors N, ((Anchor57.start N p).card.choose 3 : ℝ)) ≤
      0.021064856 * H N + 3 * totalErr N := by
  rw [anchor_eq]
  have hs : (J12a.band N 0).powersetCard 3 ⊆ (early N).powersetCard 3 := by
    intro t ht
    obtain ⟨h,hc⟩ := mem_powersetCard.mp ht
    exact mem_powersetCard.mpr ⟨fun _ hp => in_early (h hp),hc⟩
  have hl : 0 < log N := by linarith only [K15.huge hn]
  have hc : 0 < CN N := by linarith only [Sector.cn N]
  have h := (mul_le_mul_of_nonneg_left (BD10.density hn he) (BL01.mass_nonneg N)).trans
    (mul_le_mul_of_nonneg_right (BL01.mass_le hn) (by positivity))
  refine (sieve hn he hs).trans (add_le_add ((main000 hn he).trans ?_) le_rfl)
  refine (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 0.001632636786)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (by norm_num : (0.001632636786:ℝ) * 1.000001 * 12.90234 ≤ 0.021064856)
    (P13.hpos (above hn)).le)
  unfold H
  exact le_of_eq (by ring)

theorem bound000 (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    (∑ p ∈ V20.survivors N, ((Anchor57.start N p).card.choose 3 : ℝ)) ≤
      0.021064857 * H N := by
  linarith only [explicit000 hn he,Band55.small_error hn hb,P13.hpos (above hn)]

open Filter in
theorem eventual000 : ∀ᶠ N : ℕ in atTop, Even N →
    (∑ p ∈ V20.survivors N, ((Anchor57.start N p).card.choose 3 : ℝ)) ≤
      0.021064857 * H N := by
  filter_upwards [Prefix54.eventual, eventually_ge_atTop threshold] with N hb hn he
  exact bound000 hn he hb

end Article169.BM17
