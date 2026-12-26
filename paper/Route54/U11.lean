import Route52.J11a
import Route52.L12

/-! A longer odd harmonic majorant for the ordinary density.

We adapt the disjoint large-prime blocks of T11 at height 5/2. A linear
minorant for the truncated block keeps the upper endpoint contribution.
The Euler correction uses the paired tail from L04. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 16384
open scoped Classical
namespace Article169.Ux11
open Finset Sift Moment Real Filter

variable {N p : ℕ}

private def band (N : ℕ) := F11.eligible N (L12.primeBand N (2*ordinary))
private def A (N : ℕ) := ordinary * log N

private theorem scale (hn : threshold ≤ N) : 10^12 ≤ A N := by
  unfold A ordinary
  linarith only [Sector.at_tower hn]

private theorem info (hp : p ∈ band N) :
    p.Prime ∧ Cut.low N ≤ p ∧ ¬p ∣ N := by
  obtain ⟨hm,hd⟩ := mem_filter.mp hp
  obtain ⟨hu,ho⟩ := mem_sdiff.mp hm
  have h := (mem_filter.mp hu).2
  exact ⟨h,le_of_not_gt fun ht => ho (mem_filter.mpr ⟨mem_range.mpr ht,h⟩),hd⟩

private theorem large (hn : threshold ≤ N) (hp : p ∈ band N) : (10:ℝ)^16 ≤ p := by
  have hN : (0:ℝ) < N := by exact_mod_cast (show 0 < N from zero_lt_one.trans (above hn))
  have h := Moment.large hn
  rw [mul_comm, ← rpow_def_of_pos hN] at h
  exact (Sector.at_tower hn).trans (h.trans (Nat.ceil_le.mp (info hp).2.1))

private theorem recip_lower (hn : threshold ≤ N) :
    0.69314 ≤ ∑ p ∈ band N, 1/(p:ℝ) := by
  have h : log ((2*ordinary)/ordinary) - 1/10^11 ≤ ∑ p ∈ band N, Z13.a p :=
    L12.prefix_lower hn (by norm_num [ordinary]) (by norm_num [ordinary])
  rw [mul_div_cancel_right₀ _ (by norm_num [ordinary] : ordinary ≠ 0)] at h
  refine le_trans (b := 0.999999 * ∑ p ∈ band N, Z13.a p)
    (by linarith only [h,log_two_gt_d9]) ?_
  rw [mul_sum]
  refine sum_le_sum fun p hp => ?_
  have hl := large hn hp
  rw [Z13.a, ← mul_div_assoc, div_le_div_iff₀ (by linarith) (by linarith)]
  linarith

private theorem moment_upper (hn : threshold ≤ N) :
    ∑ p ∈ band N, log p / (p:ℝ) ≤ A N + 8 := by
  let u := Cut.z N (2 * ordinary)
  let l := J02.bound N
  have hl : 2 ≤ l := J02.two_le_bound hn
  have hN : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N from Nat.le_of_lt (above hn))
  have hle : l ≤ u := (Nat.sub_le _ 1).trans
    (Nat.ceil_mono (rpow_le_rpow_of_exponent_le hN (by norm_num [ordinary])))
  have sub : band N ⊆ u.primesLE \ l.primesLE := by
    intro p hp
    obtain ⟨h,hz,_⟩ := info hp
    have hm : p ∈ primes u := (mem_sdiff.mp (mem_filter.mp hp).1).1
    change ⌈(N : ℝ)^ordinary⌉₊ ≤ p at hz
    refine mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨(mem_range.mp (mem_filter.mp hm).1).le,h⟩,?_⟩
    intro hh
    have := Nat.le_of_mem_primesLE hh
    unfold l J02.bound at *
    omega
  have ht : Window.B u - Window.B l ≤ A N + 8 := by
    have h : log u ≤ 2*ordinary * log N + 1 :=
      (R51.log_z hn (show 0.01 ≤ 2*ordinary by norm_num [ordinary])).2
    have h' : ordinary * log N - 1 ≤ log l := J02.le_log_bound hn
    unfold A
    linarith only [h,h',(Window.bracket (hl.trans hle)).2,(Window.bracket hl).1]
  refine le_trans ?_ ht
  rw [Window.B,Window.B,← sum_sdiff_eq_sub (Nat.primesLE_mono hle)]
  refine le_trans (sum_le_sum (s := band N) (g := fun p : ℕ => log p / ((p:ℝ)-1)) ?_)
    (sum_le_sum_of_subset_of_nonneg sub ?_)
  · intro p hp
    have h := large hn hp
    exact div_le_div_of_nonneg_left (log_nonneg (by linarith)) (by linarith) (by linarith)
  · intro p hp _
    have h : (1:ℝ) ≤ p := by
      exact_mod_cast (Nat.prime_of_mem_primesLE (mem_sdiff.mp hp).1).one_le
    exact div_nonneg (log_nonneg h) (sub_nonneg.mpr h)

private theorem ramp_lower (L : ℝ) (k : ℕ) :
    (gap L 1)^2 ≤ 4 * (∑ i ∈ range k, ramp L (2*i+1)) + (gap L (2*k+1))^2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ,show 2*k.succ+1 = 2*k+1+2 by omega]
    let n := 2*k+1
    have h : (0:ℝ) < n := by unfold n; positivity
    have hh := log_le_sub_one_of_pos (show 0 < (↑(n+2:ℕ):ℝ) / n by positivity)
    rw [log_div (by positivity) h.ne'] at hh
    have ht : gap L n - gap L (n+2) ≤ 2/(n:ℝ) := by
      have he : (↑(n+2:ℕ):ℝ) / n - 1 = 2/(n:ℝ) := by push_cast; field_simp; ring
      have h₁ : 0 ≤ gap L (n+2) := le_max_right _ _
      have h₂ : L - log ↑(n+2:ℕ) ≤ gap L (n+2) := le_max_left _ _
      rw [sub_le_iff_le_add, gap, max_le_iff]
      exact ⟨by linarith only [hh,he,h₂],add_nonneg (by positivity) h₁⟩
    have hb := mul_le_mul_of_nonneg_left ht (show 0 ≤ gap L n from le_max_right _ _)
    rw [show gap L n * (2/(n:ℝ)) = 2*ramp L n by unfold ramp; ring] at hb
    change _ ≤ 4 * (_ + ramp L n) + (gap L (n+2))^2
    linarith only [ih,hb,sq_nonneg (gap L n-gap L (n+2))]

private def pair (t : ℕ × ℕ) := t.1 * (2*t.2+1)
private def box (N : ℕ) := band N ×ˢ range (Cut.low N / 2)

/-- The difference of the two squared gaps dominates the tangent at L = A.
For L above A this bound is exact at the ideal endpoint. -/
private theorem block (hn : threshold ≤ N) (hp : p ∈ band N) :
    4 * (A N)^2 * (1/(p:ℝ)) - 2 * A N * (log p / (p:ℝ)) ≤
      4 * ∑ i ∈ range (Cut.low N / 2), ramp (2*(1.25*(A N+4))+320) (pair (p,i)) := by
  let L := 2.5*A N - log p
  let k := Cut.low N / 2
  have h0 : (0:ℝ) < p := by exact_mod_cast (info hp).1.pos
  have hz : A N ≤ log (Cut.low N) :=
    (R51.log_z hn (show 0.01 ≤ ordinary by norm_num [ordinary])).1
  have hlow : (0:ℝ) < Cut.low N := by
    exact_mod_cast (show 0 < Cut.low N from lt_of_lt_of_le (by decide : 0 < 3)
      (R51.three_le_z hn (by norm_num [ordinary])))
  have hA : 0 ≤ A N := by linarith only [scale hn]
  have he : gap L (2*k+1) ≤ max (L - A N) 0 := by
    have h₂ := log_le_log hlow (Nat.cast_le.mpr (show Cut.low N ≤ 2*k+1 by unfold k; omega))
    unfold gap
    exact max_le_max (by linarith only [h₂,hz]) le_rfl
  have hsq := pow_le_pow_left₀ (show 0 ≤ gap L (2*k+1) from le_max_right _ _) he 2
  have hr := ramp_lower L k
  have ht : 4 * (A N)^2 - 2 * A N * log p ≤ 4 * ∑ i ∈ range k, ramp L (2*i+1) := by
    have hh : L ≤ gap L 1 := by simp [gap]
    have hs := mul_le_mul_of_nonneg_left hh hA
    by_cases hl : L ≤ A N
    · rw [max_eq_right (sub_nonpos.mpr hl)] at hsq
      have hh₁ := sq_nonneg (gap L 1 - A N)
      dsimp only [L] at hsq hr hs hh₁ ⊢
      linarith only [hr,hsq,hs,hh₁]
    · have hl' := le_of_not_ge hl
      rw [max_eq_left (sub_nonneg.mpr hl')] at hsq
      have h₁ := pow_le_pow_left₀ (hA.trans hl') hh 2
      dsimp only [L] at hsq hr h₁ ⊢
      linarith only [hr,hsq,h₁]
  have hi : (∑ i ∈ range k, ramp L (2*i+1)) / (p:ℝ) ≤
      ∑ i ∈ range k, ramp (2*(1.25*(A N+4))+320) (pair (p,i)) := by
    rw [sum_div]
    refine sum_le_sum fun i _ => ?_
    simp only [ramp, gap, pair, Nat.cast_mul, log_mul h0.ne'
      (show (↑(2*i+1:ℕ):ℝ) ≠ 0 by positivity)]
    rw [div_div, mul_comm (↑(2*i+1:ℕ):ℝ)]
    exact div_le_div_of_nonneg_right (max_le_max (by unfold L; linarith) le_rfl) (by positivity)
  have ht' := div_le_div_of_nonneg_right ht h0.le
  rw [mul_div_assoc] at ht'
  refine le_trans (le_of_eq ?_) (ht'.trans (mul_le_mul_of_nonneg_left hi (by norm_num)))
  ring

private theorem inj (N : ℕ) : Set.InjOn pair (box N : Set (ℕ × ℕ)) := by
  rintro ⟨p,i⟩ hp ⟨q,j⟩ hq eq
  obtain ⟨hp,hi⟩ := mem_product.mp hp
  obtain ⟨hq,hj⟩ := mem_product.mp hq
  change p * (2*i+1) = q * (2*j+1) at eq
  have hd : p ∣ q*(2*j+1) := eq ▸ dvd_mul_right p _
  have e : p = q := by
    rcases (info hp).1.dvd_mul.mp hd with h | h
    · exact (Nat.prime_dvd_prime_iff_eq (info hp).1 (info hq).1).mp h
    have := Nat.le_of_dvd (by omega : 0 < 2*j+1) h
    have hz : Cut.low N ≤ p := (info hp).2.1
    have hj' : j < Cut.low N / 2 := mem_range.mp hj
    omega
  subst q
  have := Nat.eq_of_mul_eq_mul_left (info hp).1.pos eq
  congr 1
  omega

private theorem extra (hn : threshold ≤ N) :
    0.77255 * (A N)^2 ≤ 4 * ∑ n ∈ (box N).image pair, ramp (2*(1.25*(A N+4))+320) n := by
  rw [sum_image (inj N),box,sum_product]
  have hh := sum_le_sum (s := band N) (fun p hp => block hn hp)
  rw [sum_sub_distrib, ← mul_sum, ← mul_sum, ← mul_sum] at hh
  have ha : 0 ≤ A N := by linarith only [scale hn]
  refine le_trans ?_ hh
  linarith only [ha,mul_le_mul_of_nonneg_left (recip_lower hn) (sq_nonneg (A N)),
    mul_le_mul_of_nonneg_left (moment_upper hn) ha,mul_le_mul_of_nonneg_right (scale hn) ha]

private def shell (N : ℕ) :=
  ((whole N).powerset ×ˢ X07.J).image (fun z => modulus z.1 * z.2^2)

private theorem disjoint (hn : threshold ≤ N) (he : Even N) :
    Disjoint (shell N) ((box N).image pair) := by
  refine disjoint_left.mpr fun n hs hb => ?_
  obtain ⟨⟨t,j⟩,ht,rfl⟩ := mem_image.mp hs
  obtain ⟨⟨q,i⟩,hq,e⟩ := mem_image.mp hb
  obtain ⟨ht,hj⟩ := mem_product.mp ht
  have hq : q ∈ band N := (mem_product.mp hq).1
  obtain ⟨hp,hlo,hnd⟩ := info hq
  have hd : q ∣ modulus t * j^2 := by
    change q * (2*i+1) = modulus t * j^2 at e
    rw [← e]
    exact dvd_mul_right _ _
  rcases hp.dvd_mul.mp hd with h | h
  · have pr : ∀ r ∈ t, Nat.Prime r := fun r hr => (spec he r (mem_powerset.mp ht hr)).1
    have hq' := Nat.mem_primeFactors.mpr ⟨hp,h,(mp pr).ne'⟩
    rw [show (modulus t).primeFactors = t from Nat.primeFactors_prod pr] at hq'
    have hw := mem_powerset.mp ht hq'
    rcases mem_union.mp hw with h | h
    · have hh := J02.small_le_bound hn h
      unfold J02.bound at hh
      unfold Cut.low Cut.z at hlo
      have := hp.two_le
      omega
    · exact hnd (Nat.dvd_of_mem_primeFactors (mem_filter.mp h).1)
  · have hle : q ≤ j := Nat.le_of_dvd (X07.spec j hj).2.1 (hp.dvd_of_dvd_pow h)
    have hq0 : 160 < q := by
      have h : (160:ℝ) < q := by linarith only [large hn hq]
      exact_mod_cast h
    obtain ⟨k,hk,hh⟩ := mem_image.mp hj
    have hk' := mem_range.mp hk
    change 2*k+1 = j at hh
    omega

/-- The extra odd multiples cannot occur among the square dilates. -/
theorem mass_bound (hn : threshold ≤ N) (he : Even N) :
    1.23 * mass (whole N) ≤ 0.91292 * ordinary * log N := by
  let s := whole N
  let a := A N + 4
  have h : ∑ p ∈ s, log p / (p+1) ≤ a := small_moment hn he
  have ha : 10^12 ≤ A N := scale hn
  have pos : 0 < a := by unfold a; linarith
  have hs : ∀ p ∈ s, Nat.Prime p := fun p hp => (spec he p hp).1
  have ho : 2 ∉ s := fun h => (spec he 2 h).2.false
  have ht (t : Finset ℕ) (ht : t ∈ s.powerset) :
      0 < modulus t ∧ Odd (modulus t) := by
    have hm := mp (fun p hp => hs p (mem_powerset.mp ht hp))
    refine ⟨hm, Nat.not_even_iff_odd.mp fun hh => ?_⟩
    have hw := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,even_iff_two_dvd.mp hh,hm.ne'⟩
    rw [show (modulus t).primeFactors = t from Nat.primeFactors_prod
      (fun p hp => hs p (mem_powerset.mp ht hp))] at hw
    exact ho (mem_powerset.mp ht hw)
  have odd : ∀ n ∈ shell N ∪ (box N).image pair, Odd n := by
    intro n hmem
    rcases mem_union.mp hmem with hh | hh
    · obtain ⟨⟨t,j⟩,hz,rfl⟩ := mem_image.mp hh
      obtain ⟨h₁,h₂⟩ := mem_product.mp hz
      exact (ht t h₁).2.mul ((X07.spec j h₂).1.pow)
    obtain ⟨⟨q,i⟩,hz,rfl⟩ := mem_image.mp hh
    have hq : q ∈ band N := (mem_product.mp hz).1
    have hq' : (2:ℝ) < q := by linarith only [large hn hq]
    exact ((info hq).1.odd_of_ne_two (by exact_mod_cast hq'.ne')).mul ⟨i,rfl⟩
  have u := odd_sum (show 0 ≤ 2*(1.25*a)+320 by positivity) _ odd
  rw [sum_union (disjoint hn he),shell,
    sum_image (X03.inj s X07.J hs fun j hj => (X07.spec j hj).2.1),sum_product] at u
  have hh : (∑ t ∈ s.powerset, (2*(1.25*a) - log (modulus t))*recip t) *
        (∑ j ∈ X07.J, 1/(j:ℝ)^2) ≤
      ∑ t ∈ s.powerset, ∑ j ∈ X07.J, ramp (2*(1.25*a)+320) (modulus t*j^2) := by
    rw [sum_mul]
    refine sum_le_sum fun t h₀ => ?_
    rw [mul_sum]
    exact sum_le_sum fun j hj => Dilate.shift (ht t h₀).1 hj (1.25*a)
  simp only [sub_mul,sum_sub_distrib,← mul_sum,← mass_expand,moment s hs] at hh
  have hm : 0 ≤ mass s := by unfold mass; positivity
  have low : 1.5 * mass s * a ≤ 2 * (1.25*a) * mass s - mass s * (∑ p ∈ s, log p / (p+1)) := by
    linarith only [mul_le_mul_of_nonneg_left h hm]
  have mult := mul_le_mul low X07.gain (by norm_num) ((mul_nonneg (mul_nonneg (by norm_num) hm) pos.le).trans low)
  rw [mul_assoc 0.91292]
  change _ ≤ 0.91292 * A N
  apply le_of_mul_le_mul_left _ pos
  dsimp only [a,s] at u hh mult ⊢
  linarith only [ha,u,hh,mult,extra hn,mul_le_mul_of_nonneg_right ha
    (show 0 ≤ A N by linarith only [ha])]

/-- Pair each odd prime in the tail with its even successor. The telescoping
product over both sets gives a lower bound for the square of the correction. -/
private theorem paired_tail (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime ∧ 101 < p) :
    0.995 ≤ ∏ p ∈ s, Moment.c p := by
  have disj : Disjoint s (s.image (· + 1)) := by
    refine disjoint_left.mpr fun p hp hm => ?_
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hm
    obtain ⟨p', hp'⟩ := hs _ hp
    obtain ⟨q', hq'⟩ := hs _ hq
    obtain ⟨i, hi⟩ := p'.odd_of_ne_two (by omega)
    obtain ⟨j, hj⟩ := q'.odd_of_ne_two (by omega)
    omega
  have ht := P11.telescoping (s ∪ s.image (· + 1)) (by
    intro p hp
    rcases mem_union.mp hp with h | h
    · exact (hs p h).2
    obtain ⟨q, hq, rfl⟩ := mem_image.mp h
    exact (hs q hq).2.trans (Nat.lt_succ_self _))
  have inj : Set.InjOn (fun p : ℕ => p + 1) (s : Set ℕ) :=
    fun _ _ _ _ h => Nat.add_right_cancel h
  have shift (p : ℕ) : cFactor (p+1) = Moment.c p := by simp [cFactor, Moment.c]
  rw [prod_union disj, prod_image inj] at ht
  simp only [shift] at ht
  have hn (p : ℕ) (hp : p ∈ s) : 0 ≤ cFactor p := by
    have h : (101 : ℝ) < p := by exact_mod_cast (hs p hp).2
    exact sub_nonneg.mpr (div_le_self zero_le_one (one_le_pow₀ (by linarith)))
  have hle : (∏ p ∈ s, cFactor p) ≤ ∏ p ∈ s, Moment.c p := by
    refine prod_le_prod₀ hn fun p hp => sub_le_sub_left ?_ _
    have h : (101 : ℝ) < p := by exact_mod_cast (hs p hp).2
    exact div_le_div_of_nonneg_left zero_le_one (by nlinarith)
      (pow_le_pow_left₀ (by linarith) (by linarith) 2)
  have hpos := (prod_nonneg hn).trans hle
  have hsq := ht.trans (mul_le_mul_of_nonneg_right hle hpos)
  nlinarith only [hpos, hsq]

private theorem correction (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime ∧ 2 < p) :
    0.80789 ≤ Moment.mass s * ∏ p ∈ s, (1 - 1/(p:ℝ)) := by
  have eq : Moment.mass s * ∏ p ∈ s, (1 - 1/(p:ℝ)) = ∏ p ∈ s, Moment.c p := by
    rw [Moment.mass, ← prod_mul_distrib]
    exact prod_congr rfl fun p _ => by unfold Moment.c; ring
  rw [eq, ← prod_filter_mul_prod_filter_not s (fun p => p ≤ 101)]
  have hf := Moment.front_bound (s.filter fun p => p ≤ 101) (fun p h =>
    ⟨(hs p (mem_filter.mp h).1).1, (hs p (mem_filter.mp h).1).2, (mem_filter.mp h).2⟩)
  have ht := paired_tail (s.filter fun p => ¬p ≤ 101) (fun p h =>
    ⟨(hs p (mem_filter.mp h).1).1, lt_of_not_ge (mem_filter.mp h).2⟩)
  exact le_trans (by norm_num) (mul_le_mul hf.le ht (by norm_num) (by linarith only [hf]))

theorem normalized {N : ℕ} (he : Even N) :
    0.80789 * CN N ≤ mass (whole N) * Q11.density (small N ordinary) := by
  have h := spec he
  have h2 : ∀ p ∈ whole N, 2 < p := fun p hp => (h p hp).2
  have hc := finite_ge_c2 _ h
  have hc0 := P13.c2
  have hm : 0 ≤ mass (whole N) := by unfold mass; positivity
  have hp : 0 ≤ ∏ p ∈ whole N, (1 - 1/(p:ℝ)) :=
    prod_nonneg (fun p hv => sub_nonneg.mpr (div_le_self zero_le_one
      (by exact_mod_cast (h p hv).1.one_le)))
  rw [corrected,U02.density_factorization _ h2,CN,← mul_assoc,← mul_assoc]
  apply mul_le_mul_of_nonneg_right
  · rw [mul_left_comm, mul_comm _ C2]
    exact mul_le_mul hc (correction _ h) (by norm_num) (by linarith)
  · refine prod_nonneg fun p hv => ?_
    have h3 : (2:ℝ) < p := by exact_mod_cast (mem_filter.mp hv).2
    exact div_nonneg (by linarith) (by linarith)

theorem density (hn : threshold ≤ N) (he : Even N) :
    12.50675 * CN N / log N ≤ Q11.density (small N ordinary) := by
  have hl : 0 < log N := by linarith only [Sector.at_tower hn]
  have hd := positive_density he ordinary
  have h := mul_le_mul_of_nonneg_right (mass_bound hn he) hd.le
  have h₁ := normalized he
  have h₂ := mul_pos hl hd
  rw [div_le_iff₀ hl]
  unfold ordinary at h h₁ h₂ ⊢
  linarith only [h₁,h,h₂]

theorem rough_eventually : ∀ᶠ N : ℕ in atTop, Even N →
    10.72372 * H N < sumAP N (small N ordinary) (fun _ => 1) := by
  filter_upwards [J11a.bv_eventually, eventually_ge_atTop threshold] with N hb hn he
  refine lt_of_lt_of_le ?_ (J11a.rough_of_density hn he hb (density hn he))
  exact mul_lt_mul_of_pos_right (by norm_num) (P13.hpos (above hn))

end Article169.Ux11
