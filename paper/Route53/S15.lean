import Route53.Core53
import Route52.J18a
import Route52.J15a
import Route52.L17

/-! Harmonic mass at the individual row levels, with a signed two-residue correction. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 16384
open scoped Classical
namespace Article169.S15
open Core53 Finset Real OffDiagonal

variable {N r : ℕ}

private theorem logs (hr : r ∈ U15.rows N) :
    0.41175 * log N < log r ∧ log r < log N / 2 := by
  have hp : 0 < (r : ℝ) := by exact_mod_cast (U15.row_prime hr).pos
  have h := log_lt_log (by positivity) (show (r : ℝ)^2 < N by
    exact_mod_cast (mem_filter.mp hr).2)
  rw [log_pow, Nat.cast_ofNat] at h
  exact ⟨(mem_filter.mp (mem_filter.mp hr).1).2, by linarith only [h]⟩

private theorem large (hn : threshold ≤ N) : 1 ≤ log N := by
  linarith only [Sector.at_tower hn]

private theorem twin : (∏ p ∈ J18a.front, cFactor p) ≤ 0.662 := by
  norm_num [J18a.front, cFactor]

/-- Restore the odd primes through 97 inside each individual level.
The logarithmic mass is measured at the cofactor N/r. -/
theorem mass_lower (hn : threshold ≤ N) (he : Even N) (hr : r ∈ U15.rows N) :
    (log N - log r)^2 ≤ 16.05 * CN N * Selberg.G N r (L17.D N r 1) := by
  have ht := K15.huge hn
  have hl := zero_lt_one.trans_le (large hn)
  have hN : N ≠ 0 := (lt_of_lt_of_le (by decide : 0 < 2) (above hn)).ne'
  have hp : 0 < (r:ℝ) := by exact_mod_cast (U15.row_prime hr).pos
  have hd := L17.pos hn hr le_rfl (large hn)
  have hd' : 0 < (L17.D N r 1:ℝ) := by exact_mod_cast hd
  have hs := (L17.log_scale hn hr le_rfl (large hn)).1
  field_simp at hs
  let b := 0.499999 * (log N - log r) / log N
  let d := Cut.z N b
  have hb : 0.01 ≤ b := (le_div_iff₀ hl).mpr (by linarith only [(logs hr).2,hl])
  have hlog := R51.log_z hn hb
  rw [show b * log N = 0.499999 * (log N - log r) from div_mul_cancel₀ _ hl.ne'] at hlog
  have hd0 : 0 < (d:ℝ) := by
    exact_mod_cast lt_of_lt_of_le (by decide : 0 < 3) (R51.three_le_z hn hb)
  have hdr : d < r := by
    exact_mod_cast (log_lt_log_iff hd0 hp).mp
      (by linarith only [hlog.2,ht,(logs hr).1])
  have hsub : J18a.front ⊆ primes r :=
    (J18a.front_subset hn hr).trans (filter_subset _ _)
  have hpr : ∀ p ∈ J18a.front, p.Prime ∧ 2 < p := by decide +kernel
  have hm : 1 ≤ Sift.modulus J18a.front ∧ Sift.modulus J18a.front ≤ 10^40 := by
    decide +kernel
  have hcut : Sift.modulus J18a.front * d ≤ L17.D N r 1 := by
    have hm0 : (0:ℝ) < Sift.modulus J18a.front := by exact_mod_cast hm.1
    have hm1 : (Sift.modulus J18a.front:ℝ) ≤ 10^40 := by exact_mod_cast hm.2
    apply (Nat.cast_le (α := ℝ)).mp
    rw [Nat.cast_mul, ← log_le_log_iff (mul_pos hm0 hd0) hd', log_mul hm0.ne' hd0.ne']
    linarith only [log_le_sub_one_of_pos hm0, hm1, hlog.2, ht, hs, (logs hr).2]
  have hc : 0 ≤ CN N := by linarith only [Sector.cn N]
  have hg := Selberg.G_pos he hd r
  have h := (J15a.mass_prefix hN he hdr hpr hsub hcut).trans
    (mul_le_mul_of_nonneg_left twin (mul_nonneg hc hg.le))
  have hx : 0 ≤ 0.499999 * (log N - log r) := by linarith only [(logs hr).2,hl]
  linarith only [h, pow_le_pow_left₀ hx hlog.1 2, sq_nonneg (log N - log r)]

/-- Over a band the reciprocal cubic price is largest at its right endpoint. -/
private theorem cubic {x y : ℝ} (hx : 0.41175 ≤ x) (hxy : x ≤ y) (hy : y ≤ 0.5) :
    y*(1-y)^2 ≤ x*(1-x)^2 := by
  have hs : (1-y)^2 ≤ (0.6:ℝ)^2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 2
  have hp := mul_le_mul (show 0.4 ≤ x by linarith) (show 1 ≤ 2-x-y by linarith)
    zero_le_one (by linarith)
  have h : 0 ≤ x*(2-x-y) - (1-y)^2 := by linarith
  linarith only [mul_nonneg (sub_nonneg.mpr hxy) h]

private def cost (N r : ℕ) := ((N/r-r : ℕ):ℝ) / Selberg.G N r (L17.D N r 1)

private theorem row_cost (hn : threshold ≤ N) (he : Even N) (hr : r ∈ U15.rows N)
    {y : ℝ} (hu : log r ≤ y * log N) (hy : y ≤ 0.5) :
    cost N r ≤ (16.05 / (y*(1-y)^2) * H N / log N) * (log r / (r:ℝ)) := by
  have hl := zero_lt_one.trans_le (large hn)
  have hp : 0 < (r:ℝ) := by exact_mod_cast (U15.row_prime hr).pos
  have hN : 0 < (N:ℝ) := by exact_mod_cast lt_of_lt_of_le (by decide : 0<2) (above hn)
  have hg := Selberg.G_pos he (L17.pos hn hr le_rfl (large hn)) r
  have hlow := (logs hr).1
  have hlog : 0 < log r := by linarith only [hlow,hl]
  have hy0 : 0 < y := pos_of_mul_pos_left (hlog.trans_le hu) hl.le
  have hy1 : 0 < 1-y := by linarith only [hy]
  have h := cubic ((le_div_iff₀ hl).mpr hlow.le) ((div_le_iff₀ hl).mpr hu) hy
  field_simp at h
  have hlen : ((N/r-r : ℕ):ℝ) ≤ (N:ℝ) / r :=
    (Nat.cast_le.mpr (Nat.sub_le _ _)).trans Nat.cast_div_le
  refine (div_le_div_of_nonneg_right hlen hg.le).trans ?_
  unfold H
  field_simp
  linarith only [h, mul_le_mul_of_nonneg_left (mass_lower hn he hr) hlog.le]


private def tailCost (N : ℕ) (x : ℝ) :=
  ∑ r ∈ (U15.rows N).filter (fun r : ℕ => x * log N < log r), cost N r

/-- Charge each row only on its own logarithmic interval. -/
private theorem band (hn : threshold ≤ N) (he : Even N) {x y : ℝ}
    (hx : 0 < x) (hy : x ≤ y) (htop : y ≤ 0.5) :
    tailCost N x ≤ 16.05 * (y-x+0.0000000001) / (y*(1-y)^2) * H N + tailCost N y := by
  let f (b : ℝ) := (⌊exp (b*log N)⌋₊).primesLE
  let u := (U15.rows N).filter fun r : ℕ => x*log N < log r ∧ log r ≤ y*log N
  have ht := Sector.at_tower hn
  have hl : 0 < log N := by linarith only [ht]
  have hxy := mul_le_mul_of_nonneg_right hy hl.le
  have sub : u ⊆ f y \ f x := by
    intro r hr
    obtain ⟨h,ha,hb⟩ := mem_filter.mp hr
    have hp := U15.row_prime h
    have hp' : (0:ℝ) < r := by exact_mod_cast hp.pos
    refine mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨Nat.le_floor
      ((log_le_iff_le_exp hp').mp hb),hp⟩,fun he => ha.not_ge ?_⟩
    exact (log_le_iff_le_exp hp').mpr ((Nat.le_floor_iff (exp_pos _).le).mp
      (Nat.le_of_mem_primesLE he))

  have hh := P13.hpos (above hn)
  have hy0 := hx.trans_le hy
  have hm : (∑ r ∈ u, log r / (r:ℝ)) ≤ (y-x+0.0000000001) * log N := by
    refine le_trans (sum_le_sum_of_subset_of_nonneg sub (fun r _ _ =>
      div_nonneg (log_natCast_nonneg r) (Nat.cast_nonneg _))) ?_
    have hmono : f x ⊆ f y := Nat.primesLE_mono (Nat.floor_mono (exp_le_exp.mpr hxy))
    rw [sum_sdiff_eq_sub hmono]
    change M50.F (y*log N) - M50.F (x*log N) ≤ _
    have hpos := mul_nonneg hx.le hl.le
    linarith only [(M59.F_bounds_five hpos).1,(M59.F_bounds_five (hpos.trans hxy)).2,ht]
  have e : tailCost N x = (∑ r ∈ u, cost N r) + tailCost N y := by
    unfold tailCost u
    rw [sum_filter, sum_filter, sum_filter, ← sum_add_distrib]
    refine sum_congr rfl fun r _ => ?_
    split_ifs <;> grind
  rw [e]
  refine add_le_add (le_trans (sum_le_sum (fun r hr =>
    row_cost hn he (mem_filter.mp hr).1 (mem_filter.mp hr).2.2 htop)) ?_) le_rfl
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left hm (by positivity :
    0 ≤ 16.05 / (y*(1-y)^2) * H N / log N)).trans_eq ?_
  rw [← mul_assoc, div_mul_eq_mul_div, div_mul_cancel₀ _ hl.ne']
  ring

/-- Twenty equal bands exploit the larger level in rows farther from the diagonal. -/
theorem price_upper (hn : threshold ≤ N) (he : Even N) :
    L17.price N 1 ≤ 10.576286 * H N := by
  have h0 : tailCost N 0.41175 = L17.price N 1 := by
    rw [tailCost, filter_true_of_mem fun r hr => (logs hr).1]
    rfl
  have h1 : tailCost N 0.5 = 0 := by
    have h (r : ℕ) (hr : r ∈ U15.rows N) : ¬ 0.5 * log N < log r := by
      linarith only [(logs hr).2]
    rw [tailCost, filter_false_of_mem h, sum_empty]
  rw [← h0]
  linarith only [h1, P13.hpos (above hn),
    band hn he (x := 0.4117500) (y := 0.4161625) (by norm_num) (by norm_num) (by norm_num),
    band hn he (x := 0.4161625) (y := 0.4205750) (by norm_num) (by norm_num) (by norm_num),
    band hn he (x := 0.4205750) (y := 0.4249875) (by norm_num) (by norm_num) (by norm_num),
    band hn he (x := 0.4249875) (y := 0.4294000) (by norm_num) (by norm_num) (by norm_num),
    band hn he (x := 0.4294000) (y := 0.4338125) (by norm_num) (by norm_num) (by norm_num),
    band hn he (x := 0.4338125) (y := 0.4382250) (by norm_num) (by norm_num) (by norm_num),
    band hn he (x := 0.4382250) (y := 0.4426375) (by norm_num) (by norm_num) (by norm_num),
    band hn he (x := 0.4426375) (y := 0.4470500) (by norm_num) (by norm_num) (by norm_num),
    band hn he (x := 0.4470500) (y := 0.4514625) (by norm_num) (by norm_num) (by norm_num),
    band hn he (x := 0.4514625) (y := 0.4558750) (by norm_num) (by norm_num) (by norm_num),
    band hn he (x := 0.4558750) (y := 0.4602875) (by norm_num) (by norm_num) (by norm_num),
    band hn he (x := 0.4602875) (y := 0.4647000) (by norm_num) (by norm_num) (by norm_num),
    band hn he (x := 0.4647000) (y := 0.4691125) (by norm_num) (by norm_num) (by norm_num),
    band hn he (x := 0.4691125) (y := 0.4735250) (by norm_num) (by norm_num) (by norm_num),
    band hn he (x := 0.4735250) (y := 0.4779375) (by norm_num) (by norm_num) (by norm_num),
    band hn he (x := 0.4779375) (y := 0.4823500) (by norm_num) (by norm_num) (by norm_num),
    band hn he (x := 0.4823500) (y := 0.4867625) (by norm_num) (by norm_num) (by norm_num),
    band hn he (x := 0.4867625) (y := 0.4911750) (by norm_num) (by norm_num) (by norm_num),
    band hn he (x := 0.4911750) (y := 0.4955875) (by norm_num) (by norm_num) (by norm_num),
    band hn he (x := 0.4955875) (y := 0.5000000) (by norm_num) (by norm_num) (by norm_num)]

/-- The correction uses the actual row weights at the enlarged levels. -/
def rebate (N r z : ℕ) : ℝ :=
  ∑ q ∈ Ioc r (N/r),
    if ∃ p ∈ U13.sievingPrimes r z, p ∣ q ∨ r*q ≡ N [MOD p] then
      (Quadratic.test N r q (Y15.family r (L17.D N r 1))
        (Selberg.weight N r (L17.D N r 1)))^2 else 0

def correction (N z : ℕ) := ∑ r ∈ U15.rows N, rebate N r z

theorem correction_nonneg (N z : ℕ) : 0 ≤ correction N z :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => ite_nonneg (sq_nonneg _) le_rfl

/-- Charge the two-form endpoint to the reciprocal mass of this row. -/
private theorem row_corrected (hn : threshold ≤ N) (he : Even N)
    (hr : r ∈ U15.rows N) (z : ℕ) :
    ((Q16.Q N r).card:ℝ) + rebate N r z ≤
      cost N r + L17.budget N 1 * (1 / (r:ℝ)) + 1 := by
  have hd := L17.pos hn hr le_rfl (large hn)
  let v := Selberg.plan he hd r
  have h := J18a.row_bound (mem_filter.mp hr).1 (s := U13.sievingPrimes r z)
    (filter_subset _ _) v
  rw [J18a.removed_eq] at h
  have hf := X05.form_le (mem_filter.mp hr).1 v
  unfold v at hf
  rw [Selberg.exact_main] at hf
  refine h.trans (add_le_add (hf.trans (add_le_add le_rfl ?_)) (by split <;> norm_num))
  have herr := Y09.endpoint_le (D := L17.D N r 1) v (by norm_num : (0:ℝ) ≤ 1)
    (fun _ hs => Selberg.weight_le he hs) (fun _ hs => (Y15.mem_family.mp hs).2)
  have hl := zero_lt_one.trans_le (large hn)
  have hp : 0 < (r : ℝ) := by exact_mod_cast (U15.row_prime hr).pos
  have hd1 : (1:ℝ) ≤ L17.D N r 1 := by exact_mod_cast hd
  have hu : 1 + log (L17.D N r 1) ≤ log N := by
    have hlog := (L17.log_D hn hr le_rfl (large hn)).2
    rw [log_one] at hlog
    linarith only [hlog,log_nonneg (large hn),log_natCast_nonneg r,Sector.at_tower hn]
  have hb : (L17.D N r 1:ℝ) ≤ L17.radius N r 1 := Nat.floor_le (sqrt_nonneg _)
  rw [one_mul] at herr
  refine herr.trans ((pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _)
    (add_nonneg zero_le_one (log_nonneg hd1))) (mul_le_mul hb hu
      (add_nonneg zero_le_one (log_nonneg hd1)) (sqrt_nonneg _)) 2).trans_eq ?_)
  rw [mul_pow,L17.radius,sq_sqrt (by positivity),L17.budget]
  field_simp

/-- The signed saving is retained at every sieve cutoff. -/
theorem count_corrected (hn : threshold ≤ N) (he : Even N) (z : ℕ) :
    (OffDiagonal.count N:ℝ) + correction N z ≤ (10.576286 + 2/10^100) * H N := by
  have hl := zero_lt_one.trans_le (large hn)
  have hN : 0 < (N:ℝ) := by exact_mod_cast lt_of_lt_of_le (by decide : 0<2) (above hn)
  have hb : 0 ≤ L17.budget N 1 := by unfold L17.budget; positivity
  have heps : L17.budget N 1 ≤ H N / 10^100 := by
    rw [L17.budget,H]
    field_simp
    linarith only [mul_le_mul (Sector.cn N).le (K15.huge hn) (by positivity)
      (show 0 ≤ CN N by linarith only [Sector.cn N])]
  have h := sum_le_sum (s := U15.rows N) fun r hr => row_corrected hn he hr z
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,← mul_sum,
    sum_const,nsmul_eq_mul,mul_one] at h
  change (∑ r ∈ U15.rows N, ((Q16.Q N r).card:ℝ)) + correction N z ≤
    L17.price N 1 + L17.budget N 1 * (∑ r ∈ U15.rows N, 1 / (r:ℝ)) +
      (U15.rows N).card at h
  rw [U15.count_eq,Nat.cast_sum]
  linarith only [h,price_upper hn he,Quadratic.rows_card hn,heps,hb,
    mul_le_mul_of_nonneg_left (J18a.row_mass hn) hb]

/-- Uniform strict off-diagonal count at the printed threshold. -/
theorem count_upper (hn : threshold ≤ N) (he : Even N) :
    (OffDiagonal.count N:ℝ) ≤ 10.57629 * H N := by
  linarith only [count_corrected hn he 0, correction_nonneg N 0, P13.hpos (above hn)]

theorem upper (hn : threshold ≤ N) (he : Even N) : Pricing.Upper N 8.21017 := by
  have ht := sum_range_le_log_div (by norm_num : (0 : ℝ) ≤ 150001 / 849999)
    (by norm_num) 4
  rw [show (1 + 150001 / 849999) / (1 - 150001 / 849999 : ℝ) = 500000 / 349999 by norm_num] at ht
  have hl : 0.3566777 ≤ log (500000 / 349999) := by
    norm_num [sum_range_succ] at ht
    linarith only [ht]
  have h := mul_le_mul Pricing.rounding.2.1.le hl (by norm_num)
    (le_trans (by norm_num) Pricing.rounding.2.1.le)
  exact (count_upper hn he).trans (mul_le_mul_of_nonneg_right
    (by linarith only [h]) (P13.hpos (above hn)).le)

end Article169.S15
