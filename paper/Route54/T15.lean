import Route53.S15
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8200000
set_option maxRecDepth 32768
open scoped Classical
namespace Article169.T15
open Finset Real OffDiagonal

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


private def front := (List.range 2401).filter fun p =>
  @decide (Nat.Prime p) (Nat.decidablePrime' p) && decide (2 < p)

private theorem cert :
    (front.map fun p : ℕ => 1 - 1 / ((p : ℚ) - 1)^2).prod ≤ (66019296 / 100000000 : ℚ) := by
  decide +kernel

private theorem front_mem (p : ℕ) :
    p ∈ front.toFinset ↔ p ≤ 2400 ∧ p.Prime ∧ 2 < p := by
  simp only [front, List.mem_toFinset, List.mem_filter, List.mem_range,
    Bool.and_eq_true, decide_eq_true_eq]
  grind


private theorem twin : (∏ p ∈ front.toFinset, cFactor p) ≤ 0.66019296 := by
  rw [List.prod_toFinset cFactor (show front.Nodup from List.nodup_range.filter _)]
  have h := (Rat.cast_le (K := ℝ)).mpr cert
  rw [Rat.cast_list_prod, List.map_map] at h
  norm_num only [Function.comp_def, Rat.cast_div, Rat.cast_sub, Rat.cast_natCast,
    Rat.cast_pow, Rat.cast_one, Rat.cast_ofNat] at h
  rw [show (0.66019296 : ℝ) = 2063103 / 3125000 by norm_num]
  exact h

/-- A longer initial product costs only a bounded amount of logarithmic level. -/
theorem mass_lower (hn : threshold ≤ N) (he : Even N) (hr : r ∈ U15.rows N) :
    (log N - log r)^2 ≤ 16.004678 * CN N * Selberg.G N r (L17.D N r 1) := by
  have ht := K15.huge hn
  have hl := zero_lt_one.trans_le (large hn)
  have hN : N ≠ 0 := (lt_of_lt_of_le (by decide : 0 < 2) (above hn)).ne'
  have hp : 0 < (r:ℝ) := by exact_mod_cast (U15.row_prime hr).pos
  have hd := L17.pos hn hr le_rfl (large hn)
  have hd' : 0 < (L17.D N r 1:ℝ) := by exact_mod_cast hd
  have hscale := (L17.log_scale hn hr le_rfl (large hn)).1
  field_simp at hscale
  let b := 0.499999999 * (log N - log r) / log N
  let d := Cut.z N b
  have hb : 0.01 ≤ b := (le_div_iff₀ hl).mpr (by linarith only [(logs hr).2,hl])
  have hlog := R51.log_z hn hb
  rw [show b * log N = 0.499999999 * (log N - log r) from div_mul_cancel₀ _ hl.ne'] at hlog
  have hd0 : 0 < (d:ℝ) := by
    exact_mod_cast lt_of_lt_of_le (by decide : 0 < 3) (R51.three_le_z hn hb)
  have hdr : d < r := by
    exact_mod_cast (log_lt_log_iff hd0 hp).mp
      (by linarith only [hlog.2,ht,(logs hr).1])

  have hpr : ∀ p ∈ front.toFinset, p.Prime ∧ 2 < p :=
    fun p hp => ((front_mem p).mp hp).2
  have hs : 2400 < r := by
    have h : log (2400:ℝ) < log r := by
      linarith only [ht, (logs hr).1, log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2400)]
    exact_mod_cast (log_lt_log_iff (by norm_num) hp).mp h
  have hsub : front.toFinset ⊆ primes r := fun p h =>
    mem_filter.mpr ⟨mem_range.mpr (((front_mem p).mp h).1.trans_lt hs), (hpr p h).1⟩
  have hcut : Sift.modulus front.toFinset * d ≤ L17.D N r 1 := by
    have hm0 : (0:ℝ) < Sift.modulus front.toFinset := by
      exact_mod_cast (show 0 < Sift.modulus front.toFinset from
        prod_pos (fun p h => (hpr p h).1.pos))
    have hm1 : log (Sift.modulus front.toFinset) ≤ 2401 * (2400:ℝ) := by
      have hcard : front.toFinset.card ≤ 2401 := by
        have hsub' : front.toFinset ⊆ range 2401 := fun p h =>
          mem_range.mpr (Nat.lt_succ_of_le ((front_mem p).mp h).1)
        simpa using card_le_card hsub'
      rw [Sift.modulus, Nat.cast_prod, log_prod (fun (p : ℕ) (h : p ∈ front.toFinset) =>
        (show (0:ℝ) < p by exact_mod_cast (hpr p h).1.pos).ne')]
      refine le_trans (sum_le_sum (g := fun _ => (2400:ℝ)) fun p h => ?_) ?_
      · exact (log_le_sub_one_of_pos (by exact_mod_cast (hpr p h).1.pos)).trans
          ((sub_le_self _ zero_le_one).trans (by exact_mod_cast ((front_mem p).mp h).1))
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by norm_num)
    apply (Nat.cast_le (α := ℝ)).mp
    rw [Nat.cast_mul, ← log_le_log_iff (mul_pos hm0 hd0) hd', log_mul hm0.ne' hd0.ne']
    linarith only [hm1,hlog.2,ht,hscale,(logs hr).2]

  have hc : 0 ≤ CN N := by linarith only [Sector.cn N]
  have hg := Selberg.G_pos he hd r
  have h := (J15a.mass_prefix hN he hdr hpr hsub hcut).trans
    (mul_le_mul_of_nonneg_left twin (mul_nonneg hc hg.le))
  have hx : 0 ≤ 0.499999999 * (log N - log r) := by linarith only [(logs hr).2,hl]
  linarith only [h, pow_le_pow_left₀ hx hlog.1 2, sq_nonneg (log N - log r)]



private def cut (N : ℕ) (a : ℝ) := (⌊exp (a * log N)⌋₊).primesLE
private def strip (N : ℕ) := cut N 0.5 \ cut N 0.41175
private def x (N p : ℕ) := log p / log N - 0.41175
private def w (N p : ℕ) := log p / (p:ℝ) / log N

private theorem cut_mem {p : ℕ} {a : ℝ} (hp : p.Prime) :
    p ∈ cut N a ↔ log p ≤ a * log N := by
  rw [cut,Nat.mem_primesLE, and_iff_left hp, Nat.le_floor_iff (exp_pos _).le,
    log_le_iff_le_exp (show (0:ℝ) < p by exact_mod_cast hp.pos)]

private theorem strip_mem (hn : threshold ≤ N) (hr : r ∈ strip N) :
    0 ≤ x N r ∧ x N r ≤ 0.08825 := by
  have hl := zero_lt_one.trans_le (large hn)
  obtain ⟨h1,h2⟩ := mem_sdiff.mp hr
  have hp := Nat.prime_of_mem_primesLE h1
  have ha := (le_div_iff₀ hl).mpr (lt_of_not_ge (mt (cut_mem hp).mpr h2)).le
  have hb := (div_le_iff₀ hl).mpr ((cut_mem hp).mp h1)
  unfold x
  constructor <;> linarith only [ha,hb]

private theorem dist (hn : threshold ≤ N) (u : ℝ) (hu : u ∈ Set.Icc (0:ℝ) 0.08825) :
    u - 1/10^15 ≤ (∑ p ∈ strip N, if x N p ≤ u then w N p else 0) ∧
    (∑ p ∈ strip N, if x N p ≤ u then w N p else 0) ≤ u + 1/10^15 := by
  have hl := zero_lt_one.trans_le (large hn)
  let a := (0.41175:ℝ)
  have mono : Monotone (cut N) := fun _ _ h => Nat.primesLE_mono
    (Nat.floor_mono (exp_le_exp.mpr (mul_le_mul_of_nonneg_right h hl.le)))
  have hu' : a ≤ u+a := le_add_of_nonneg_left hu.1
  have hv : u+a ≤ 0.5 := by unfold a; linarith only [hu.2]
  have hset : (strip N).filter (fun p => x N p ≤ u) = cut N (u+a) \ cut N a := by
    ext p
    rw [strip,mem_filter,mem_sdiff,mem_sdiff]
    constructor
    · rintro ⟨⟨h,k⟩,hx⟩
      exact ⟨(cut_mem (Nat.prime_of_mem_primesLE h)).mpr
        ((div_le_iff₀ hl).mp (sub_le_iff_le_add.mp hx)),k⟩
    · rintro ⟨h,k⟩
      exact ⟨⟨mono hv h,k⟩,sub_le_iff_le_add.mpr ((div_le_iff₀ hl).mpr
        ((cut_mem (Nat.prime_of_mem_primesLE h)).mp h))⟩
  rw [← sum_filter,hset,sum_sdiff_eq_sub (mono hu')]
  simp only [w,← sum_div,← sub_div]
  change u - 1/10^15 ≤ (M50.F ((u+a)*log N) - M50.F (a*log N))/log N ∧
    (M50.F ((u+a)*log N) - M50.F (a*log N))/log N ≤ u + 1/10^15
  have hpos : 0 ≤ a*log N := by unfold a; positivity
  have hpos' := hpos.trans (mul_le_mul_of_nonneg_right hu' hl.le)
  obtain ⟨lo,hi⟩ := M59.F_bounds_five hpos
  obtain ⟨lo',hi'⟩ := M59.F_bounds_five hpos'
  rw [le_div_iff₀ hl, div_le_iff₀ hl]
  have hl' : 10 ≤ 1 / 10^15 * log N := by linarith only [K15.huge hn]
  constructor
  · refine le_trans ?_ (sub_le_sub lo' hi)
    linarith only [hl']
  · refine le_trans (sub_le_sub hi' lo) ?_
    linarith only [hl']

private def moment (N j : ℕ) := ∑ p ∈ strip N, w N p * (x N p)^j

private theorem moment_error (hn : threshold ≤ N) (j : ℕ) :
    |moment N j - 0.08825^(j+1)/((j:ℝ)+1)| ≤ 2/10^15 := by
  let b : ℝ := 0.08825
  have hh := dist hn b ⟨by norm_num [b],le_rfl⟩
  have he : (∑ p ∈ strip N, if x N p ≤ b then w N p else 0) =
      ∑ p ∈ strip N, w N p := sum_congr rfl fun _ hp => ite_eq_left (strip_mem hn hp).2
  rw [he] at hh
  by_cases hj : j = 0
  · subst j
    simp only [moment,pow_zero,mul_one,zero_add,pow_one,Nat.cast_zero,div_one,abs_le]
    unfold b at hh
    constructor <;> linarith only [hh.1,hh.2]
  have hj' : 1 ≤ j := Nat.one_le_iff_ne_zero.mpr hj
  have h := M61.weighted_integral_error (T := b) (by norm_num [b]) hj' (dist hn)
    (M60.layer_integrable (strip N) (w N) (x N) b j)
  rw [M60.layer_integral _ _ _ (by norm_num [b]) hj' (fun _ hp => strip_mem hn hp)] at h
  simp only [mul_sub,sum_sub_distrib,← sum_mul] at h
  have e : (j:ℝ)/((j:ℝ)+1)*b^(j+1) = b*b^j - b^(j+1)/((j:ℝ)+1) := by
    rw [pow_succ]
    field_simp
    ring
  rw [e,abs_le] at h
  have hb := pow_nonneg (show 0 ≤ b by norm_num [b]) j
  have hu := pow_le_one₀ (show 0 ≤ b by norm_num [b]) (show b ≤ 1 by norm_num [b]) (n := j)
  change |(∑ p ∈ strip N, w N p * (x N p)^j) - b^(j+1)/((j:ℝ)+1)| ≤ 2/10^15
  rw [abs_le]
  dsimp only [b] at *
  constructor <;> linarith! only [h.1,h.2,mul_le_mul_of_nonneg_right hh.1 hb,
    mul_le_mul_of_nonneg_right hh.2 hb,hu]

private def poly (u : ℝ) : ℝ :=
  (561478302433034236322523/80000000000000000000000:ℝ) * u^0 +
  (136339959813020747763/20000000000000000000:ℝ) * u^1 +
  (221251360226336087/5000000000000000:ℝ) * u^2 +
  (7957796087507/250000000000:ℝ) * u^3 +
  (12054648381/62500000:ℝ) * u^4 +
  (25996569/78125:ℝ) * u^5 +
  (-316512/625:ℝ) * u^6 +
  (21504/5:ℝ) * u^7

/-- A pointwise bound for the inverse cubic on the full interval. -/
private theorem majorant {u : ℝ} (hu : 0 ≤ u ∧ u ≤ 0.08825) :
    1 ≤ (u + 0.41175) * (1 - (u+0.41175))^2 * poly u := by
  let v := 0.1765 - 2*u
  have hv : v^2 ≤ 0.032 := by
    refine (pow_le_pow_left₀ (show 0 ≤ v by unfold v; linarith only [hu.2])
      (show v ≤ 0.1765 by unfold v; linarith only [hu.1]) 2).trans (by norm_num)
  have h : 0 ≤ 0.2 - 5.4*v^2 + 4.2*v^4 := by linarith only [hv,sq_nonneg (v^2)]
  have e : (u + 0.41175) * (1 - (u+0.41175))^2 * poly u =
      1 + v^6 * (0.2 - 5.4*v^2 + 4.2*v^4) := by
    unfold poly v
    ring
  rw [e]
  exact le_add_of_nonneg_right (mul_nonneg (by positivity) h)

private theorem poly_nonneg {u : ℝ} (h : 0 ≤ u ∧ u ≤ 0.08825) : 0 ≤ poly u :=
  (pos_of_mul_pos_right (zero_lt_one.trans_le (majorant h))
    (mul_nonneg (by linarith only [h.1]) (sq_nonneg _))).le

theorem integrated (hn : threshold ≤ N) :
    (∑ p ∈ strip N, w N p * poly (x N p)) ≤ 0.656778353 := by
  have e : (∑ p ∈ strip N, w N p * poly (x N p)) =
      (561478302433034236322523/80000000000000000000000:ℝ) * moment N 0 +
      (136339959813020747763/20000000000000000000:ℝ) * moment N 1 +
      (221251360226336087/5000000000000000:ℝ) * moment N 2 +
      (7957796087507/250000000000:ℝ) * moment N 3 +
      (12054648381/62500000:ℝ) * moment N 4 +
      (25996569/78125:ℝ) * moment N 5 +
      (-316512/625:ℝ) * moment N 6 +
      (21504/5:ℝ) * moment N 7 := by
    simp only [moment,mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun p _ => ?_
    unfold poly
    ring
  rw [e]
  have h0 := (abs_le.mp (moment_error hn 0)).2
  have h1 := (abs_le.mp (moment_error hn 1)).2
  have h2 := (abs_le.mp (moment_error hn 2)).2
  have h3 := (abs_le.mp (moment_error hn 3)).2
  have h4 := (abs_le.mp (moment_error hn 4)).2
  have h5 := (abs_le.mp (moment_error hn 5)).2
  have h6 := (abs_le.mp (moment_error hn 6)).1
  have h7 := (abs_le.mp (moment_error hn 7)).2
  norm_num only [Nat.cast_zero, Nat.cast_ofNat, Nat.cast_one] at h0 h1 h2 h3 h4 h5 h6 h7
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7]

private def price (N r : ℕ) := ((N / r - r : ℕ):ℝ) / Selberg.G N r (L17.D N r 1)

private theorem row_price (hn : threshold ≤ N) (he : Even N) (hr : r ∈ U15.rows N)
    (hk : r ∈ strip N) :
    price N r ≤ 16.004678 * H N * (w N r * poly (x N r)) := by
  have hl := zero_lt_one.trans_le (large hn)
  have hp : 0 < (r:ℝ) := by exact_mod_cast (U15.row_prime hr).pos
  have hN : 0 < (N:ℝ) := by exact_mod_cast lt_of_lt_of_le (by decide : 0<2) (above hn)
  have hg := Selberg.G_pos he (L17.pos hn hr le_rfl (large hn)) r
  have hx := strip_mem hn hk
  have h := majorant hx
  rw [show x N r + 0.41175 = log r / log N from sub_add_cancel _ _] at h
  field_simp at h
  have hlen : ((N/r-r : ℕ):ℝ) ≤ (N:ℝ) / r :=
    (Nat.cast_le.mpr (Nat.sub_le _ _)).trans Nat.cast_div_le
  refine (div_le_div_of_nonneg_right hlen hg.le).trans ?_
  unfold H w
  field_simp
  linarith only [h, mul_le_mul_of_nonneg_left (mass_lower hn he hr)
    (mul_nonneg (log_natCast_nonneg r) (poly_nonneg hx))]

/-- A single polynomial controls the full prime interval with no mesh error. -/
theorem price_upper (hn : threshold ≤ N) (he : Even N) :
    L17.price N 1 ≤ 10.51152606 * H N := by
  have hh := P13.hpos (above hn)
  have sub : U15.rows N ⊆ strip N := by
    intro r hr
    have hp := U15.row_prime hr
    exact mem_sdiff.mpr ⟨(cut_mem hp).mpr (by linarith only [(logs hr).2]),
      fun h => (logs hr).1.not_ge ((cut_mem hp).mp h)⟩
  refine le_trans (sum_le_sum (fun r hr => row_price hn he hr (sub hr))) ?_
  rw [← mul_sum]
  have h := (sum_le_sum_of_subset_of_nonneg sub (f := fun p => w N p * poly (x N p))
    (fun p h _ => mul_nonneg (div_nonneg (div_nonneg (log_natCast_nonneg p) (Nat.cast_nonneg _))
      (log_natCast_nonneg N)) (poly_nonneg (strip_mem hn h)))).trans (integrated hn)
  linarith only [mul_le_mul_of_nonneg_left h hh.le,hh]

open S15

/-- Charge the two-form endpoint to the reciprocal mass of this row. -/
private theorem row_corrected (hn : threshold ≤ N) (he : Even N)
    (hr : r ∈ U15.rows N) (z : ℕ) :
    ((Q16.Q N r).card:ℝ) + rebate N r z ≤
      price N r + L17.budget N 1 * (1 / (r:ℝ)) + 1 := by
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
    (OffDiagonal.count N:ℝ) + S15.correction N z ≤ (10.51152606 + 2/10^100) * H N := by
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
  change (∑ r ∈ U15.rows N, ((Q16.Q N r).card:ℝ)) + S15.correction N z ≤
    L17.price N 1 + L17.budget N 1 * (∑ r ∈ U15.rows N, 1 / (r:ℝ)) +
      (U15.rows N).card at h
  rw [U15.count_eq,Nat.cast_sum]
  linarith only [h,price_upper hn he,Quadratic.rows_card hn,heps,hb,
    mul_le_mul_of_nonneg_left (J18a.row_mass hn) hb]

/-- Uniform strict off-diagonal count at the printed threshold. -/
theorem count_upper (hn : threshold ≤ N) (he : Even N) :
    (OffDiagonal.count N:ℝ) ≤ 10.511527 * H N := by
  linarith only [count_corrected hn he 0, S15.correction_nonneg N 0, P13.hpos (above hn)]


theorem upper (hn : threshold ≤ N) (he : Even N) : Pricing.Upper N 8.145407 := by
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




end Article169.T15
