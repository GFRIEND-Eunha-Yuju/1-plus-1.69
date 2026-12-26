import Route53.Ideal53
import Route53.S17
import Route53.S10
import Wider51
import Route53.S11

/-! Direct lower prices at and below the Buchstab boundary, and modulus
bounds for both signs of the presieved linear weights. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000
open scoped Classical
namespace Article169.T17
open Finset Real Core53 Kernel53 Ideal53 Sift Scheme53
open GoldbachBelowTwo GoldbachBelowTwo.Sieve GoldbachBelowTwo.Sieve.Linear
open GoldbachBelowTwo.Lower170 GoldbachBelowTwo.Lower170.Wire
private theorem start_big : 10000 ≤ Mertens52.start :=
  (P20.steps 10000 (by decide)).monotone (by decide : 0 ≤ 2)

private theorem tower_gap {s t u : ℕ} (hs : s = E 2 t) (ht : t + 2 < u) :
    s ^ 4 < E 2 u := by
  rw [hs, E_step 1 t, E_step 1 u, ← pow_mul, E_one, E_one]
  apply Nat.pow_lt_pow_right (by decide)
  exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (by decide : 4 ≤ 10^2))
    (by rw [← pow_add]; exact Nat.pow_lt_pow_right (by decide) ht)

private theorem start_gap : Mertens52.start ^ 4 < E 6 14000 :=
  (tower_gap (s:=Mertens52.start) (t:=10000) (u:=14000) rfl (by decide)).trans
    (P20.steps 14000 (by decide) (by decide : 2 < 6))

attribute [local irreducible] Mertens52.start Mertens52.eps
variable {N d q : ℕ} {D X c a : ℝ}

/-- Equality at the boundary already makes the lower function vanish. -/
theorem direct_factor (hn : threshold ≤ N) (hd : 0 < d)
    (hcap : (d : ℝ) * D ≤ (N : ℝ) ^ (0.4999 : ℝ))
    (hm : 0.4999 ≤ V04.size N d + 2 * ordinary) :
    Kernel53.factor false N ordinary D = -(25000 * Mertens52.eps) := by
  have hz := (S10.z_gt_one_iff hn).mpr (show 0 < ordinary by norm_num [ordinary])
  have hz0 := zero_lt_one.trans hz
  have hp : (0:ℝ) < d := by exact_mod_cast hd
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have hlog := (le_div_iff₀ (log_pos hN)).mp
    (show 0.4999 - 2 * ordinary ≤ log d / log N by unfold V04.size at hm; linarith only [hm])
  have h : (N:ℝ) ^ (0.4999:ℝ) ≤ d * z N ordinary ^ 2 := by
    apply (log_le_log_iff (by positivity) (by positivity)).mp
    rw [log_mul hp.ne' (by positivity), log_pow, Nat.cast_ofNat, S17.log_z (above hn),
      log_rpow (zero_lt_one.trans hN)]
    linarith only [hlog]
  have hu : level N ordinary D ≤ z N ordinary ^ 2 :=
    max_le (by rw [sq]; exact le_mul_of_one_le_right hz0.le hz.le)
      (le_of_mul_le_mul_left (hcap.trans h) hp)
  have hs : log (level N ordinary D) / log (z N ordinary) ≤ 2 := by
    rw [div_le_iff₀ (log_pos hz)]
    have hle := log_le_log (hz0.trans_le (le_max_left _ _)) hu
    rwa [log_pow, Nat.cast_ofNat] at hle
  simp only [Kernel53.factor, Bool.false_eq_true, ite_false, buchstabf_le_two _ hs, zero_sub]

theorem direct_exact (hn : threshold ≤ N) (hd : 0 < d)
    (hcap : (d : ℝ) * D ≤ (N : ℝ) ^ (0.4999 : ℝ))
    (hm : 0.4999 ≤ V04.size N d + 2 * ordinary) (X : ℝ) :
    buchstab N d (Direct D) X =
      -(X / d.totient * (Q11.density (small N ordinary) * (25000 * Mertens52.eps))) := by
  simp [buchstab, Direct, V04.band, price, direct_factor hn hd hcap hm]

theorem direct_nonpos (hn : threshold ≤ N) (hd : 0 < d) (hx : 0 ≤ X)
    (hcap : (d : ℝ) * D ≤ (N : ℝ) ^ (0.4999 : ℝ))
    (hm : 0.4999 ≤ V04.size N d + 2 * ordinary) :
    buchstab N d (Direct D) X ≤ 0 := by
  rw [direct_exact hn hd hcap hm, neg_nonpos]
  have hv := Q11.density_nonneg _ (is_prime N ordinary)
  have hp := Mertens52.eps_nonneg
  positivity

theorem ideal_direct_neg (hn : threshold ≤ N) (he : Even N) (hd : 0 < d)
    (hs : separated N d ordinary) (hx : 0 < X)
    (hcap : (d : ℝ) * D ≤ (N : ℝ) ^ (0.4999 : ℝ))
    (hm : 0.4999 ≤ V04.size N d + 2 * ordinary) :
    opened N d (Direct D) (ideal X) < 0 := by
  rw [generations hs _ (valid_direct N D), direct_exact hn hd hcap hm, neg_lt_zero]
  have hv := positive_density he ordinary
  have hp := Mertens52.eps_bounds.1
  have ht := Nat.totient_pos.mpr hd
  positivity

theorem four_marks {k : List ℕ} {t : Finset ℕ}
    (ht : t ∈ eligible N k) (hk : 4 ≤ k.length) :
    0.4999 ≤ V04.size N (modulus t) + 2 * ordinary := by
  obtain ⟨hc, hb⟩ := mem_filter.mp (mem_filter.mp ht).1
  have h := sum_le_sum (s := t) hb
  rw [sum_const, nsmul_eq_mul, S06.card_choices hc] at h
  have heq : V04.size N (modulus t) = ∑ p ∈ t, V04.size N p := by
    rw [V04.size, modulus, Nat.cast_prod, log_prod (fun p hp => by
      exact_mod_cast (S06.prime hc hp).ne_zero), sum_div]
    rfl
  rw [heq]
  have hl : (4:ℝ) ≤ k.length := by exact_mod_cast hk
  unfold ordinary at h ⊢
  linarith only [hl,h]

/-- Every eligible set of four or more high marks crosses the boundary. -/
theorem row_nonpos (hn : threshold ≤ N) (hx : 0 ≤ X) (p : Plan) (r : Tables.Row)
    (hs : 0 ≤ r.sign) (hk : 4 ≤ r.key.length)
    (hd : ∀ t ∈ eligible N r.key, p.step r t = Direct (p.step r t).base)
    (hu : ∀ t ∈ eligible N r.key,
      (modulus t : ℝ) * (p.step r t).base ≤ (N : ℝ) ^ (0.4999 : ℝ)) :
    markPrice N p X r ≤ 0 := by
  refine mul_nonpos_of_nonneg_of_nonpos (by exact_mod_cast hs : (0:ℝ) ≤ r.sign)
    (sum_nonpos fun t ht => ?_)
  rw [ite_eq_left hs, hd t ht]
  exact direct_nonpos hn (S06.modulus_pos (mem_filter.mp (mem_filter.mp ht).1).1)
    hx (hu t ht) (four_marks ht hk)

def pre (N : ℕ) (c : ℝ) :=
  ∏ p ∈ (small N c).filter (fun p => p < Mertens52.start), (p : ℝ)

/-- Reserve one millionth of the exponent for the complete presieving product. -/
theorem pre_le (hn : threshold ≤ N) (c : ℝ) :
    pre N c ≤ (N:ℝ) ^ (0.000001:ℝ) := by
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have hu : 1 ≤ log 10 := by
    rw [log_ten_eq]
    linarith only [log_two_gt_d9,log_five_gt_d9]
  have hlarge : (Mertens52.start:ℝ)^4 ≤ log N := by
    have hth : (1:ℝ) < threshold := by
      exact_mod_cast (lt_of_lt_of_le (by decide : 1 < 4) tower_facts.2.1)
    refine le_trans ?_ (log_le_log (zero_lt_one.trans hth) (Nat.cast_le.mpr hn))
    rw [threshold, E_step 6, Nat.cast_pow, Nat.cast_ofNat, log_pow]
    exact (show (Mertens52.start:ℝ)^4 ≤ E 6 14000 by exact_mod_cast start_gap.le).trans
      (le_mul_of_one_le_right (by positivity) hu)
  have hb : (10000:ℝ) ≤ Mertens52.start := by exact_mod_cast start_big
  have hsq : (Mertens52.start:ℝ)^2 ≤ 0.000001 * log N := by
    have hx := pow_le_pow_left₀ (by norm_num) hb 2
    linarith only [hlarge, mul_le_mul_of_nonneg_right hx (sq_nonneg (Mertens52.start:ℝ)),
      sq_nonneg (Mertens52.start:ℝ)]
  let P := (small N c).filter (fun p => p < Mertens52.start)
  have hpr : ∀ p ∈ P, 0 < (p:ℝ) := fun p h =>
    Nat.cast_pos.mpr (is_prime N c p (mem_filter.mp h).1).pos
  have hcard : P.card ≤ Mertens52.start := by
    rw [← card_range Mertens52.start]
    exact card_le_card fun p hp => mem_range.mpr (mem_filter.mp hp).2
  unfold pre
  apply (log_le_log_iff (prod_pos hpr) (rpow_pos_of_pos (zero_lt_one.trans hN) _)).mp
  rw [log_prod (fun p hp => (hpr p hp).ne'), log_rpow (zero_lt_one.trans hN)]
  have hsum := sum_le_card_nsmul P (fun p => log p) (Mertens52.start:ℝ) fun p hp =>
    (log_le_self (hpr p hp).le).trans (Nat.cast_le.mpr (mem_filter.mp hp).2.le)
  rw [nsmul_eq_mul] at hsum
  rw [sq] at hsq
  exact hsum.trans ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard)
    (Nat.cast_nonneg _)).trans hsq)

theorem coeff_bounds (hn : threshold ≤ N) (hc : 0 < c) (up : Bool)
    (hq : q ∈ (modulus (small N c)).divisors) :
    |Kernel53.coeff up N c D q| ≤ 1 ∧
      (Kernel53.coeff up N c D q ≠ 0 → (q:ℝ) < pre N c * level N c D) := by
  have hsplit := primeSplit_filter (is_prime N c) Mertens52.start
  have hQP := filter_union_split (P := small N c) Mertens52.start
  have hz : z N c ≤ level N c D := le_max_left _ _
  have hD := ((S10.z_gt_one_iff hn).mpr hc).trans_le hz
  cases up
  · simp only [Kernel53.coeff, Bool.false_eq_true, ite_false, lamPreLowerGen]
    split
    · have hw := lowerWeights_riLam_split hsplit hQP hD
        (fun p hp => (S10.small_lt_z hn (mem_filter.mp hp).1).trans_le hz)
      exact ⟨hw.bound q, hw.level q hq⟩
    · simp
  · have hw := upperWeights_riLam_split hsplit hQP hD
    exact ⟨hw.bound q, hw.level q hq⟩

theorem power_cap (hn : threshold ≤ N) (hd : (d:ℝ) ≤ (N:ℝ)^a)
    (hc : a + c ≤ 0.499899) (hD : D ≤ (N:ℝ) ^ (0.499899 - a)) :
    (d:ℝ) * (pre N c * level N c D) ≤ (N:ℝ) ^ (0.4999:ℝ) := by
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have hp := zero_lt_one.trans hN
  have hlev : level N c D ≤ (N:ℝ) ^ (0.499899 - a) :=
    max_le (rpow_le_rpow_of_exponent_le hN.le (by linarith only [hc])) hD
  have hpos : 0 ≤ level N c D := (rpow_pos_of_pos hp c).le.trans (le_max_left _ _)
  have hpre : 0 ≤ pre N c := prod_nonneg fun _ _ => Nat.cast_nonneg _
  refine (mul_le_mul hd (mul_le_mul (pre_le hn c) hlev hpos (by positivity))
    (mul_nonneg hpre hpos) (by positivity)).trans_eq ?_
  rw [← rpow_add hp, ← rpow_add hp]
  congr 1
  ring

theorem bv_support (hn : threshold ≤ N) (hp : 0 < d) (hd : (d:ℝ) ≤ (N:ℝ)^a)
    (hc : 0 < c) (ha : a + c ≤ 0.499899) (hD : D ≤ (N:ℝ) ^ (0.499899 - a))
    (up : Bool) (hq : q ∈ (modulus (small N c)).divisors)
    (hw : Kernel53.coeff up N c D q ≠ 0) :
    Nat.lcm d q ∈ Icc 1 (Wider51.capN N) := by
  have hq0 := Nat.pos_of_mem_divisors hq
  refine mem_Icc.mpr ⟨Nat.lcm_pos hp hq0, Nat.le_floor ?_⟩
  have h := (coeff_bounds (D:=D) hn hc up hq).2 hw
  calc
    _ ≤ (d:ℝ) * q := by exact_mod_cast Nat.lcm_le_mul hp hq0
    _ ≤ _ := (mul_le_mul_of_nonneg_left h.le (Nat.cast_nonneg d)).trans (power_cap hn hd ha hD)

open Filter

def err (N : ℕ) : Data := fun m => Weighted.logAP N m - Separated.density N m
def budget (N : ℕ) := (1/10^140 + 1/10^150) * H N

theorem bv_l1 : ∀ᶠ N : ℕ in atTop, (∑ m ∈ Icc 1 (Wider51.capN N), |err N m|) ≤ budget N := by
  filter_upwards [Wider51.all_coefficients] with N h
  let w (m : ℕ) : ℝ := if 0 ≤ err N m then 1 else -1
  have hw : ∀ m ∈ Icc 1 (Wider51.capN N), |w m| ≤ 54 * Weighted.tau m ^ 3 := by
    intro m hm
    have ht : 1 ≤ Weighted.tau m := by
      unfold Weighted.tau
      exact_mod_cast (show 1 ≤ m.divisors.card from card_pos.mpr
        ⟨1,Nat.one_mem_divisors.mpr (Nat.one_le_iff_ne_zero.mp (mem_Icc.mp hm).1)⟩)
    have h1 := one_le_pow₀ ht (n:=3)
    unfold w
    split <;> norm_num <;> linarith only [h1]
  refine le_trans (le_of_eq ?_) ((le_abs_self _).trans (h w hw))
  refine sum_congr rfl fun m _ => ?_
  change |err N m| = w m * err N m
  unfold w
  split
  · rename_i hpos
    rw [abs_of_nonneg hpos, one_mul]
  · rename_i hneg
    rw [abs_of_neg (lt_of_not_ge hneg), neg_one_mul]

theorem bv_sum (hn : threshold ≤ N) (hp : 0 < d) (hd : (d:ℝ) ≤ (N:ℝ)^a)
    (hc : 0 < c) (ha : a + c ≤ 0.499899) (hD : D ≤ (N:ℝ) ^ (0.499899 - a))
    (hs : separated N d c) (up : Bool) (f : Data) :
    |∑ q ∈ (modulus (small N c)).divisors,
      Kernel53.coeff up N c D q * f (Nat.lcm d q)| ≤
      ∑ m ∈ Icc 1 (Wider51.capN N), |f m| := by
  let T := (modulus (small N c)).divisors.filter fun q => Kernel53.coeff up N c D q ≠ 0
  have cp : d.Coprime (modulus (small N c)) := Nat.coprime_prod_right_iff.mpr hs
  have heq (q : ℕ) (hq : q ∈ T) : Nat.lcm d q = d * q :=
    (Nat.Coprime.of_dvd_right (Nat.mem_divisors.mp (mem_filter.mp hq).1).1 cp).lcm_eq_mul
  have hi : Set.InjOn (Nat.lcm d) (↑T : Set ℕ) := by
    intro i hi j hj hij
    exact Nat.mul_left_cancel hp ((heq i hi).symm.trans (hij.trans (heq j hj)))
  have hsub : T.image (Nat.lcm d) ⊆ Icc 1 (Wider51.capN N) := by
    intro m hm
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hm
    exact bv_support hn hp hd hc ha hD up (mem_filter.mp hq).1 (mem_filter.mp hq).2
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub fun m _ _ => abs_nonneg (f m))
  rw [sum_image hi, ← sum_subset (show T ⊆ (modulus (small N c)).divisors from
    filter_subset _ _) (f:=fun q => Kernel53.coeff up N c D q * f (Nat.lcm d q)) ?_]
  · refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun q hq => ?_)
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (coeff_bounds hn hc up (mem_filter.mp hq).1).1
  · intro q hq h
    exact mul_eq_zero_of_left (by by_contra he; exact h (mem_filter.mpr ⟨hq,he⟩)) _

/-- Uniform in one separated mark. This estimates the progression sum,
before the correction at the base modulus in the full sieve tail. -/
theorem bv_direct : ∀ᶠ N : ℕ in atTop, ∀ (d : ℕ) (a c D : ℝ) (up : Bool),
    0 < d → (d:ℝ) ≤ (N:ℝ)^a → 0 < c → a + c ≤ 0.499899 →
    D ≤ (N:ℝ) ^ (0.499899 - a) → separated N d c →
    |∑ q ∈ (modulus (small N c)).divisors,
      Kernel53.coeff up N c D q * err N (Nat.lcm d q)| ≤ budget N := by
  filter_upwards [bv_l1, eventually_ge_atTop threshold] with N h hn
  intro d a c D up hp hd hc ha hD hs
  exact (bv_sum hn hp hd hc ha hD hs up (err N)).trans h

def witness : Tables.Row := ⟨[0,0,0,1],1,30150000,41435546083568,41435546083568⟩

theorem witness_mem : witness ∈ Book52.marked := by
  apply List.mem_filter.mpr
  refine ⟨?_, by decide +kernel⟩
  exact List.getElem_mem (l:=Tables.rows) (n:=181) (by decide +kernel)

/-- Row 181 misses even the discounted target for each of the three pricing strategies. -/
theorem witness_obstruction (hn : threshold ≤ N) (hx : 0 ≤ X) (p : Plan)
    (hd : ∀ t ∈ eligible N witness.key, p.step witness t = Direct (p.step witness t).base)
    (hu : ∀ t ∈ eligible N witness.key,
      (modulus t : ℝ) * (p.step witness t).base ≤ (N : ℝ) ^ (0.4999 : ℝ))
    (s : Relax52.Strategy) :
    markPrice N p X witness <
      ((Relax52.quote s witness : ℝ) / Budget.den -
        (Relax52.ticks s witness : ℝ) / 10^9) * H N := by
  refine lt_of_le_of_lt (row_nonpos hn hx p witness (by decide) (by decide) hd hu)
    (mul_pos ?_ (P13.hpos (above hn)))
  cases s <;> norm_num [Relax52.quote, Relax52.ticks, Relax52.basic, witness, Budget.den]

theorem no_direct_quotes (hn : threshold ≤ N) (hx : 0 ≤ X) (p : Plan)
    (hd : ∀ t ∈ eligible N witness.key, p.step witness t = Direct (p.step witness t).base)
    (hu : ∀ t ∈ eligible N witness.key,
      (modulus t : ℝ) * (p.step witness t).base ≤ (N : ℝ) ^ (0.4999 : ℝ))
    (s : Relax52.Strategy) :
    ¬ ∀ r ∈ Book52.marked, (Relax52.quote s r : ℝ) / Budget.den * H N ≤ markPrice N p X r := by
  intro h
  have ht : 0 ≤ (Relax52.ticks s witness:ℝ) / 10^9 := by
    cases s <;> norm_num [Relax52.ticks, Relax52.basic, witness]
  linarith only [h witness witness_mem, witness_obstruction hn hx p hd hu s,
    mul_nonneg ht (P13.hpos (above hn)).le]

theorem bv_example (hn : threshold ≤ N) (hp : 0 < d)
    (hd : (d:ℝ) ≤ (N:ℝ)^(0.3258:ℝ)) (hD : D ≤ (N:ℝ) ^ (0.174099:ℝ))
    (up : Bool) (hq : q ∈ (modulus (small N ordinary)).divisors)
    (hw : Kernel53.coeff up N ordinary D q ≠ 0) :
    Nat.lcm d q ∈ Icc 1 (Wider51.capN N) :=
  bv_support hn hp hd (by norm_num [ordinary]) (by norm_num [ordinary])
    (by rw [show (0.499899:ℝ) - 0.3258 = 0.174099 by norm_num]; exact hD) up hq hw

end Article169.T17
