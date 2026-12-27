import Bridge65
import R64A14
import Route52.J10a
import Route55.D11
import Route55.D19
import Route55.D10
import Route55.Band55
import Route55.D07

/-! First live tariff. All sums count incidences, including multiple marks on one complement. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
open scoped Classical
namespace Article169.R66A17
open Finset Real Filter Tables Pricing Angle Sift GoldbachBelowTwo.Sieve
attribute [local irreducible] Mertens52.eps

variable {N p q : ℕ} {a b : ℝ}

def lo : ℝ := 483039600 / 1838400000
def hi : ℝ := 498543918 / 1838400000

private theorem pool_of_live (hp : p ∈ live N) : p ∈ pool N := by
  obtain ⟨hc, hr, _⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨(mem_sdiff.mp hc).1, hr.1, (Exceptions.conditions hc hr).2.2.1⟩

theorem fee_eq_prefix (N : ℕ) :
    Top.feeAP N 0 = V19.prefixAP N (U20.liveWeight N) 1 * 1.5849056 := by
  rw [Top.feeAP, V19.prefixAP_eq N _ (by decide : 1 ≤ 20), sum_range_one]
  rw [show penalties.getD 0 0 = 15849056 from rfl, Nat.cast_ofNat]
  ring

private theorem first_band (N : ℕ) : V04.band N lo hi = J10a.band N 0 := by
  ext q
  rw [V04.mem_band, J10a.band, F11.eligible, mem_filter, U20.band, mem_filter]
  have l : (cuts.getD 0 0 : ℝ) / 1838400000 = lo := by
    rw [show cuts.getD 0 0 = 483039600 from rfl, Nat.cast_ofNat]; rfl
  have u : (cuts.getD (0+1) 0 : ℝ) / 1838400000 = hi := by
    rw [show cuts.getD (0+1) 0 = 498543918 from rfl, Nat.cast_ofNat]; rfl
  rw [l, u, V04.size]
  tauto

/-- Dropping divisors of N costs exactly zero in the live prefix. -/
theorem prefix_eq_fibers (N : ℕ) :
    V19.prefixAP N (U20.liveWeight N) 1 =
      ∑ q ∈ V04.band N lo hi, ((U20.fiber N q).card : ℝ) := by
  rw [V19.prefixAP_live, first_band]
  change (∑ q ∈ U20.band N 0, ((U20.fiber N q).card : ℝ)) = _
  symm
  refine sum_subset (filter_subset _ _) fun q hq h => ?_
  have he : U20.fiber N q = ∅ := by
    refine eq_empty_of_forall_notMem fun p hp => ?_
    obtain ⟨hl, hd⟩ := mem_filter.mp hp
    exact h (mem_filter.mpr ⟨hq, F11.not_dvd_of_hit (pool_of_live hl)
      (mem_filter.mp (mem_filter.mp hq).1).2 hd⟩)
  rw [he, card_empty, Nat.cast_zero]

/-- Survivor incidences excluded from the live set. The outer sum runs over
marks, so a survivor with several marks receives the corresponding multiplicity. -/
def omitted (N : ℕ) : ℝ :=
  ∑ q ∈ V04.band N lo hi, (((V20.survivors N).filter fun p =>
    q ∣ N-p ∧ (p ∉ Exceptions.clean N ∨ Two (N-p))).card : ℝ)

theorem omitted_nonneg (N : ℕ) : 0 ≤ omitted N := sum_nonneg fun _ _ => Nat.cast_nonneg _

/-- Exact difference between the survivor majorant and the true first prefix. -/
theorem prefix_add_omitted (N : ℕ) :
    V19.prefixAP N (U20.liveWeight N) 1 + omitted N =
      ∑ q ∈ V04.band N lo hi, S14.count N q := by
  rw [prefix_eq_fibers, omitted, ← sum_add_distrib]
  refine sum_congr rfl fun q _ => ?_
  let s := (V20.survivors N).filter fun p => q ∣ N-p
  have hs : U20.fiber N q ⊆ s := by
    intro p hp
    obtain ⟨hl, hd⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨pool_of_live hl, (mem_filter.mp hl).2.1⟩, hd⟩
  have hd : s \ U20.fiber N q = (V20.survivors N).filter (fun p =>
      q ∣ N-p ∧ (p ∉ Exceptions.clean N ∨ Two (N-p))) := by
    ext p
    constructor
    · intro h
      obtain ⟨h, hh⟩ := mem_sdiff.mp h
      obtain ⟨h, hq⟩ := mem_filter.mp h
      refine mem_filter.mpr ⟨h, hq, or_iff_not_imp_left.mpr fun hc => ?_⟩
      by_contra ht
      exact hh (mem_filter.mpr ⟨mem_filter.mpr
        ⟨not_not.mp hc, (mem_filter.mp h).2, ht⟩, hq⟩)
    · intro h
      obtain ⟨h, hq, hf⟩ := mem_filter.mp h
      refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨h,hq⟩, fun e => ?_⟩
      obtain ⟨hc, _, ht⟩ := mem_filter.mp (mem_filter.mp e).1
      exact hf.elim (fun hn => hn hc) ht
  rw [← hd, add_comm, ← Nat.cast_add, card_sdiff_add_card_eq_card hs]
  rfl


private theorem late (hn : threshold ≤ N) :
    V04.band N lo hi ⊆ G19.late N := by
  rw [first_band]
  exact fun _ h => mem_filter.mpr ⟨J10a.band_late hn (by decide : 0 < 20) h,
    (mem_filter.mp h).2⟩

private def block (N : ℕ) (a b : ℝ) := primes (Cut.z N b) \ primes (Cut.z N a)

private theorem bounds (hn : threshold ≤ N) (h : q ∈ block N a b) :
    q.Prime ∧ a ≤ V04.size N q ∧ V04.size N q < b := by
  obtain ⟨hu, hl⟩ := mem_sdiff.mp h
  obtain ⟨hu, hp⟩ := mem_filter.mp hu
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have pos : (0:ℝ) < q := by exact_mod_cast hp.pos
  have h0 := zero_lt_one.trans hN
  have hq : Cut.z N a ≤ q := le_of_not_gt fun ht => hl (mem_filter.mpr ⟨mem_range.mpr ht,hp⟩)
  refine ⟨hp, ?_, ?_⟩
  · rw [V04.size, le_div_iff₀ (log_pos hN), ← log_rpow h0]
    exact log_le_log (by positivity) (Nat.ceil_le.mp hq)
  · rw [V04.size, div_lt_iff₀ (log_pos hN), ← log_rpow h0]
    exact log_lt_log pos (Nat.lt_ceil.mp (mem_range.mp hu))

private theorem subset_block (hn : threshold ≤ N) :
    V04.band N a b ⊆ block N a b := by
  intro q h
  obtain ⟨hp, _, hl, hu⟩ := V04.mem_band.mp h
  have pr := (mem_filter.mp hp).2
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have h0 := zero_lt_one.trans hN
  have hq : (0:ℝ) < q := by exact_mod_cast pr.pos
  rw [V04.size, le_div_iff₀ (log_pos hN), ← log_rpow h0,
    log_le_log_iff (by positivity) hq] at hl
  rw [V04.size, div_lt_iff₀ (log_pos hN), ← log_rpow h0,
    log_lt_log_iff hq (by positivity)] at hu
  exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.lt_ceil.mpr hu), pr⟩,
    fun e => (Nat.ceil_le.mpr hl).not_gt (mem_range.mp (mem_filter.mp e).1)⟩

private theorem mass_upper (hn : threshold ≤ N) :
    ∑ q ∈ V04.band N lo hi, 1 / ((q:ℝ)-1) ≤ 0.031593048 := by
  have h := BL09.interval_sharp hn (by norm_num [lo] : 0.01 ≤ lo)
    (by norm_num [lo,hi] : lo ≤ hi)
  refine le_trans ?_ (h.trans ?_)
  · refine sum_le_sum_of_subset_of_nonneg (subset_block hn) fun q hq _ => ?_
    exact div_nonneg zero_le_one (sub_nonneg.mpr (by
      exact_mod_cast (bounds hn hq).1.one_le))
  · rw [← le_sub_iff_add_le, log_le_iff_le_exp (by norm_num [lo,hi] : 0 < hi / lo)]
    refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 6)
    norm_num [lo, hi, sum_range_succ, Nat.factorial]

open private Article169.S14.retained Article169.S14.endpoint from Route53.S14

/-- The local two-form mass factors into the ordinary prime product and
the inverse density of the progression sieve, also at primes dividing N. -/
theorem mass_identity (hn : threshold ≤ N) (he : Even N) :
    K13.A N (Cut.low N) * Q11.density (small N ordinary) =
      ∏ p ∈ primes (Cut.low N), X02.factor p := by
  rw [R55.small_eq hn, Q11.density, prod_filter, K13.A, ← prod_mul_distrib]
  refine prod_congr rfl fun p hp => ?_
  have pr := (mem_filter.mp hp).2
  have h0 : (0 : ℝ) < p := by exact_mod_cast pr.pos
  have h1 : (1 : ℝ) < p := by exact_mod_cast pr.one_lt
  have hd := sub_pos.mpr (Y15.a_mem_Ioo he pr).2
  rw [inv_mul_eq_div, div_eq_iff hd.ne', mul_comm (X02.factor p)]
  by_cases h : p ∣ N
  · simp only [Y15.a, h, ite_true, not_true_eq_false, ite_false, one_div, X02.factor]
    exact (mul_inv_cancel₀ (sub_pos.mpr (inv_lt_one_of_one_lt₀ h1)).ne').symm
  · simp only [Y15.a, h, ite_false, not_false_eq_true, ite_true, X02.factor]
    have hv := sub_pos.mpr (inv_lt_one_of_one_lt₀ h1)
    rw [← div_eq_mul_inv, eq_div_iff hv.ne']
    have hp1 := sub_pos.mpr h1
    field_simp
    ring

private theorem base_mass (hn : threshold ≤ N) (he : Even N) :
    (log N)^2 ≤ 83.235182 * CN N * K13.A N (Cut.low N) := by
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have hL := log_pos hN
  have hc : 0 < CN N := by linarith only [Sector.cn N]
  have ha : 0 < K13.A N (Cut.low N) := prod_pos fun _ h =>
    inv_pos.mpr (sub_pos.mpr (Y15.a_mem_Ioo he (mem_filter.mp h).2).2)
  have hb : 0.01 ≤ ordinary := by norm_num [ordinary]
  have hl : ordinary * log N ≤ log (Cut.low N) := (R51.log_z hn hb).1
  have hz : 10^22 ≤ log (Cut.low N) := by
    unfold ordinary at hl
    linarith only [hl,K15.huge hn]
  have hm := hl.trans (BD10.mertens hz)
  rw [← mass_identity hn he] at hm
  have hq := BD10.density_upper hn he hb (by norm_num [ordinary])
  have hm' := mul_le_mul_of_nonneg_right hm hL.le
  have hq' := mul_le_mul_of_nonneg_left hq ha.le
  unfold ordinary at hm' hq'
  linarith only [hm',hq',mul_pos hc ha]

/-- A two-form Selberg bound covering the largest prime in slot zero. -/
private theorem row (hn : threshold ≤ N) (he : Even N) (hq : q ∈ V04.band N lo hi) :
    S14.count N q ≤ 100.6468 * H N / ((q:ℝ)-1) := by
  let D := Cut.z N 0.3643582
  have hd : 1 ≤ D := le_trans (by decide) (R51.three_le_z hn
    (by norm_num : (0.01:ℝ) ≤ 0.3643582))
  have hq' : q ∈ Thin.latePrimes N := (mem_filter.mp (late hn hq)).1
  have hcn : 0 < CN N := by linarith only [Sector.cn N]
  have hg : K13.A N (Cut.low N) * 0.8270033 ≤ Selberg.G N (Cut.low N) D := by
    apply Article169.S14.retained hn he (a := 0.0398061) <;> norm_num
  have hm : (N:ℝ) / Selberg.G N (Cut.low N) D ≤ 100.64675 * H N := by
    apply R54.main_term hn he hd
    linarith only [base_mass hn he, mul_le_mul_of_nonneg_left hg hcn.le, sq_nonneg (log N)]
  have hp : (1:ℝ) < q := by exact_mod_cast (F18.mem_late.mp hq').1.one_lt
  have hq0 := zero_lt_one.trans hp
  have hH := P13.hpos (above hn)
  refine (J14a.row hn he hd hq').trans (le_trans (b := 100.6468 * H N / (q:ℝ)) ?_
    (div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)))
  have h := div_le_div_of_nonneg_right (Nat.cast_div_le (m:=N) (n:=q))
    (Selberg.G_pos he hd (Cut.low N)).le
  rw [div_right_comm (N:ℝ)] at h
  rw [le_div_iff₀ hq0]
  have hb : log q / log N < hi := (V04.mem_band.mp hq).2.2.2
  unfold hi at hb
  have ht := Article169.S14.endpoint hn he hq' (by norm_num : (0.35:ℝ) ≤ 0.3643582)
    (by linarith only [hb])
  change (q:ℝ) * (Cut.low N + Selberg.norm N D (Cut.low N)^2) ≤ H N / 10^150 at ht
  linarith only [(le_div_iff₀ hq0).mp h,hm,ht,hH]

/-- A numerical bound at the original tower, without a distribution hypothesis. -/
theorem fee_explicit_full (hn : threshold ≤ N) (he : Even N) :
    Top.feeAP N 0 + 1.5849056 * omitted N ≤ 5.03959 * H N := by
  have hH := P13.hpos (above hn)
  have hu : ∑ q ∈ V04.band N lo hi, S14.count N q ≤
      100.6468 * H N * 0.031593048 := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (mass_upper hn) (by positivity :
      0 ≤ 100.6468 * H N))
    rw [mul_sum]
    refine sum_le_sum fun q hq => ?_
    rw [mul_one_div]
    exact row hn he hq
  rw [fee_eq_prefix]
  rw [← prefix_add_omitted] at hu
  linarith only [hH,hu]

theorem fee_explicit (hn : threshold ≤ N) (he : Even N) :
    Top.feeAP N 0 ≤ 5.03959 * H N := by
  linarith only [fee_explicit_full hn he, omitted_nonneg N]

/-- First log moment on a strict power interval, with both ceiling errors included.
This is the arbitrary-endpoint version of the computation in BE15.moment. -/
private theorem moment (hn : threshold ≤ N) (ha : 0.01 ≤ a) (hab : a ≤ b) :
    (∑ q ∈ block N a b, V04.size N q / ((q:ℝ)-1)) ≤ b - a + 1/10^12 := by
  let l := Cut.z N a - 1
  let u := Cut.z N b - 1
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have h0 := zero_lt_one.trans hN
  have hL := log_pos hN
  have hz : 3 ≤ Cut.z N a := R51.three_le_z hn ha
  have hl : 2 ≤ l := by unfold l; omega
  have hlu : l ≤ u := Nat.sub_le_sub_right
    (Nat.ceil_mono (rpow_le_rpow_of_exponent_le hN.le hab)) 1
  have hlow : a * log N ≤ log l + 1 := by
    have h : (Cut.z N a : ℝ) ≤ 2 * l := by
      exact_mod_cast (show Cut.z N a ≤ 2 * l by unfold l; omega)
    have hm := log_le_log (by exact_mod_cast (show 0 < Cut.z N a by omega)) h
    rw [log_mul (by norm_num) (by exact_mod_cast (show l ≠ 0 by omega))] at hm
    linarith only [hm, (R51.log_z hn ha).1, log_two_lt_d9]
  have hhigh : log u ≤ b * log N := by
    rw [← log_rpow h0]
    exact log_le_log (by exact_mod_cast (show 0 < u by omega))
      (Nat.lt_ceil.mp (show u < Cut.z N b by unfold u; omega)).le
  have hs : block N a b = u.primesLE \ l.primesLE := by
    unfold block u l
    rw [show primes (Cut.z N b) = (Cut.z N b - 1).primesLE from
      Nat.primesBelow_eq_primesLE_sub_one _, show primes (Cut.z N a) =
      (Cut.z N a - 1).primesLE from Nat.primesBelow_eq_primesLE_sub_one _]
  refine le_trans (b := (Window.B u - Window.B l) / log N) ?_ ?_
  · rw [Window.B, Window.B, ← sum_sdiff_eq_sub (Nat.primesLE_mono hlu), sum_div, hs]
    exact sum_le_sum fun _ _ => (div_right_comm _ _ _).le
  · rw [div_le_iff₀ hL]
    linarith only [hlow, hhigh, (Window.bracket hl).1, (Window.bracket (hl.trans hlu)).2,
      K15.huge hn]

/-- The secant has negative intercept. This is why the reciprocal estimate
below is a lower bound, even though we seek an upper bound for the bill. -/
private theorem reciprocal_lower (hn : threshold ≤ N) (ha : 0.01 ≤ a) (hab : a ≤ b)
    (hb : b ≤ 1) :
    2 * ((b-a)/(b+a)) - 2/10^12 ≤ ∑ q ∈ block N a b, 1 / ((q:ℝ)-1) := by
  have h0 : 0 < a := by linarith
  have h1 := h0.trans_le hab
  have ht := sum_range_le_log_div (div_nonneg (sub_nonneg.mpr hab) (by positivity : 0 ≤ b+a))
    ((div_lt_one (by positivity : 0 < b+a)).mpr (show b-a < b+a by linarith)) 1
  rw [show (1+(b-a)/(b+a))/(1-(b-a)/(b+a)) = b/a by
    rw [div_eq_iff (sub_pos.mpr ((div_lt_one (by positivity)).mpr (by linarith)) |>.ne')]
    field_simp
    ring] at ht
  norm_num only [sum_range_one, Nat.cast_zero, mul_zero, zero_add, pow_one, div_one] at ht
  refine le_trans ?_ ((BD11.interval_lower hn ha hab hb).trans ?_)
  · linarith only [ht]
  · refine sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun q hq _ => ?_
    exact div_nonneg zero_le_one (sub_nonneg.mpr (by exact_mod_cast (bounds hn hq).1.one_le))

private def kernel (x : ℝ) := 4.000506 / (0.499899 - x)
private def cost (N : ℕ) (a b : ℝ) :=
  ∑ q ∈ block N a b, kernel (V04.size N q) / ((q:ℝ)-1)

/-- Integrate the secant over a subinterval of the first tariff. -/
private theorem panel (hn : threshold ≤ N) (ha : 0.262 ≤ a) (hab : a ≤ b) (hb : b ≤ 0.272)
    (u : ℝ) (hu : 4.000506 / ((0.499899-a)*(0.499899-b)) *
      (b-a+1/10^12 - (a+b-0.499899) * (2*((b-a)/(b+a)) - 2/10^12)) ≤ u) :
    cost N a b ≤ u := by
  let c := a+b-0.499899
  let m := 4.000506 / ((0.499899-a)*(0.499899-b))
  have hc : 0 ≤ c := by unfold c; linarith
  have ha' : 0 < 0.499899-a := by linarith
  have hb' : 0 < 0.499899-b := by linarith
  have hm : 0 ≤ m := by unfold m; positivity
  have h1 := moment hn (by linarith : 0.01 ≤ a) hab
  have h2 := reciprocal_lower hn (by linarith : 0.01 ≤ a) hab (by linarith)
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left (sub_le_sub h1
    (mul_le_mul_of_nonneg_left h2 hc)) hm).trans hu)
  rw [mul_sum, ← sum_sub_distrib, mul_sum]
  refine sum_le_sum fun q hq => ?_
  obtain ⟨hp, hl, hr⟩ := bounds hn hq
  have hx : 0 < 0.499899 - V04.size N q := by linarith
  rw [mul_one_div, ← sub_div, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (sub_nonneg.mpr (by exact_mod_cast hp.one_le))
  unfold kernel m c
  rw [div_mul_eq_mul_div, div_le_div_iff₀ hx (mul_pos ha' hb')]
  linarith only [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hr.le)]

private theorem split_cost (hn : threshold ≤ N) {c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    cost N a c = cost N a b + cost N b c := by
  have hN : (1:ℝ) ≤ N := by exact_mod_cast (show 1 < N from above hn).le
  have mono {x y : ℝ} (h : x ≤ y) : primes (Cut.z N x) ⊆ primes (Cut.z N y) := by
    intro q hq
    obtain ⟨hq, hp⟩ := mem_filter.mp hq
    exact mem_filter.mpr ⟨mem_range.mpr ((mem_range.mp hq).trans_le
      (Nat.ceil_mono (rpow_le_rpow_of_exponent_le hN h))), hp⟩
  have eq : block N a c = block N a b ∪ block N b c := by
    ext q
    constructor
    · intro h
      obtain ⟨hc, ha⟩ := mem_sdiff.mp h
      by_cases hq : q ∈ primes (Cut.z N b)
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hq,ha⟩)
      · exact mem_union_right _ (mem_sdiff.mpr ⟨hc,hq⟩)
    · intro h
      rcases mem_union.mp h with h | h
      · obtain ⟨hb, ha⟩ := mem_sdiff.mp h
        exact mem_sdiff.mpr ⟨mono hbc hb,ha⟩
      · obtain ⟨hc, hb⟩ := mem_sdiff.mp h
        exact mem_sdiff.mpr ⟨hc,fun hq => hb (mono hab hq)⟩
  have hd : Disjoint (block N a b) (block N b c) :=
    disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp hy).2 (mem_sdiff.mp hx).1
  rw [cost, eq, sum_union hd]
  rfl

private theorem integrated (hn : threshold ≤ N) : cost N lo hi ≤ 0.5426118 := by
  have h₀ := panel hn (by norm_num [lo] : 0.262 ≤ lo)
    (by norm_num [lo] : lo ≤ 0.2648584) (by norm_num) 0.135428001 (by norm_num [lo])
  have h₁ := panel hn (by norm_num : (0.262:ℝ) ≤ 0.2648584)
    (by norm_num : (0.2648584:ℝ) ≤ 0.2669668) (by norm_num) 0.135564888 (by norm_num)
  have h₂ := panel hn (by norm_num : (0.262:ℝ) ≤ 0.2669668)
    (by norm_num : (0.2669668:ℝ) ≤ 0.2690752) (by norm_num) 0.135721466 (by norm_num)
  have h₃ := panel hn (by norm_num : (0.262:ℝ) ≤ 0.2690752)
    (by norm_num [hi] : 0.2690752 ≤ hi) (by norm_num [hi]) 0.135897442 (by norm_num [hi])
  rw [split_cost hn (b := 0.2669668) (by norm_num [lo]) (by norm_num [hi]),
      split_cost hn (a := lo) (b := 0.2648584) (by norm_num [lo]) (by norm_num),
      split_cost hn (a := 0.2669668) (b := 0.2690752) (by norm_num) (by norm_num [hi])]
  linarith only [h₀,h₁,h₂,h₃]

/-- Full variable radius on each prime in the first slot. -/
private theorem scalar (hn : threshold ≤ N) (he : Even N) (hq : q ∈ V04.band N lo hi) :
    Charge55.scalar N (BL18.radius N q) ≤ kernel (V04.size N q) * H N := by
  obtain ⟨hp, _, hq₀, hq₁⟩ := V04.mem_band.mp hq
  unfold lo at hq₀
  unfold hi at hq₁
  let x := V04.size N q
  let t := (0.499899 - x) * 1149 / 100
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have hq' : (0:ℝ) < q := by exact_mod_cast (mem_filter.mp hp).2.pos
  have h0 := zero_lt_one.trans hN
  have hl := log_pos hN
  have hcn : 0 < CN N := by linarith only [Sector.cn N]
  have hx : 0 < 0.499899 - x := by unfold x; linarith only [hq₁]
  have ht : 0 < t := by unfold t; positivity
  have hu : t ≤ 3 := by unfold t x; linarith only [hq₀]
  have hd : (N:ℝ)^(0.499899 - x) ≤ BL18.radius N q := by
    rw [BL18.radius, rpow_sub h0, show (N:ℝ)^x = q by
      unfold x
      rw [rpow_def_of_pos h0, V04.size, mul_div_cancel₀ _ hl.ne', exp_log hq']]
  have hF : buchstabF cBuchstab t ≤ 3.562588 / t := by
    rw [buchstabF_on_zero_three _ ht hu]
    exact div_le_div_of_nonneg_right BD07.constant_upper ht.le
  have hf : Kernel53.factor true N ordinary (BL18.radius N q) ≤ 3.562591 / t := by
    refine (BL07.ordinary_le hn hd ht (by unfold t ordinary; exact le_of_eq (by ring)) hF).trans ?_
    rw [← le_sub_iff_add_le', ← sub_div, le_div_iff₀ ht]
    linarith only [hu]
  have hdens := (le_div_iff₀ hl).mpr (BD10.density_upper hn he
    (by norm_num [ordinary] : 0.01 ≤ ordinary) (by norm_num [ordinary]))
  have hden0 := (positive_density he ordinary).le
  unfold Charge55.scalar
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hf hden0)
    (BL01.mass_nonneg N)).trans ?_
  refine (mul_le_mul (BL01.mass_le hn) (mul_le_mul_of_nonneg_right hdens
    (by positivity : 0 ≤ 3.562591 / t)) (by positivity) (by positivity)).trans ?_
  calc
    _ = (1.000001 * 1.12291902 * 3.562591) / (0.499899-x) * H N := by
      unfold t ordinary H
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (by norm_num) hx.le) (P13.hpos (above hn)).le

/-- A single BV remainder covers all four panels, before applying any asymptotic result. -/
theorem prefix_error_full (hn : threshold ≤ N) (he : Even N) :
    V19.prefixAP N (U20.liveWeight N) 1 + omitted N ≤
      0.5426118 * H N + 3 * Charge55.totalErr N := by
  have herr := (sum_le_sum_of_subset_of_nonneg (f := Charge55.excess N (BL18.radius N))
    (late hn) (fun _ _ _ => abs_nonneg _)).trans (Charge55.error hn he (BD19.admissible hn))
  have hH := P13.hpos (above hn)
  have hm : (∑ q ∈ V04.band N lo hi, kernel (V04.size N q) / ((q:ℝ)-1)) ≤ 0.5426118 := by
    refine le_trans (sum_le_sum_of_subset_of_nonneg (subset_block hn) ?_) (integrated hn)
    intro q hq _
    obtain ⟨hp, _, hu⟩ := bounds hn hq
    have hpos : 0 < 0.499899 - V04.size N q := by unfold hi at hu; linarith only [hu]
    exact div_nonneg (div_nonneg (by norm_num) hpos.le)
      (sub_nonneg.mpr (by exact_mod_cast hp.one_le))
  rw [prefix_add_omitted]
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_right hm hH.le) herr)
  rw [sum_mul, ← sum_add_distrib]
  refine sum_le_sum fun q hq =>
    (Charge55.pointwise hn he (late hn hq) (BL18.radius N)).trans (add_le_add ?_ le_rfl)
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (scalar hn he hq)
    (sub_nonneg.mpr (by exact_mod_cast (mem_filter.mp (V04.mem_band.mp hq).1).2.one_le))

theorem prefix_error (hn : threshold ≤ N) (he : Even N) :
    V19.prefixAP N (U20.liveWeight N) 1 ≤ 0.5426118 * H N + 3 * Charge55.totalErr N :=
  (le_add_of_nonneg_right (omitted_nonneg N)).trans (prefix_error_full hn he)

/-- Both finite estimates apply to the actual charge with the same omitted incidences.
The variable-radius bound uses only one copy of the total progression error budget. -/
theorem main (hn : threshold ≤ N) (he : Even N) :
    (∑ p ∈ live N, Pricing.charge N 0 (N-p)) = Top.feeAP N 0 ∧
    Top.feeAP N 0 + 1.5849056 * omitted N ≤
      min (5.03959 * H N) (0.85998848044608 * H N + 4.7547168 * Charge55.totalErr N) := by
  refine ⟨U20.charge_ap N 0, le_min (fee_explicit_full hn he) ?_⟩
  rw [fee_eq_prefix]
  linarith only [prefix_error_full hn he, P13.hpos (above hn)]

theorem fee_error (hn : threshold ≤ N) (he : Even N) :
    Top.feeAP N 0 ≤ 0.85998848044608 * H N + 4.7547168 * Charge55.totalErr N := by
  exact (le_add_of_nonneg_right (mul_nonneg (by norm_num : (0:ℝ) ≤ 1.5849056)
    (omitted_nonneg N))).trans ((main hn he).2.trans (min_le_right _ _))

/-- The shared BV bound gives a numerical price also after retaining all omitted marks. -/
theorem fee_eventually_full : ∀ᶠ N : ℕ in atTop, Even N →
    Top.feeAP N 0 + 1.5849056 * omitted N ≤ 0.859988481 * H N := by
  filter_upwards [Prefix54.eventual, eventually_ge_atTop threshold] with N hb hn he
  rw [fee_eq_prefix]
  linarith only [prefix_error_full hn he, Band55.small_error hn hb, P13.hpos (above hn)]

/-- Unconditional first tariff for all sufficiently large even targets. -/
theorem fee_eventually : ∀ᶠ N : ℕ in atTop, Even N →
    Top.feeAP N 0 ≤ 0.859988481 * H N := by
  filter_upwards [fee_eventually_full] with N h he
  linarith only [h he, omitted_nonneg N]

theorem price_zero : Angle.a 0 = 1.5849056 * 0.45558926865371 := by
  norm_num [Angle.a, penalties, markerPrices, markerScale, List.getD]

/-- Give a sufficient numerical saving against the original zero-slack price.
No lower bound on omitted marks is presumed. -/
theorem gap_eventually : ∀ᶠ N : ℕ in atTop, Even N →
    Top.feeAP N 0 - Angle.a 0 * H N ≤ 1.5849056 * (0.087022531347 * H N - omitted N) := by
  filter_upwards [Prefix54.eventual, eventually_ge_atTop threshold] with N hb hn he
  rw [fee_eq_prefix, price_zero]
  linarith only [prefix_error_full hn he, Band55.small_error hn hb, P13.hpos (above hn)]

/-- The R64 examples still occur arbitrarily far into the range of the new bound. -/
theorem positive_bounded (B : ℕ) :
    ∃ N ≥ max threshold B, Even N ∧ 4.7547168 ≤ Top.feeAP N 0 ∧
      Top.feeAP N 0 ≤ 0.859988481 * H N := by
  obtain ⟨T, ht⟩ := eventually_atTop.1 fee_eventually
  obtain ⟨N,hN,he,_,hp⟩ := R64A14.positive_slot (max B T) (by decide : 0 < 19)
  have hBT := (le_max_right _ _).trans hN
  refine ⟨N, max_le ((le_max_left _ _).trans hN) ((le_max_left _ _).trans hBT), he,
    le_trans ?_ hp, ht N ((le_max_right _ _).trans hBT) he⟩
  norm_num [penalties, List.getD]

#print axioms main
#print axioms prefix_add_omitted
#print axioms fee_explicit
#print axioms prefix_error_full
#print axioms fee_error
#print axioms fee_eventually_full
#print axioms fee_eventually
#print axioms gap_eventually
#print axioms positive_bounded
end Article169.R66A17
