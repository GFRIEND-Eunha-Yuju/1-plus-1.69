import Route54.Four54
import Route52.J01a

/-! The first two bands of the signed ledger. The two singletons, their
diagonals and the mixed pair are combined before the sieve estimate. -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 24576
set_option maxHeartbeats 5000000
open scoped Classical
namespace Article169.BL13
open Finset Real Tables Sift Book52 V20

variable {N : ℕ}

def ones (N p : ℕ) := (marks N (N-p)).count 1
def cross (N : ℕ) : ℝ := ∑ p ∈ survivors N, (T13.hits N p : ℝ) * ones N p
def pairs (N : ℕ) : ℝ := ∑ p ∈ survivors N, ((ones N p).choose 2 : ℝ)

abbrev select (r : Row) : Prop := r.key = [1] ∨ r.key = [0,1] ∨ r.key = [1,1]
def added := T13.other.filter fun r => decide (select r)
def other := T13.other.filter fun r => decide (¬ select r)

private def single : Row := ⟨[1], -1, 140377358, -116870417575928870, -116870417575928870⟩
private def mixed : Row := ⟨[0,1], 1, 108679245, 21806704013458000, 21806704013458000⟩
private def double : Row := ⟨[1,1], 1, 100754717, 7482148675459500, 7482148675459500⟩

private theorem added_eq : added = [single,mixed,double] := by rfl
theorem other_length : other.length = 184 := by decide +kernel

private theorem obs_eq (N : ℕ) (r : Row) :
    obs N r = ∑ p ∈ survivors N, weight N r p := by
  rw [obs, expand _ _ _ (is_prime N ordinary), survivors, sum_filter]
  refine sum_congr rfl fun p hp => ?_
  have h : rough N (N-p) ↔ ∀ q ∈ small N ordinary, ¬q ∣ N-p := root_iff hp ordinary
  simp only [indicator, ← h, ite_mul, one_mul, zero_mul]

theorem band_eq (N : ℕ) :
    J12a.bandCount N 1 = ∑ p ∈ survivors N, (ones N p : ℝ) := by
  have hs : obs N single = -J12a.bandCount N 1 := by
    rw [obs, J12a.sumAP_singleton (r := single) (i := 1) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) rfl,
      ite_eq_right (by decide : (1:ℕ) ≠ 2001)]
    rfl
  apply neg_injective
  rw [← hs, obs_eq, ← sum_neg_distrib]
  refine sum_congr rfl fun p _ => ?_
  simp [weight, incidence, single, Q04.count_queries_singleton _ 1 (by decide), ones]

/-- Exact three-row increment in normalized weight units. -/
theorem added_total (N : ℕ) :
    Book52.total (obs N) added / 10^7 =
      -14.0377358 * J12a.bandCount N 1 + 10.8679245 * cross N + 10.0754717 * pairs N := by
  have hs : obs N single = -J12a.bandCount N 1 := by
    rw [obs_eq, band_eq, ← sum_neg_distrib]
    refine sum_congr rfl fun p _ => ?_
    simp [weight, incidence, single, Q04.count_queries_singleton _ 1 (by decide), ones]
  have hm : obs N mixed = cross N := by
    rw [obs_eq, cross]
    refine sum_congr rfl fun p _ => ?_
    rw [weight, J01a.incidence_pair (marks N (N-p)) (List.pairwise_insertionSort (· ≤ ·) _)
      (by decide : 0 < 1) (by decide) mixed rfl]
    simp [mixed, T13.hits, ones]
  have hd : obs N double = pairs N := by
    rw [obs_eq, pairs]
    refine sum_congr rfl fun p _ => ?_
    rw [weight, J02a.incidence_diag _ 1 (by decide) double rfl]
    simp [double, ones]
  rw [added_eq, Book52.total]
  simp only [List.map_cons, List.sum_cons, List.map_nil, List.sum_nil, hs, hm, hd]
  norm_num [single, mixed, double]
  ring

def contribution (N : ℕ) := Four54.contribution N + Book52.total (obs N) added / 10^7
def remainder (N : ℕ) := Book52.total (obs N) other / 10^7

theorem ledger_eq (N : ℕ) :
    sumAP N (small N ordinary) (Joint.combined N) = contribution N + remainder N := by
  have h : Book52.total (obs N) T13.other =
      Book52.total (obs N) added + Book52.total (obs N) other := by
    unfold Book52.total added other
    rw [← List.sum_map_filter_add_sum_map_filter_not select
      (fun r => (r.amp:ℝ) * obs N r) T13.other]
  rw [T13.ledger_eq, h, contribution, Four54.contribution, remainder]
  ring

/-- An alternative bound using just the original shifted count and the band moments. -/
theorem band_lower (hn : threshold ≤ N) (he : Even N)
    (hs : 10.28183 * H N < sift N shifted) :
    185.07293 * H N + 3.169811 * Ux13.spread N -
      14.0377358 * J12a.bandCount N 1 + 10.8679245 * cross N + 10.0754717 * pairs N <
      contribution N := by
  rw [contribution, added_total]
  linarith only [Four54.positive hn he hs]

/-- The first two bands end at the second interior table edge. -/
def edge : ℝ := 0.1195

private theorem cut_iff (N m : ℕ) :
    cut edge N m ↔ rough N m ∧ (marks N m).count 0 + (marks N m).count 1 = 0 := by
  have hl (q : ℕ) : 2 ≤ level N q ↔ edge ≤ log q / log N := by
    rw [V18.le_level_iff (by decide : 1 ≤ 2) (by decide)]
    norm_num [edge, edges, List.getD]
  rw [Nat.add_eq_zero_iff, List.count_eq_zero, List.count_eq_zero, marks,
    List.mem_insertionSort, List.mem_insertionSort]
  constructor
  · rintro ⟨hm,h⟩
    have ha : ∀ i ∈ m.primeFactorsList.dedup.map (level N), 2 ≤ i := by
      intro i hi
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hi
      exact (hl q).mpr (h q (Nat.mem_primeFactors_iff_mem_primeFactorsList.mpr
        (List.mem_dedup.mp hq)))
    exact ⟨⟨hm, fun q hq => (by norm_num [edge] : (100:ℝ)/1149 ≤ edge).trans (h q hq)⟩,
      fun h0 => by have := ha _ h0; omega, fun h1 => by have := ha _ h1; omega⟩
  · rintro ⟨hr,h0,h1⟩
    refine ⟨hr.1,fun q hq => (hl q).mp ?_⟩
    have hm : level N q ∈ m.primeFactorsList.dedup.map (level N) :=
      List.mem_map.mpr ⟨q,List.mem_dedup.mpr
        (Nat.mem_primeFactors_iff_mem_primeFactorsList.mp hq),rfl⟩
    have hz : level N q ≠ 0 := fun e => h0 (e ▸ hm)
    have ho : level N q ≠ 1 := fun e => h1 (e ▸ hm)
    omega

theorem edge_eq (N : ℕ) :
    sift N edge = ∑ p ∈ survivors N,
      if T13.hits N p + ones N p = 0 then (1:ℝ) else 0 := by
  rw [sift, expand _ _ _ (is_prime N edge), survivors, sum_filter]
  refine sum_congr rfl fun p hp => ?_
  simp only [indicator, ← root_iff hp, cut_iff, mul_one, T13.hits, ones]
  by_cases hr : rough N (N-p) <;> simp [hr]

theorem shifted_eq (N : ℕ) :
    sift N shifted = ∑ p ∈ survivors N, if T13.hits N p = 0 then (1:ℝ) else 0 := by
  rw [sift, expand _ _ _ (is_prime N shifted), survivors, sum_filter]
  refine sum_congr rfl fun p hp => ?_
  have h : Q01.roughNext N (N-p) ↔ ∀ q ∈ small N shifted, ¬q ∣ N-p := root_iff hp shifted
  simp only [indicator, ← h, Q01.roughNext_iff, mul_one, T13.hits, List.count_eq_zero]
  split_ifs <;> tauto

/-- The excess over using the zero-label quadratic for both labels. -/
def refund (a b : ℕ) : ℝ :=
  (if a = 0 ∧ b ≠ 0 then 5.3207547 else 0) +
    (4.5283019 * a - 4.5283018) * b + 3.7358491 * (b.choose 2 : ℝ)

private theorem choose_two (n : ℕ) :
    (n.choose 2 : ℝ) = (n:ℝ) * (n - 1 : ℝ) / 2 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right, Nat.cast_add, ih, Nat.cast_succ]
    ring

theorem refund_nonneg (a b : ℕ) : 0 ≤ refund a b := by
  unfold refund
  by_cases ha : a = 0
  · subst a
    rw [choose_two]
    by_cases hb : b ≤ 1
    · interval_cases b <;> norm_num
    have h : (2:ℝ) ≤ b := by exact_mod_cast (show 2 ≤ b by omega)
    rw [ite_eq_left (show (0:ℕ) = 0 ∧ b ≠ 0 by omega), Nat.cast_zero]
    nlinarith only [h, sq_nonneg ((b:ℝ)-2)]
  · have h : (1:ℝ) ≤ a := by exact_mod_cast (show 1 ≤ a by omega)
    rw [ite_eq_right (fun e => ha e.1)]
    exact add_nonneg (add_nonneg le_rfl (mul_nonneg (by linarith) (by positivity))) (by positivity)

theorem local_eq (a b : ℕ) :
    18.0000001 * (if a = 0 then (1:ℝ) else 0) + Ux13.gain a -
      14.0377358 * b + 10.8679245 * a * b + 10.0754717 * (b.choose 2 : ℝ) =
    18.0000001 * (if a+b = 0 then (1:ℝ) else 0) + Ux13.gain (a+b) + refund a b := by
  rw [refund, choose_two]
  by_cases ha : a = 0
  · subst a
    by_cases hb : b = 0
    · subst b
      norm_num [Ux13.gain]
    · simp [Ux13.gain, hb]
      ring
  · simp [Ux13.gain, ha]
    ring

/-- Exact gain above the two-hit minimum, including mixed-label refunds. -/
def bonus (N : ℕ) := ∑ p ∈ survivors N,
  (Ux13.gain (T13.hits N p + ones N p) + refund (T13.hits N p) (ones N p))

theorem bonus_nonneg (N : ℕ) : 0 ≤ bonus N := by
  refine sum_nonneg fun p _ => add_nonneg (le_trans ?_ (Ux13.gain_lower _)) (refund_nonneg _ _)
  split <;> positivity

theorem contribution_eq (N : ℕ) :
    contribution N = 18.0000001 * sift N edge - 0.0000001 * sift N ordinary + bonus N := by
  have h := sum_congr (s₁ := survivors N) rfl fun p _ => local_eq (T13.hits N p) (ones N p)
  simp only [mul_assoc (10.8679245:ℝ), sum_add_distrib, sum_sub_distrib, ← mul_sum] at h
  rw [contribution, show Four54.contribution N = Ux13.roots N from rfl,
    Ux13.roots_eq, added_total, band_eq, cross, pairs, shifted_eq, edge_eq, bonus,
    sum_add_distrib]
  linarith only [h]

theorem signed_eq (N : ℕ) :
    sumAP N (small N ordinary) (Joint.combined N) =
      18.0000001 * sift N edge - 0.0000001 * sift N ordinary + bonus N + remainder N := by
  rw [ledger_eq, contribution_eq]

/-- On a shifted survivor the first label-one hit costs 14.0377358.
Every further hit costs at most 3.9622641 after the diagonal rebate. -/
theorem shifted_lower (N : ℕ) :
    3.9622642 * sift N shifted + 14.0377359 * sift N edge -
      0.0000001 * sift N ordinary - 3.9622641 * J12a.bandCount N 1 ≤ contribution N := by
  have loc (a b : ℕ) :
      3.9622642 * ((if a = 0 then (1:ℝ) else 0) - (if a+b = 0 then 1 else 0)) ≤
        3.9622641 * b + Ux13.gain (a+b) + refund a b := by
    have hg : 0 ≤ Ux13.gain (a+b) := by
      refine le_trans ?_ (Ux13.gain_lower _)
      split <;> positivity
    have hr := refund_nonneg a b
    by_cases ha : a = 0
    · subst a
      by_cases hb : b ≤ 1
      · interval_cases b <;> norm_num [Ux13.gain, refund]
      have hb' : (2:ℝ) ≤ b := by exact_mod_cast (show 2 ≤ b by omega)
      rw [ite_eq_left rfl, ite_eq_right (by omega : ¬0 + b = 0)]
      linarith only [hb', hg, hr]
    · rw [ite_eq_right ha, ite_eq_right (by omega : ¬a + b = 0)]
      linarith only [hg, hr, Nat.cast_nonneg (α:=ℝ) b]
  have h := sum_le_sum (s := survivors N) fun p _ => loc (T13.hits N p) (ones N p)
  simp only [sum_add_distrib, ← mul_sum, sum_sub_distrib] at h
  rw [contribution_eq, shifted_eq, edge_eq, band_eq, bonus, sum_add_distrib]
  linarith only [h]

section Analytic
open Kernel53 GoldbachBelowTwo.Sieve
attribute [local irreducible] Mertens52.eps

/-- Use the full level allowed by the pre-sieving width estimate. -/
def scale (N : ℕ) := (N:ℝ)^(0.499899:ℝ)

private theorem beta (hn : threshold ≤ N) (he : Even N) {c : ℝ} (hc : ordinary ≤ c) :
    |T04.beta false N c (scale N)| ≤ 2 := by
  refine (Ux04.beta_small hn he hc _).trans ?_
  exact div_le_self (by norm_num) (one_le_pow₀ (by norm_num))

variable {c d f : ℝ}

-- Pair54's discrepancy argument also applies at the second interior edge.
private theorem base (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N)
    (hl : ordinary ≤ c) (hu : c ≤ 0.499899) :
    Ideal53.price false N 1 c (scale N) (Abel54.mass N) - 3 * (H N/10^139) ≤ sift N c := by
  have hp : 0 < c := lt_of_lt_of_le (by norm_num [ordinary]) hl
  have hm : 1 ≤ (N:ℝ) := by exact_mod_cast (show 1 < N from above hn).le
  have hs : (1:ℕ) * Kernel53.level N c (scale N) ≤ (N:ℝ)^(0.499899:ℝ) := by
    rw [Nat.cast_one,one_mul]
    exact max_le (rpow_le_rpow_of_exponent_le hm
      hu) (le_refl _)
  have h₀ := Pair54.absolute hn hb
  have h := (T04.test_bound hn he hp (d:=1) (by decide) (Nat.coprime_one_left _)
    (fun _ _ => Nat.coprime_one_left _) (D:=scale N) (Ux17.width_le hn hs)
    false (realAP N) (Abel54.mass N)).trans h₀
  have hi : 1 ∈ Wider51.slice N := by
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,Nat.le_floor ?_⟩,Nat.coprime_one_left _⟩
    rw [Nat.cast_one]
    exact Real.one_le_rpow hm (by norm_num)
  have hj := (single_le_sum (f:=fun q => |T04.err (realAP N) (Abel54.mass N) q|)
    (fun _ _ => abs_nonneg _) hi).trans h₀
  have hk := mul_le_mul (beta hn he hl) hj (abs_nonneg _) (by norm_num)
  rw [← abs_mul] at hk
  linarith only [(abs_le.mp h).1,(abs_le.mp hk).1,Test53.root hn he hp (scale N)]

private theorem numeric (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N)
    (hl : ordinary ≤ c) (hu : c ≤ 0.499899)
    (hd : d * CN N / log N ≤ Q11.density (small N c))
    (hf : f ≤ Kernel53.factor false N c (scale N)) (hd0 : 0 ≤ d) (hf0 : 0 ≤ f) :
    (0.99999999*d*f - 3/10^139) * H N ≤ sift N c := by
  have hL : 0 < log N := by linarith only [K15.huge hn]
  have hCN : 0 < CN N := by linarith only [Sector.cn N]
  have h₁ := mul_le_mul hd hf hf0 ((by positivity : 0 ≤ d * CN N / log N).trans hd)
  have h₂ := mul_le_mul (Pair54.mass_lower hn) h₁ (by positivity)
    ((by positivity : 0 ≤ (0.99999999 * (N:ℝ)) / log N).trans (Pair54.mass_lower hn))
  have h₃ := base hn he hb hl hu
  rw [Ideal53.price,Nat.totient_one,Nat.cast_one,div_one] at h₃
  have e : (0.99999999 * (N:ℝ)) / log N * (d * CN N / log N * f) = 0.99999999*d*f*H N := by
    unfold H
    ring
  rw [e] at h₂
  linarith only [h₂,h₃]

open MeasureTheory intervalIntegral

private theorem constant_lower : 3.5612 ≤ cBuchstab := by
  have hh : (820159 / 100000 : ℚ) ≤ harmonic 2047 := by decide +kernel
  have hh' := (Rat.cast_le (K := ℝ)).mpr hh
  rw [Rat.cast_div, Rat.cast_ofNat, Rat.cast_ofNat] at hh'
  have hg := eulerMascheroniSeq_lt_eulerMascheroniConstant 2047
  rw [eulerMascheroniSeq, show (↑(2047:ℕ) : ℝ) + 1 = 2^11 by norm_num, log_pow,
    Nat.cast_ofNat] at hg
  have h : 0.57696 ≤ eulerMascheroniConstant := by linarith only [hg,hh',log_two_lt_d9]
  have he := (sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.57696) 8).trans
    (exp_le_exp.mpr h)
  unfold cBuchstab
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 2))
  norm_num [Finset.sum_range_succ, Nat.factorial]

/-- Integrating the reciprocal lower bound for the upper function. -/
private theorem first {s : ℝ} (hs : 2 ≤ s) :
    cBuchstab * log (s - 1) ≤ s * buchstabf cBuchstab s := by
  have hi : IntervalIntegrable (fun t : ℝ => (t - 1)⁻¹) volume 2 s := by
    refine ContinuousOn.intervalIntegrable ?_
    refine (continuousOn_id.sub continuousOn_const).inv₀ fun t ht => ?_
    rw [Set.uIcc_of_le hs] at ht
    show t - 1 ≠ 0
    linarith [ht.1]
  have hd : ∀ t ∈ Set.uIcc (2 : ℝ) s, HasDerivAt (fun x : ℝ => log (x - 1)) (t - 1)⁻¹ t := by
    intro t ht
    rw [Set.uIcc_of_le hs] at ht
    have h : HasDerivAt (fun x : ℝ => x - 1) 1 t := by
      simpa using (hasDerivAt_id t).sub_const (1 : ℝ)
    simpa using h.log (by linarith [ht.1])
  have hl : (∫ t in (2 : ℝ)..s, (t - 1)⁻¹) = log (s - 1) := by
    rw [integral_eq_sub_of_hasDerivAt hd hi]
    norm_num
  have hu := buchstabf_integral_eq_from_two cBuchstab hs
  rw [buchstabf_le_two _ le_rfl, mul_zero, sub_zero] at hu
  rw [hu, ← hl, ← intervalIntegral.integral_const_mul]
  refine integral_mono_on hs (hi.const_mul _) (buchstab_intervalIntegrable_shift
    (buchstabF_continuousOn _) (by norm_num) (by linarith)) fun t ht => ?_
  have hp : 0 < t - 1 := by linarith [ht.1]
  rw [← div_eq_mul_inv]
  by_cases h : t - 1 ≤ 3
  · exact (buchstabF_on_zero_three _ hp h).ge
  have hb := (buchstabF_sandwich cBuchstab_pos (le_refl 2) (show 2 ≤ t - 1 by linarith)).1
  rw [buchstabF_on_zero_three _ (by norm_num : (0:ℝ) < 2) (by norm_num)] at hb
  rw [div_le_iff₀ hp, mul_comm]
  refine le_trans ?_ hb
  exact le_trans (by linarith only : cBuchstab ≤ 2 * (cBuchstab / 2))
    (le_add_of_nonneg_right (mul_nonneg (by linarith) (buchstabf_nonneg cBuchstab_pos.le _)))

private theorem buchstab_edge : 0.985722 ≤ buchstabf cBuchstab 4.18325 := by
  have hl : 1.1579026 ≤ log (4.18325 - 1) := by
    have h := sum_range_le_log_div
      (by norm_num : (0:ℝ) ≤ 18325/618325)
      (by norm_num : (18325:ℝ)/618325 < 1) 3
    rw [show (1 + (18325:ℝ)/618325) / (1 - 18325/618325) =
      (4.18325 - 1) / 3 by norm_num, log_div (by norm_num) (by norm_num)] at h
    norm_num [sum_range_succ] at h
    norm_num
    linarith only [h, log_three_gt_d9]
  have h := (mul_le_mul constant_lower hl (by norm_num) cBuchstab_pos.le).trans
    (first (by norm_num : (2:ℝ) ≤ 4.18325))
  linarith only [h]

theorem factor_edge (hn : threshold ≤ N) :
    0.985721 ≤ Kernel53.factor false N edge (scale N) := by
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have hp := zero_lt_one.trans hN
  have hz := (S10.z_gt_one_iff hn).mpr (by norm_num [edge] : 0 < edge)
  have h : 4.18325 ≤ log (Kernel53.level N edge (scale N)) / log (Core53.z N edge) := by
    rw [le_div_iff₀ (log_pos hz)]
    refine le_trans ?_ (log_le_log (rpow_pos_of_pos hp (0.499899:ℝ)) (le_max_right _ _))
    rw [Core53.z, log_rpow hp, log_rpow hp, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by norm_num [edge]) (log_pos hN).le
  have hs : (0:ℝ) < 4.18325 := by norm_num
  have hm := buchstabf_monotoneOn cBuchstab_pos (Set.mem_Ioi.mpr hs)
    (Set.mem_Ioi.mpr (hs.trans_le h)) h
  simp only [Kernel53.factor, Bool.false_eq_true, ite_false]
  linarith only [buchstab_edge, hm, Positive54.eps_small]

theorem edge_density (hn : threshold ≤ N) (he : Even N) :
    9.1087028 * CN N / log N ≤ Q11.density (small N edge) := by
  have h := Ux11.density hn he
  have hc := S17.density_compare hn (a := ordinary) (c := edge)
    (by norm_num [ordinary]) (by norm_num [ordinary, edge])
  have hs := (positive_density he edge).le
  have hl := mul_le_mul_of_nonneg_right Positive54.eps_small hs
  rw [mul_div_assoc] at h ⊢
  unfold ordinary at h hc
  unfold edge at hc hs hl ⊢
  linarith only [h, hc, hs, hl]

theorem edge_lower (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    8.97863954 * H N < sift N edge := by
  have h := numeric hn he hb (c:=edge) (by norm_num [edge,ordinary]) (by norm_num [edge])
    (edge_density hn he) (factor_edge hn) (by norm_num) (by norm_num)
  linarith only [h, P13.hpos (above hn)]

end Analytic

private theorem ordinary_upper (hn : threshold ≤ N) (he : Even N) :
    sift N ordinary ≤ 97.662 * H N := by
  rw [sift, J11a.rough_eq hn]
  exact Concentration.survivors hn he

/-- The two root counts and five marked rows give a positive contribution
with the whole excess over the two-hit floor still available. -/
theorem positive (hn : threshold ≤ N) (he : Even N)
    (hc : 8.97863954 * H N < sift N edge) :
    161.6155028 * H N + bonus N < contribution N := by
  rw [contribution_eq]
  linarith only [hc, ordinary_upper hn he, P13.hpos (above hn)]

/-- Three interchangeable lower bounds, each charging the same seven terms. -/
def lower (N : ℕ) :=
  max (161.6155028 * H N + bonus N)
    (max (166.7790877 * H N - 3.9622641 * J12a.bandCount N 1)
      (185.07293 * H N + 3.169811 * Ux13.spread N -
        14.0377358 * J12a.bandCount N 1 + 10.8679245 * cross N + 10.0754717 * pairs N))

theorem lower_lt (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    lower N < contribution N := by
  have hc := edge_lower hn he hb
  have hs := (Four54.pair hn he hb).2
  refine max_lt (positive hn he hc) (max_lt ?_ (band_lower hn he hs))
  linarith only [shifted_lower N, hs, hc, ordinary_upper hn he, P13.hpos (above hn)]

theorem original (hn : threshold ≤ N) (he : Even N)
    (hc : 8.97863954 * H N < sift N edge) :
    161.6155028 * H N + bonus N + remainder N <
      sumAP N (small N ordinary) (Joint.combined N) := by
  rw [ledger_eq]
  exact add_lt_add_left (positive hn he hc) _

theorem pooled (hn : threshold ≤ N) (he : Even N)
    (hc : 8.97863954 * H N < sift N edge)
    (hr : -67.2695235 * H N ≤ bonus N + remainder N) :
    Joint.Pooled N (23333/10^9) := by
  refine ⟨(small N ordinary).card, ?_⟩
  rw [Joint.full_lower]
  unfold R
  linarith only [original hn he hc, hr, P13.hpos (above hn)]

open Filter

theorem edge_eventually : ∀ᶠ N : ℕ in atTop, Even N →
    8.97863954 * H N < sift N 0.1195 := by
  filter_upwards [Prefix54.eventual, eventually_ge_atTop threshold] with N hb hn he
  exact edge_lower hn he hb

/-- No auxiliary distribution hypothesis remains in the asymptotic estimate. -/
theorem seven_terms : ∀ᶠ N : ℕ in atTop, Even N →
    161.6155028 * H N < contribution N ∧
    lower N + remainder N < sumAP N (small N ordinary) (Joint.combined N) := by
  filter_upwards [Prefix54.eventual, eventually_ge_atTop threshold] with N hb hn he
  rw [ledger_eq]
  exact ⟨lt_of_le_of_lt (le_add_of_nonneg_right (bonus_nonneg N))
    (positive hn he (edge_lower hn he hb)), add_lt_add_left (lower_lt hn he hb) _⟩

theorem eventual_pooled : ∀ᶠ N : ℕ in atTop, Even N →
    -67.2695235 * H N ≤ bonus N + remainder N → Joint.Pooled N (23333/10^9) := by
  filter_upwards [edge_eventually, eventually_ge_atTop threshold] with N hc hn he
  exact pooled hn he (hc he)

theorem eventual_count : ∀ᶠ N : ℕ in atTop, Even N →
    Sharp54.bill N + 0.000062 * H N ≤ lower N + remainder N →
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  filter_upwards [seven_terms, eventually_ge_atTop threshold] with N h hn he hr
  unfold Sharp54.bill at hr
  exact lt_of_lt_of_le (by linarith only [hr,(h he).2,P13.hpos (above hn)])
    (Sharp54.account hn)

end Article169.BL13
