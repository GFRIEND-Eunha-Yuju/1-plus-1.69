import Route53.Ideal53
import Route53.S14
import Route52.J12a
import Route52.J02a

/-! Signed mass from the singleton and diagonal in the first band.
All other marked rows keep their exact signs and amplitudes. -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000
open scoped Classical
namespace Article169.T13
open Finset Real Tables Sift Book52 V20 Thin

variable {N p q : ℕ}

/-- Number of distinct prime factors with label zero. -/
def hits (N p : ℕ) := (marks N (N-p)).count 0

def firstMoment (N : ℕ) : ℝ := ∑ p ∈ survivors N, (hits N p : ℝ)
def secondMoment (N : ℕ) : ℝ := ∑ p ∈ survivors N, ((hits N p).choose 2 : ℝ)

theorem first_eq (N : ℕ) :
    firstMoment N = ∑ q ∈ J12a.band N 0, S14.count N q := by
  have h (p : ℕ) (hp : p ∈ survivors N) :
      (hits N p : ℝ) = ∑ q ∈ J12a.band N 0, if q ∣ N-p then (1:ℝ) else 0 := by
    obtain ⟨ha,hb⟩ := mem_filter.mp hp
    rw [hits, Q04.count_marks, J12a.band_hits (by decide) ha hb, sum_boole]
  rw [firstMoment, sum_congr rfl h, sum_comm]
  exact sum_congr rfl fun _ _ => by rw [sum_boole, S14.count]

private theorem late (hq : q ∈ J12a.band N 0) : q ∈ latePrimes N :=
  (mem_filter.mp (mem_filter.mp hq).1).1

/-- The reciprocal mass is restricted to the actual first band. -/
theorem band_mass (hn : threshold ≤ N) :
    (∑ q ∈ J12a.band N 0, 1 / ((q:ℝ)-1)) < 0.18769 := by
  have he : (0.105:ℝ) < 0.0870322 * exp 0.18769 := by
    refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left
      (sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 0.18769) 9) (by norm_num))
    norm_num [sum_range_succ, Nat.factorial]
  refine lt_of_le_of_lt ?_ (G10.prefix_lt hn (by norm_num [ordinary]) he)
  refine sum_le_sum_of_subset_of_nonneg ?_ ?_
  · intro q hq
    have hq' := late hq
    have hpr := (F18.mem_late.mp hq').1
    have hl := (Q01.level_zero_iff N q).mp (mem_filter.mp hq).2
    have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
    refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_range.mpr ?_,hpr⟩,(mem_sdiff.mp hq').2⟩
    rw [Cut.z, Nat.lt_ceil, ← log_lt_log_iff (by exact_mod_cast hpr.pos : (0:ℝ) < q)
      (rpow_pos_of_pos (zero_lt_one.trans hN) _), log_rpow (zero_lt_one.trans hN),
      ← div_lt_iff₀ (log_pos hN)]
    linarith only [hl]
  · intro q hq _
    exact div_nonneg zero_le_one (sub_nonneg.mpr (by
      exact_mod_cast (mem_filter.mp (mem_sdiff.mp hq).1).2.one_le))

/-- A uniform first moment for the actual sifted prime pool. -/
theorem first_upper (hn : threshold ≤ N) (he : Even N) :
    firstMoment N < 18.7652462 * H N := by
  have hh := P13.hpos (above hn)
  rw [first_eq]
  calc
    _ ≤ (∑ q ∈ J12a.band N 0, 1 / ((q:ℝ)-1)) * (99.98 * H N) := by
      rw [sum_mul]
      refine sum_le_sum fun q hq => (S14.row_upper hn he (late hq)).trans_eq ?_
      rw [(mem_filter.mp hq).2, S14.price, ite_eq_left (by decide : 0 < 1)]
      ring
    _ < _ := by linarith only [mul_lt_mul_of_pos_right (band_mass hn) hh]

abbrev selected (r : Row) : Prop := r.key = [0] ∨ r.key = [0,0]

def rows0 := marked.filter fun r => decide (selected r)
def other := marked.filter fun r => decide (¬ selected r)

private def single : Row := ⟨[0], -1, 95094340, -169552306083358870, -169552306083358870⟩
private def double : Row := ⟨[0,0], 1, 63396226, 15840645307685800, 15840645307685800⟩

private theorem selected_eq : rows0 = [single, double] := by rfl

theorem other_length : other.length = 187 := by decide +kernel

private theorem obs_eq (N : ℕ) (r : Row) :
    obs N r = ∑ p ∈ survivors N, weight N r p := by
  rw [obs, expand _ _ _ (is_prime N ordinary), survivors, sum_filter]
  refine sum_congr rfl fun p hp => ?_
  have h : rough N (N-p) ↔ ∀ q ∈ small N ordinary, ¬q ∣ N-p := root_iff hp ordinary
  simp only [indicator, ← h, ite_mul, one_mul, zero_mul]

/-- Exact marked contribution before adding either rough count. -/
theorem selected_total (N : ℕ) :
    total (obs N) rows0 / 10^7 =
      -9.509434 * firstMoment N + 6.3396226 * secondMoment N := by
  have hs : obs N single = -firstMoment N := by
    rw [obs_eq, firstMoment, ← sum_neg_distrib]
    refine sum_congr rfl fun p _ => ?_
    simp [weight, incidence, single, Q04.count_queries_singleton _ 0 (by decide), hits]
  have hd : obs N double = secondMoment N := by
    rw [obs_eq, secondMoment]
    refine sum_congr rfl fun p _ => ?_
    rw [weight, J02a.incidence_diag _ 0 (by decide) double rfl]
    simp [double, hits]
  rw [selected_eq, Book52.total]
  simp only [List.map_cons, List.sum_cons, List.map_nil, List.sum_nil, hs, hd]
  norm_num [single, double]
  ring

/-- Ordinary root share and its two signed marked rows, in weight units. -/
def block (N : ℕ) := 12.6792453 * sift N ordinary + total (obs N) rows0 / 10^7

theorem ledger_eq (N : ℕ) :
    sumAP N (small N ordinary) (Joint.combined N) =
      block N + 5.3207547 * sift N shifted + total (obs N) other / 10^7 := by
  rw [Book52.ledger, block]
  have hs : total (obs N) marked = total (obs N) rows0 + total (obs N) other := by
    unfold Book52.total rows0 other
    rw [← List.sum_map_filter_add_sum_map_filter_not selected
      (fun r => (r.amp:ℝ) * obs N r) marked]
  rw [hs]
  ring

private theorem binomial (n : ℕ) : n ≤ n.choose 2 + 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
    omega

/-- Double marks cover every occurrence after the first. -/
theorem moment_lower (N : ℕ) :
    firstMoment N ≤ secondMoment N + (survivors N).card := by
  have h := sum_le_sum (s := survivors N) (fun p _ =>
    (show (hits N p : ℝ) ≤ ((hits N p).choose 2 : ℝ) + 1 by
      exact_mod_cast binomial (hits N p)))
  simpa only [firstMoment, secondMoment, sum_add_distrib, sum_const, nsmul_eq_mul, mul_one] using h

/-- No loss is needed for survivors without a zero label. -/
theorem moment_refined (N : ℕ) :
    firstMoment N ≤ secondMoment N + (sift N ordinary - sift N shifted) := by
  rw [sift, sift, J13a.loss_card, firstMoment, secondMoment, ← sum_boole,
    ← sum_add_distrib]
  refine sum_le_sum fun p _ => ?_
  by_cases h : 0 ∈ marks N (N-p)
  · rw [ite_eq_left h]
    exact_mod_cast binomial (hits N p)
  · simp [h, hits, List.count_eq_zero.mpr h]

/-- A lower bound for the selected signed rows with the ordinary root share.
The first two nonzero multiplicities attain the affine bound. -/
theorem block_lower (hn : threshold ≤ N) (he : Even N) :
    6.3396227 * sift N ordinary + 6.3396226 * sift N shifted -
      59.48229133 * H N < block N := by
  rw [block, selected_total]
  linarith only [moment_refined N, first_upper hn he, P13.hpos (above hn)]

theorem block_positive (hn : threshold ≤ N) (he : Even N) (hb : I19.BVSlice N) :
    2.2739959 * H N + 6.3396226 * sift N shifted < block N := by
  have hr : 9.74131903 * H N < sift N ordinary := J11a.rough_lower hn he hb
  rw [block, selected_total]
  linarith only [hr, moment_refined N, first_upper hn he, P13.hpos (above hn)]

/-- Signed estimate with all other rows retained exactly. -/
theorem signed_lower (hn : threshold ≤ N) (he : Even N) (hb : I19.BVSlice N) :
    2.2739959 * H N + 11.6603773 * sift N shifted + total (obs N) other / 10^7 <
      sumAP N (small N ordinary) (Joint.combined N) := by
  rw [ledger_eq]
  linarith only [block_positive hn he hb]

open Filter

theorem eventual_signed : ∀ᶠ N : ℕ in atTop, Even N →
    2.2739959 * H N + 11.6603773 * sift N shifted + total (obs N) other / 10^7 <
      sumAP N (small N ordinary) (Joint.combined N) := by
  filter_upwards [J11a.bv_eventually, eventually_ge_atTop threshold] with N hb hn he
  exact signed_lower hn he hb

theorem eventual_positive : ∀ᶠ N : ℕ in atTop, Even N →
    2.2739959 * H N < block N := by
  filter_upwards [J11a.bv_eventually, eventually_ge_atTop threshold] with N hb hn he
  have hs : 0 ≤ sift N shifted := by
    rw [sift, expand _ _ _ (is_prime N shifted)]
    refine sum_nonneg fun _ _ => ?_
    unfold indicator
    split <;> simp
  exact lt_of_le_of_lt (le_add_of_nonneg_right (by positivity)) (block_positive hn he hb)

/-- The pool with at most one zero label already has positive normalized size. -/
theorem eventual_sparse : ∀ᶠ N : ℕ in atTop, Even N →
    0.35869593 * H N < (((survivors N).filter fun p => hits N p ≤ 1).card : ℝ) := by
  filter_upwards [J11a.survivors_eventually, eventually_ge_atTop threshold] with N h hn he
  have hc : 2 * ((survivors N).card : ℝ) ≤ firstMoment N +
      2 * (((survivors N).filter fun p => hits N p ≤ 1).card : ℝ) := by
    rw [← sum_boole, mul_sum, firstMoment, ← sum_add_distrib]
    have hu : 2 * ((survivors N).card : ℝ) = ∑ _p ∈ survivors N, (2:ℝ) := by
      rw [sum_const, nsmul_eq_mul, mul_comm]
    rw [hu]
    refine sum_le_sum fun p _ => ?_
    split
    · linarith only [Nat.cast_nonneg (α := ℝ) (hits N p)]
    · rename_i h'
      rw [mul_zero, add_zero]
      exact_mod_cast (by omega : 2 ≤ hits N p)
  linarith only [hc, first_upper hn he, h he]

end Article169.T13
