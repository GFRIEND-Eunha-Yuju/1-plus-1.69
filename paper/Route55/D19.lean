import Route55.Duo55
import Route55.Charge55
import Route55.L07
import Route55.L09
import Route55.L18
import Route55.L19

/-! Upper sieve costs of the sixteen singleton bands at the available prime level. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 24576
set_option maxHeartbeats 4000000
open scoped Classical
namespace Article169.BD19
open Finset Real Tables Sift GoldbachBelowTwo.Sieve
attribute [local irreducible] Mertens52.eps

variable {N q i : ℕ} {s : ℝ}

/-- Four positive logarithm terms in the first recursion. -/
private def recCost (a : ℚ) : ℚ :=
  let x := (a-3)/(a+1)
  3.563/a * (1 + 0.75*(a-3) - 1.462 * (2*(x + x^3/3 + x^5/5 + x^7/7)))

private theorem recursion (a : ℚ) (ha : 3 ≤ a) (hb : a ≤ 5) (hs : (a:ℝ) ≤ s) :
    buchstabF cBuchstab s ≤ (recCost a : ℝ) := by
  have h3 : (3 : ℝ) ≤ a := by exact_mod_cast ha
  have h5 : (a : ℝ) ≤ 5 := by exact_mod_cast hb
  let x : ℝ := (a-3 : ℝ)/(a+1)
  have hd : 0 < (a:ℝ)+1 := by linarith
  have hx : 0 ≤ x := div_nonneg (sub_nonneg.mpr h3) hd.le
  have hx' : x < 1 := (div_lt_one hd).mpr (by linarith)
  have he : (1+x)/(1-x) = ((a:ℝ)-1)/2 := by
    rw [div_eq_iff (by linarith : 1-x ≠ 0)]
    unfold x
    field_simp
    ring
  have hl := Real.sum_range_le_log_div hx hx' 4
  rw [he] at hl
  norm_num [sum_range_succ] at hl
  refine (BL19.F_le_recursion h3 h5 hs).trans ?_
  unfold recCost
  push_cast
  have ha0 : (0 : ℝ) < a := by linarith
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  unfold x at hl
  linarith only [hl]

theorem F_le_108 (hs : 3.45 ≤ s) : buchstabF cBuchstab s ≤ 1.08 := by
  refine (recursion (345/100) (by norm_num) (by norm_num) (by push_cast; linarith)).trans ?_
  norm_num [recCost]

theorem F_le_107 (hs : 3.5 ≤ s) : buchstabF cBuchstab s ≤ 1.07 := by
  refine (recursion (7/2) (by norm_num) (by norm_num) (by push_cast; linarith)).trans ?_
  norm_num [recCost]

/-- Constants include the finite sieve error. -/
def cap (i : ℕ) : ℚ :=
  (([1008741,1029101,1029101,1029101,1029101,1037390,1052120,1067690,
    1072500,1078260,1120550,1152340,1198910,1270120,1307610,1509730] :
    List ℕ).getD i 0 : ℚ) / 10^6

/-- The first five bands can reuse the two multipanel estimates. -/
def anchor (i : ℕ) : ℚ :=
  if i = 0 then 4.48 else if i < 5 then 3.9
  else (0.499899 - edges.getD (i+1) 0) * 1149 / 100

private def testCost (i : ℕ) : ℚ :=
  if i = 0 then 1.00874 else if i < 5 then 1.0291
  else if 3 ≤ anchor i then recCost (anchor i) else 3.563 / anchor i

private theorem certificate : ∀ i ∈ range 16,
    0 < anchor i ∧ anchor i ≤ 5 ∧
    anchor i * (100/1149) ≤ 0.499899 - edges.getD (i+1) 0 ∧
    testCost i + 1/10^6 ≤ cap i ∧ 0 ≤ cap i := by decide +kernel

private theorem F_table (hi : i < 16) :
    buchstabF cBuchstab (anchor i) ≤ (testCost i : ℝ) := by
  obtain ⟨ha,hb,_⟩ := certificate i (mem_range.mpr hi)
  unfold testCost
  split
  · rename_i h
    simpa [anchor,h] using BL07.F_448
  · rename_i h
    split
    · rename_i h'
      simpa [anchor,h,h'] using BL07.F_39
    · split
      · exact recursion _ (by assumption) hb le_rfl
      · push_cast
        exact BL19.F_le_reciprocal (by exact_mod_cast ha)
          (by exact_mod_cast (le_of_not_ge (by assumption : ¬ 3 ≤ anchor i))) le_rfl

/-- The cap holds for every level at least as large as the endpoint level. -/
theorem factor_of_edge (hn : threshold ≤ N) (hi : i < 16) {D : ℝ}
    (hd : (N : ℝ) ^ (0.499899 - Range52.edge (i+1)) ≤ D) :
    Kernel53.factor true N ordinary D ≤ (cap i : ℝ) := by
  obtain ⟨ha,_,hs,hc,_⟩ := certificate i (mem_range.mpr hi)
  have hs' := (Rat.cast_le (K := ℝ)).mpr hs
  have hc' := (Rat.cast_le (K := ℝ)).mpr hc
  push_cast at hs' hc'
  refine (BL07.ordinary_le hn hd (by exact_mod_cast ha) ?_ (F_table hi)).trans hc'
  simpa [ordinary, Range52.edge] using hs'

/-- Each strict prime endpoint supplies the needed lower bound for the actual level. -/
theorem factor_band (hn : threshold ≤ N) (hi : i < 16) (hq : q ∈ J12a.band N i) :
    Kernel53.factor true N ordinary (BL18.radius N q) ≤ (cap i : ℝ) := by
  obtain ⟨hu, hp⟩ := mem_filter.mp (mem_sdiff.mp (BL09.band_subset hn hi hq)).1
  have hq' : (q : ℝ) < (N : ℝ) ^ Range52.edge (i+1) := Nat.lt_ceil.mp (mem_range.mp hu)
  have hN : (0 : ℝ) < N := by exact_mod_cast (show 0 < N from lt_trans zero_lt_one (above hn))
  apply factor_of_edge hn hi
  rw [rpow_sub hN, BL18.radius]
  exact div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast hp.pos) hq'.le

theorem admissible (hn : threshold ≤ N) : Prime55.admissible N (BL18.radius N) := by
  intro q hq
  apply BL18.fits_radius hn (Prime55.facts hn hq).1.pos
  unfold V04.size ordinary
  linarith only [(I17.late_range hn (mem_filter.mp hq).1).2]

/-- The actual upper sieve multiplier on each prime, without the density. -/
def multiplier (N q : ℕ) : ℝ := Kernel53.factor true N ordinary (BL18.radius N q)

def rate (i : ℕ) : ℝ := (Duo55.fee i : ℝ) / 10^7

theorem rate_nonneg (i : ℕ) : 0 ≤ rate i := by
  unfold rate Duo55.fee
  positivity

/-- A band estimate usable with any nonnegative schedule of singleton fees. -/
theorem band_mass (hn : threshold ≤ N) (hi : i < 16) :
    (∑ q ∈ J12a.band N i, multiplier N q / ((q:ℝ)-1)) ≤
      (cap i : ℝ) * (BL09.width i : ℝ) := by
  have hc : (0:ℝ) ≤ cap i := by
    exact_mod_cast (certificate i (mem_range.mpr hi)).2.2.2.2
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (BL09.band_numeric hn hi) hc)
  rw [mul_sum]
  refine sum_le_sum fun q hq => ?_
  have hp := (Prime55.facts hn (mem_filter.mp hq).1).1
  rw [mul_one_div]
  exact div_le_div_of_nonneg_right (factor_band hn hi hq)
    (sub_nonneg.mpr (by exact_mod_cast hp.one_le))

/-- The entire numerical charge is checked in rational arithmetic. -/
theorem lookup_sum :
    (∑ i ∈ range 16, rate i * ((cap i : ℝ) * (BL09.width i : ℝ))) ≤ 13.89718 := by
  have h : (∑ i ∈ range 16, (Duo55.fee i : ℚ) / 10^7 * (cap i * BL09.width i)) ≤
      1389718 / 100000 := by decide +kernel
  have h' := (Rat.cast_le (K := ℝ)).mpr h
  push_cast at h'
  exact h'.trans (by norm_num)

theorem integrated (hn : threshold ≤ N) :
    (∑ i ∈ range 16, rate i *
      ∑ q ∈ J12a.band N i, multiplier N q / ((q:ℝ)-1)) ≤ 13.89718 := by
  refine le_trans (sum_le_sum fun i hi => ?_) lookup_sum
  exact mul_le_mul_of_nonneg_left (band_mass hn (mem_range.mp hi)) (rate_nonneg i)

private theorem level_lt (hn : threshold ≤ N) (hq : q ∈ G19.late N) : level N q < 16 :=
  (F18.low_iff (above hn) (Prime55.facts hn hq).1).mpr
    (F18.mem_late.mp (mem_filter.mp hq).1).2.2

private theorem by_level (hn : threshold ≤ N) (f : ℕ → ℝ) :
    (∑ i ∈ range 16, rate i * ∑ q ∈ J12a.band N i, f q) =
      ∑ q ∈ G19.late N, rate (level N q) * f q := by
  simp only [J12a.band, sum_filter, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun q hq => by simp [level_lt hn hq]

theorem prime_mass (hn : threshold ≤ N) :
    (∑ q ∈ G19.late N, rate (level N q) * (multiplier N q / ((q:ℝ)-1))) ≤ 13.89718 :=
  (by_level hn (fun q => multiplier N q / ((q:ℝ)-1))).symm.le.trans (integrated hn)

/-- The density factor is common to all sixteen levels. -/
theorem main_upper (hn : threshold ≤ N) (he : Even N) :
    (∑ q ∈ G19.late N, rate (level N q) *
      (Charge55.scalar N (BL18.radius N q) / ((q:ℝ)-1))) ≤
      13.89718 * (T09.X N * Q11.density (small N ordinary)) := by
  have hm := mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (prime_mass hn) hm)
  rw [sum_mul]
  refine sum_le_sum fun q _ => le_of_eq ?_
  unfold Charge55.scalar multiplier
  ring

private theorem rate_upper (hi : i < 16) : rate i ≤ 14.8301887 := by
  have h : ∀ j ∈ range 16, Duo55.fee j ≤ 148301887 := by decide +kernel
  have h' : (Duo55.fee i : ℝ) ≤ 148301887 := by exact_mod_cast h i (mem_range.mpr hi)
  unfold rate
  linarith only [h']

private theorem bandCount_eq (N i : ℕ) :
    J12a.bandCount N i = ∑ q ∈ J12a.band N i, S14.count N q := by
  refine sum_congr rfl fun q _ => ?_
  rw [F11.siftedAP, expand _ _ _ (is_prime N ordinary), S14.count, ← sum_boole,
    V20.survivors, sum_filter]
  refine sum_congr rfl fun p hp => ?_
  have h : rough N (N-p) ↔ ∀ t ∈ small N ordinary, ¬ t ∣ N-p := Sift.root_iff hp ordinary
  simp only [Sift.indicator, ← h, ite_mul, one_mul, zero_mul]

/-- The actual singleton loss uses just one progression error budget. -/
theorem singles_upper (hn : threshold ≤ N) (he : Even N) :
    Duo55.singles N ≤ 13.89718 * (T09.X N * Q11.density (small N ordinary)) +
      44.4905661 * Charge55.totalErr N := by
  simp only [Duo55.singles, bandCount_eq]
  change (∑ i ∈ range 16, rate i * ∑ q ∈ J12a.band N i, S14.count N q) ≤ _
  rw [by_level hn (S14.count N)]
  have herr : (∑ q ∈ G19.late N, rate (level N q) * Charge55.excess N (BL18.radius N) q) ≤
      44.4905661 * Charge55.totalErr N := by
    have h := mul_le_mul_of_nonneg_left (Charge55.error hn he (admissible hn))
      (by norm_num : (0:ℝ) ≤ 14.8301887)
    rw [mul_sum] at h
    refine le_trans (sum_le_sum fun q hq => ?_) (h.trans_eq (by ring))
    exact mul_le_mul_of_nonneg_right (rate_upper (level_lt hn hq)) (abs_nonneg _)
  refine le_trans ?_ (add_le_add (main_upper hn he) herr)
  rw [← sum_add_distrib]
  refine sum_le_sum fun q hq => ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (Charge55.pointwise hn he hq _) (rate_nonneg _)

end Article169.BD19
