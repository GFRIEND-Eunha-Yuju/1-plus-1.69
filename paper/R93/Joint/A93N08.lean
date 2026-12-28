import Pooled92
import R64A08

/-! R93/08. Tighten the density of the original joint sieve, then keep
the excess payment on rejected pairs in both wave inequalities.
The finite product comparison follows Route56.E13 and R64A08 with
a longer symbolic prefix and a smaller tilt. The switch is A90N09.Joint.Flex
with the sharper density inserted before estimating the exceptional term. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 7500000
open scoped Classical
namespace Article169.A93N08
open Finset Real Filter Sift U15 GoldbachBelowTwo.Sieve
  GoldbachBelowTwo.Sieve.Linear GoldbachBelowTwo.Lower170
  GoldbachBelowTwo.Lower170.Wire
open ArithmeticFunction hiding log id
open private Article169.BL02.gamma_le Article169.BL02.tilt Article169.BL02.prod_pos'
  Article169.BL02.mass_bound Article169.BL02.shifted_product Article169.BL02.prodM
  Article169.BL02.fac from Route55.L02
open private Article169.BL10.odd_spec Article169.BL10.c_nonneg Article169.BL10.c_le
  Article169.BL10.correction_bound Article169.BL10.correction from Route55.L10
open private Article169.BD10.cutoff from Route55.D10
attribute [local irreducible] Mertens52.start Mertens52.eps
variable {N n q : ℕ}

/-- Telescope over all integers beyond the odd prime prefix. -/
private theorem telescoping (s : Finset ℕ) (hs : ∀ n ∈ s, 1000000000000000000000000000000000001 ≤ n) :
    (999999999999999999999999999999999999 : ℝ) / 1000000000000000000000000000000000000 ≤ ∏ n ∈ s, cFactor n := by
  have interval (m : ℕ) (hm : 1000000000000000000000000000000000000 ≤ m) :
      (∏ n ∈ Finset.Icc 1000000000000000000000000000000000001 m, cFactor n) =
        (999999999999999999999999999999999999 : ℝ) / 1000000000000000000000000000000000000 * ((m : ℝ) / (m - 1)) := by
    induction m, hm using Nat.le_induction with
    | base =>
      rw [Finset.Icc_eq_empty_of_lt (show (1000000000000000000000000000000000000 : ℕ) < 1000000000000000000000000000000000001 by decide)]
      norm_num
    | succ m hm ih =>
      have hm' : (1000000000000000000000000000000000000 : ℝ) ≤ m := by exact_mod_cast hm
      have hpos : 0 < (m : ℝ) := by linarith
      have hsub : 0 < (m : ℝ) - 1 := by linarith
      rw [Finset.prod_Icc_succ_top (Nat.succ_le_succ hm), ih, cFactor,
        Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
      field_simp
      ring
  let m := 1000000000000000000000000000000000000 + s.sup id
  have hm : 1000000000000000000000000000000000000 ≤ m := Nat.le_add_right _ _
  have hsub : s ⊆ Finset.Icc 1000000000000000000000000000000000001 m := by
    intro n hn
    have hn' : n ≤ s.sup id := Finset.le_sup (f := id) hn
    exact Finset.mem_Icc.mpr ⟨hs n hn, hn'.trans (Nat.le_add_left _ _)⟩
  calc
    (999999999999999999999999999999999999 : ℝ) / 1000000000000000000000000000000000000 ≤ ∏ n ∈ Finset.Icc 1000000000000000000000000000000000001 m, cFactor n := by
      rw [interval m hm]
      have hm' : (1000000000000000000000000000000000000 : ℝ) ≤ m := by exact_mod_cast hm
      exact le_mul_of_one_le_right (by norm_num)
        ((one_le_div (by linarith : 0 < (m : ℝ) - 1)).mpr (by linarith))
    _ ≤ ∏ n ∈ s, cFactor n := by
      apply Finset.prod_le_prod_of_subset_of_le_one₀ hsub
      · intro n hn
        have hn' : (1000000000000000000000000000000000001 : ℝ) ≤ n := by exact_mod_cast (Finset.mem_Icc.mp hn).1
        have hsq : (1 : ℝ) ≤ ((n : ℝ) - 1) ^ 2 := one_le_pow₀ (by linarith)
        exact sub_nonneg.mpr ((div_le_one (by linarith)).mpr hsq)
      · intro n _ _
        exact sub_le_self _ (div_nonneg zero_le_one (sq_nonneg _))

private def front := (range 1000000000000000000000000000000000001).filter (fun p : ℕ => p.Prime ∧ 2 < p)

private theorem front_mem (p : ℕ) :
    p ∈ front ↔ p ≤ 1000000000000000000000000000000000000 ∧ p.Prime ∧ 2 < p := by
  rw [front,mem_filter,mem_range,Nat.lt_succ_iff]

attribute [local irreducible] front

/-- Keep the very same finite product on both sides until the last step. -/
private theorem relative :
    (999999999999999999999999999999999999 : ℝ) / 1000000000000000000000000000000000000 * (∏ p ∈ front, cFactor p) ≤ C2 := by
  refine ge_of_tendsto P13.product_converges.hasProd (Filter.Eventually.of_forall ?_)
  intro s
  let u := s.image (fun p : OddPrime => p.val)
  have e : (∏ p ∈ u, cFactor p) = ∏ p ∈ s, cFactor p.val := by
    unfold u
    rw [prod_image]
    exact fun _ _ _ _ h => Subtype.ext h
  have hs : ∀ p ∈ u, p.Prime ∧ 2 < p := by
    intro p hp
    obtain ⟨q,_,rfl⟩ := mem_image.mp hp
    exact q.property
  have hi := telescoping (u.filter fun p => 1000000000000000000000000000000000000 < p)
    (fun _ h => (mem_filter.mp h).2)
  have lo : (∏ p ∈ front, cFactor p) ≤ ∏ p ∈ u with ¬1000000000000000000000000000000000000 < p, cFactor p := by
    apply prod_le_prod_of_subset_of_le_one₀
    · intro p h
      obtain ⟨hp,hl⟩ := mem_filter.mp h
      exact (front_mem p).mpr ⟨le_of_not_gt hl,hs p hp⟩
    · intro p hp
      have h : (2:ℝ) < p := by exact_mod_cast ((front_mem p).mp hp).2.2
      have hsq : (1:ℝ) ≤ ((p:ℝ)-1)^2 := one_le_pow₀ (by linarith)
      exact sub_nonneg.mpr ((div_le_one (by linarith)).mpr hsq)
    · exact fun _ _ _ => sub_le_self _ (div_nonneg zero_le_one (sq_nonneg _))
  rw [← e, ← prod_filter_mul_prod_filter_not u (fun p => 1000000000000000000000000000000000000 < p)]
  exact mul_le_mul hi lo (le_trans (by norm_num) (G13.finite_lower front
    (fun p h => ((front_mem p).mp h).2))) ((by norm_num : (0:ℝ) ≤ 999999999999999999999999999999999999/1000000000000000000000000000000000000).trans hi)

/-- Use the tilt at a much smaller shift, retaining exp γ on the left.
The proof uses the shifted product of BL02 without evaluating γ. -/
private theorem paired_mertens (hn : 1 ≤ n) (hl : 10^80 ≤ log n) :
    cBuchstab * log n ≤ 2.000000000000000000000000000000000001 * ∏ p ∈ primes n, X02.factor p := by
  let a : ℝ := 1 / 10^40
  have ha : 0 < a := by unfold a; norm_num
  have hp := Article169.BL02.prod_pos' ha.le n
  have hm := Article169.BL02.prod_pos' (le_refl (0:ℝ)) n
  have hL : 0 < log n := by linarith only [hl]
  have hscale := mul_le_mul_of_nonneg_left (Article169.BL02.mass_bound n) ha.le
  have hlog := log_le_log (mul_pos ha hL) hscale
  have hg := Article169.BL02.gamma_le ((mul_pos ha hL).trans_le hscale)
  have h : eulerMascheroniConstant + (-11*a) + log (a * log n) +
      log (Article169.BL02.prodM 0 n) ≤ log (Article169.BL02.prodM a n) := by
    linear_combination hlog + hg + Article169.BL02.tilt ha n
  rw [← exp_le_exp, exp_add, exp_add, exp_add, exp_log (mul_pos ha hL),
    exp_log hm, exp_log hp] at h
  have ht : (n:ℝ)^(-a) ≤ 1 / 10^40 := by
    rw [rpow_def_of_pos (by exact_mod_cast (show 0 < n from hn)), mul_neg, exp_neg]
    have hu : 10^40 ≤ log n * a := by unfold a; linarith only [hl]
    rw [← one_div]
    exact one_div_le_one_div_of_le (by positivity)
      (hu.trans ((le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _)))
  have hlo := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (add_one_le_exp (-11*a)) (exp_pos eulerMascheroniConstant).le)
      (mul_pos ha hL).le) hm.le).trans h
  have hhi := (mul_le_mul_of_nonneg_right (sub_le_sub_left ht 1) hp.le).trans
    (Article169.BL02.shifted_product ha hn)
  have hu := (mul_le_mul_of_nonneg_left hlo (by norm_num : (0:ℝ) ≤ 1 - 1/10^40)).trans hhi
  have heq : Article169.BL02.prodM 0 n = (∏ p ∈ primes n, X02.factor p)⁻¹ := by
    rw [Article169.BL02.prodM, ← prod_inv_distrib]
    refine prod_congr rfl fun p _ => ?_
    rw [Article169.BL02.fac, sub_zero, rpow_neg_one, X02.factor, inv_inv]
  have hprod : 0 < ∏ p ∈ primes n, X02.factor p :=
    prod_pos fun _ h => zero_lt_one.trans_le (X02.factor_ge (mem_filter.mp h).2)
  suffices cBuchstab * log n * Article169.BL02.prodM 0 n ≤ 2.000000000000000000000000000000000001 by
    rwa [heq, ← div_eq_mul_inv, div_le_iff₀ hprod] at this
  unfold a at hu
  unfold cBuchstab
  linarith only [hu]

private theorem paired_euler (hn : 0 < N) (he : Even N) (hq : 10^36 ≤ q) :
    0.999999999999999999999999999999999999 * (Q11.density (q.primesLE.filter fun p => ¬p ∣ N) *
      (∏ p ∈ q.primesLE, X02.factor p)) ≤ 2 * CN N := by
  have sub : front ⊆ q.primesLE.erase 2 := by
    intro p hp
    obtain ⟨hl,hpr,ho⟩ := (front_mem p).mp hp
    exact mem_erase.mpr ⟨ho.ne', Nat.mem_primesLE.mpr ⟨hl.trans hq,hpr⟩⟩
  have ht : 0.999999999999999999999999999999999999 * (∏ p ∈ q.primesLE.erase 2, cFactor p) ≤ C2 := by
    refine le_trans (mul_le_mul_of_nonneg_left
      (prod_le_prod_of_subset_of_le_one₀ (f:=cFactor) sub
        (fun _ hp => Article169.BL10.c_nonneg (Article169.BL10.odd_spec hp))
        (fun p _ _ => Article169.BL10.c_le p)) (by norm_num)) ?_
    convert relative using 2
    norm_num
  rw [BL10.euler_identity he (le_trans (by decide) hq), mul_left_comm,
      ← mul_assoc (0.999999999999999999999999999999999999:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine mul_le_mul ht (Article169.BL10.correction_bound hn q) ?_
    (le_trans (by norm_num) P13.c2.le)
  refine prod_nonneg fun p hp => ?_
  have h : (2:ℝ) < p := by exact_mod_cast Article169.BL10.odd_spec (mem_filter.mp hp).1
  exact div_nonneg (by linarith) (by linarith)

theorem paired_density (hn : threshold ≤ N) (he : Even N) :
    Q11.density (small N 0.16666666666666666666) * (cBuchstab * 0.16666666666666666666) * log N ≤
      4.000000000000000000000000000000000007 * CN N := by
  have hn' : 0 < N := zero_lt_one.trans (above hn)
  have hN : (0:ℝ) < N := by exact_mod_cast hn'
  let n := Cut.z N 0.16666666666666666666
  have hz : 0.16666666666666666666 * log N ≤ log n := by
    rw [← log_rpow hN]
    exact log_le_log (rpow_pos_of_pos hN _) (Nat.le_ceil _)
  have hl : 10^80 ≤ log n := by linarith only [hz,K15.huge hn]
  have hbig : (1000000000000000000000000000000000001:ℝ) ≤ n := by
    linarith only [hl,log_le_self (Nat.cast_nonneg n)]
  have hq : 1000000000000000000000000000000000001 ≤ n := by exact_mod_cast hbig
  have heul := paired_euler hn' he (q:=n-1) (by omega)
  rw [← Nat.primesBelow_eq_primesLE_sub_one] at heul
  change 0.999999999999999999999999999999999999 * (Q11.density ((primes n).filter fun p => ¬p ∣ N) *
    (∏ p ∈ primes n, X02.factor p)) ≤ 2 * CN N at heul
  have hm := (mul_le_mul_of_nonneg_left hz cBuchstab_pos.le).trans
    (paired_mertens (by omega) hl)
  have h := mul_le_mul_of_nonneg_left hm (positive_density he 0.16666666666666666666).le
  rw [Article169.BD10.cutoff hn (by norm_num : (0.16666666666666666666:ℝ) ≤ 1)] at h ⊢
  unfold n at heul h
  linarith only [h,heul,Sector.cn N]


open A90N09 (edge units)
open A90N09.Coupled (band pairWave)
open A90N09.Joint (radius weight payment cutPrimes moduli level_eq mass_eq)
open A90N09.Joint.Flex (collect exceptional_cost distribution Compatible)
open B90N09 (box rough mass rank)
open Product86 (exceptionSet)

theorem factor_le (hn : threshold ≤ N) :
    Kernel53.factor true N 0.16666666666666666666 (radius N) ≤ cBuchstab / 3 + 1 / 10^36 := by
  have hp := zero_lt_one.trans (show (1:ℝ) < N by exact_mod_cast (show 1 < N from above hn))
  have hl := log_pos (show (1:ℝ) < N by exact_mod_cast (show 1 < N from above hn))
  have hs : log (Kernel53.level N 0.16666666666666666666 (radius N)) / log (Core53.z N 0.16666666666666666666) = 3 := by
    rw [level_eq hn, radius, Core53.z, log_rpow hp, log_rpow hp, mul_div_mul_right _ _ hl.ne']
    norm_num
  simp only [Kernel53.factor,ite_true,hs]
  rw [buchstabF_on_zero_three _ (by norm_num) (by norm_num), S12.preGen_error]
  have heps := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 10^36)
    (pow_le_pow_right₀ (by norm_num) (by decide : 36 ≤ 9995))
  exact add_le_add le_rfl heps

theorem density_bound (hn : threshold ≤ N) (he : Even N) :
    A90N09.Joint.mass N ≤ 8.00000000000000000032000000000000004 * CN N / log N := by
  rw [mass_eq hn]
  have hl := log_pos (show (1:ℝ) < N by exact_mod_cast (show 1 < N from above hn))
  have hc : (0.01:ℝ) ≤ 0.16666666666666666666 := by norm_num
  have hd := BD10.density_upper hn he hc (by norm_num)
  have hpair := paired_density hn he
  have hp := Sift.positive_density he 0.16666666666666666666
  refine (BL05.upper_density hn he (by norm_num : (0:ℝ) < 0.16666666666666666666) (radius N)).2.trans ?_
  refine (mul_le_mul_of_nonneg_left (factor_le hn) hp.le).trans ?_
  apply (le_div_iff₀ hl).mpr
  linarith only [hpair,hd,Sector.cn N]

#print axioms paired_density
#print axioms density_bound

theorem edge_log : log ((1-edge)/edge) ≤ 0.356677801085671162197797932664172 := by
  unfold edge
  have h := Real.sum_range_sub_log_div_le (x := 1-2*0.411764013840016282372) (by norm_num) 24
  norm_num [sum_range_succ] at h ⊢
  linarith only [(abs_le.mp h).2]

def rate (N : ℕ) :=
  ((8.00000000000000000032000000000000004 + 8.000000000000000015 * (1/10^40)) * CN N / log N)

theorem switched (hn : threshold ≤ N) (he : Even N) :
    (∑ p ∈ box N, payment N (weight N) p) ≤ rate N * (box N).card + H N / 10^241 := by
  let S := A90N09.Coupled.band N
  let B := A90N09.Coupled.band N
  have ha : 0.41175 ≤ edge := by norm_num [edge]
  have hb := A88N05.band_above hn (show 0.166633 ≤ edge by norm_num [edge])
  have hr := (A88N05.band_ready _ hn hb).range
  have hc : Compatible S B N :=
    fun _ h ↦ ⟨fun _ hm ↦ units hn ha hm h,fun _ ht ↦ units hn ha ht h⟩
  unfold rate
  have h : (∑ p ∈ A88N05.region S B N, payment N (weight N) p) ≤
      (∑ q ∈ moduli N, weight N q * A88N05.corrected S B N (exceptionSet N) q) + H N / 10^241 := by
    unfold payment
    rw [sum_comm]
    refine le_trans ?_ (add_le_add le_rfl (distribution S B hn hb hr hc he))
    rw [← sum_add_distrib]
    refine sum_le_sum fun q hq => ?_
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    change ((A88N05.onAP S B N q).card:ℝ) * weight N q ≤ _
    rw [← abs_mul]
    linarith only [le_abs_self (weight N q * (((A88N05.onAP S B N q).card:ℝ) -
      A88N05.corrected S B N (exceptionSet N) q))]
  rw [collect] at h
  refine h.trans (add_le_add ?_ le_rfl)
  rw [add_mul,add_div,add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_right (density_bound hn he) (Nat.cast_nonneg _))
    (exceptional_cost S B hn he)

/-- Keep the surplus on each rejected pair, including multiplicities. -/
theorem unused_le (hn : threshold ≤ N) :
    mass N + B90N03.unused N ≤ ∑ p ∈ box N, payment N (weight N) p := by
  have hp : B90N03.primeMass N ≤ ∑ x ∈ B90N09.good N, payment N (weight N) x :=
    sum_le_sum fun _ hx ↦ A90N09.Joint.Flex.dominates _ _ hn (mem_filter.mp hx).1
  have hs := sum_sdiff (f:=payment N (weight N))
    (show B90N09.good N ⊆ box N from filter_subset _ _)
  change A90N09.refund N edge + _ = _ at hs
  change B90N03.rough N + _ ≤ _
  unfold B90N03.unused
  linarith only [hp,hs,B90N03.rough_eq N]

theorem paid_bound (hn : threshold ≤ N) (he : Even N) :
    (∑ p ∈ box N, payment N (weight N) p) <
      5.70684481737073859539304071532159 * H N := by
  have hp := P13.hpos (above hn)
  have ha : 0.41175 ≤ edge := by norm_num [edge]
  have hr : 0 ≤ rate N := by
    have : 0 ≤ CN N := by linarith only [Sector.cn N]
    unfold rate
    exact div_nonneg (by positivity) (log_natCast_nonneg N)
  have ht := mul_le_mul_of_nonneg_left
    (C89N05.region_card hn ha (by norm_num [edge])) hr
  rw [show rate N * ((2 * log ((1-edge)/edge) + 90 / log N) * ((N:ℝ) / log N)) =
      (8.00000000000000000032000000000000004 + 8.000000000000000015 * (1/10^40)) *
      (2 * log ((1-edge)/edge) + 90 / log N) * H N by unfold rate H; ring] at ht
  have hv : 90 / log N ≤ 90 / 10^40 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (Grid80.tall hn)
  linarith only [switched hn he,ht,hp,mul_le_mul_of_nonneg_right hv hp.le,
    mul_le_mul_of_nonneg_right edge_log hp.le]

theorem mass_bound (hn : threshold ≤ N) (he : Even N) :
    mass N + B90N03.unused N < 5.70684481737073859539304071532159 * H N :=
  (unused_le hn).trans_lt (paid_bound hn he)

#print axioms mass_bound

theorem strict_mass (hn : threshold ≤ N) (he : Even N) :
    mass N < 5.70684481737073859539304071532159 * H N :=
  lt_of_le_of_lt (le_add_of_nonneg_right (B90N03.unused_nn hn)) (mass_bound hn he)

theorem slack_gain (hn : threshold ≤ N) (he : Even N) :
    B90N03.unused N + 1.160695928467841e-17 * H N < B90N09.slack N := by
  unfold B90N09.slack
  linarith only [mass_bound hn he]

#print axioms strict_mass
#print axioms slack_gain

/-- The same clean-row gains can be carried in either frequency. -/
def gains (N : ℕ) :=
  Best92.reserve N + ((B90N16.spare N).card:ℝ) + B90N05.paid N A90N18.Y / 2

def fourth (N : ℕ) :=
  0.42501425786921798501495928467840 * H N + 8 * gains N +
  4 * rank N 5 + B90N03.unused N

def sixth (N : ℕ) :=
  3.49094379548919627521895928467840 * H N + 12 * gains N + B90N03.unused N

theorem waves (hn : threshold ≤ N) (he : Even N) :
    fourth N < pairWave N 4 + 8 * Close86.gap N ∧
    sixth N < pairWave N 6 + 12 * Close86.gap N := by
  have hp : 2 * (B b170 N:ℝ) ≤ B90N09.primeMass N + 5 * (H N / 10^100) :=
    B90N03.prime_floor hn
  have hr := Frontier92.evaluate hn
  unfold Frontier92.obstruction at hr
  unfold fourth sixth gains Close86.gap
  constructor <;> linarith only [hp,hr,Correlation92.sixth_identity hn,
    mass_bound hn he,Margin92.balance hn he,P13.hpos (above hn)]

theorem forced (hn : threshold ≤ N) (he : Even N)
    (hd : (D b170 N:ℝ) ≤ (3439258:ℝ)/10^12 * H N) :
    fourth N < pairWave N 4 ∧ sixth N < pairWave N 6 := by
  have hg : Close86.gap N ≤ 0 := sub_nonpos.mpr hd
  obtain ⟨a,b⟩ := waves hn he
  constructor <;> linarith only [hg,a,b]

theorem point (hn : threshold ≤ N) (he : Even N)
    (hw : pairWave N 4 ≤ fourth N ∨ pairWave N 6 ≤ sixth N) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  apply lt_of_not_ge
  intro hd
  exact hw.elim (forced hn he hd).1.not_ge (forced hn he hd).2.not_ge

#print axioms waves
#print axioms forced
#print axioms point

open C86N05 (rem)

/-- Distinct cut primes dividing the remainder. -/
def factors (N : ℕ) (x : ℕ × ℕ) :=
  (Nat.gcd (rem N x) (∏ p ∈ cutPrimes N, p)).primeFactors

def triples (N : ℕ) := (B90N03.failed N).filter fun x ↦
  ∃ a b c : ℕ, factors N x = {a,b,c} ∧ c < b ∧ b < a ∧ Mertens52.start ≤ c ∧
    (a:ℝ)^3 < radius N ∧ radius N ≤ (a:ℝ)*b*c^3

lemma expanded (hn : threshold ≤ N) {x : ℕ × ℕ} (hx : x ∈ box N)
    (hpre : ∀ p ∈ factors N x, Mertens52.start ≤ p) (hne : (factors N x).Nonempty) :
    payment N (weight N) x =
      ∑ T ∈ (factors N x).powerset with DPlus (radius N) T, (-1:ℝ)^T.card ∧
    rough N x = 0 := by
  let g := Nat.gcd (rem N x) (∏ p ∈ cutPrimes N, p)
  have hP : ∀ p ∈ cutPrimes N, p.Prime := Sift.is_prime N _
  have hz : g ≠ 0 := Nat.gcd_ne_zero_right (Bridge.prodP_ne_zero hP)
  have hs : factors N x ⊆ cutPrimes N := by
    have h := Nat.primeFactors_mono (Nat.gcd_dvd_right (rem N x) (∏ p ∈ cutPrimes N, p))
      (Bridge.prodP_ne_zero hP)
    rw [Nat.primeFactors_prod hP] at h
    exact h
  constructor
  · rw [A90N09.Joint.Flex.payment_eq _ _ hn hx,Bridge.wSum_eq_sum_divisors_gcd hP]
    change (∑ q ∈ g.divisors, riLam
      ((cutPrimes N).filter (· < Mertens52.start))
      ((cutPrimes N).filter (fun p ↦ ¬p < Mertens52.start))
      (DPlus (Kernel53.level N 0.16666666666666666666 (radius N))) q) = _
    have h0 : (cutPrimes N).filter (· < Mertens52.start) ∩ g.primeFactors = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro p hp
      exact (hpre p (mem_inter.mp hp).2).not_gt (mem_filter.mp (mem_inter.mp hp).1).2
    have h1 : (cutPrimes N).filter (fun p ↦ ¬p < Mertens52.start) ∩ g.primeFactors =
        factors N x := inter_eq_right.mpr fun p hp ↦
          mem_filter.mpr ⟨hs hp,(hpre p hp).not_gt⟩
    rw [riLam_divSum (primeSplit_filter hP Mertens52.start) hz,
      sum_powerset_neg_one_real,h0,ite_eq_left rfl,one_mul,h1,level_eq hn]
  · obtain ⟨p,hp⟩ := hne
    unfold rough siftInd
    exact ite_eq_right fun h ↦ h p (hs hp)
      (dvd_trans (Nat.dvd_of_mem_primeFactors hp) (Nat.gcd_dvd_left _ _))


/-- When exactly the triple violates the upper Rosser test, the empty
set, singletons and pairs contribute 1 - 3 + 3 = 1. -/
theorem three_sum {a b c : ℕ} {D : ℝ} (hcb : c < b) (hba : b < a)
    (ha : (a:ℝ)^3 < D) (hd : D ≤ (a:ℝ)*b*c^3) :
    (∑ T ∈ ({a,b,c} : Finset ℕ).powerset with DPlus D T, (-1:ℝ)^T.card) = 1 := by
  have hca := hcb.trans hba
  have h1 : a ∉ ({b,c} : Finset ℕ) := by simp [hba.ne',hca.ne']
  have h2 : b ∉ ({c} : Finset ℕ) := by simp [hcb.ne']
  have h3 : a ∉ ({c} : Finset ℕ) := by simp [hca.ne']
  have h4 : a ∉ ({b} : Finset ℕ) := by simp [hba.ne']
  have hb : (b:ℝ)^3 < D := lt_of_le_of_lt (by gcongr) ha
  have hc : (c:ℝ)^3 < D := lt_of_le_of_lt (by gcongr) hb
  have sp {u v : ℕ} (h : v < u) : descPrimes {u,v} = [u,v] := by
    rw [descPrimes,sort_insert _ (by simpa using h.le) (by simp [h.ne']),sort_singleton]
  have st : descPrimes {a,b,c} = [a,b,c] := by
    have h : ∀ v ∈ ({b,c} : Finset ℕ), a ≥ v := by
      simp only [mem_insert,mem_singleton]
      rintro _ (rfl|rfl) <;> omega
    rw [descPrimes,sort_insert _ h h1]
    exact congrArg (List.cons a) (sp hcb)
  have sm (u : ℕ) : descPrimes {u} = [u] := sort_singleton _ _
  have se : descPrimes ∅ = [] := sort_empty _
  have single (f : Finset ℕ → ℝ) : ∑ T ∈ ({c} : Finset ℕ).powerset, f T = f ∅ + f {c} := by
    simpa using sum_powerset_insert (notMem_empty c) f
  rw [sum_filter,sum_powerset_insert h1,sum_powerset_insert h2,sum_powerset_insert h2]
  simp only [single,insert_empty_eq,DPlus,st,sp hcb,sp hba,sp hca,sm,se,riCond,one_mul,ha,hb,hc,
    hd.not_gt,card_insert_of_notMem h1,card_insert_of_notMem h2,
    card_insert_of_notMem h3,card_insert_of_notMem h4,card_singleton,card_empty]
  norm_num

theorem triple_pay (hn : threshold ≤ N) {x : ℕ × ℕ} (hx : x ∈ triples N) :
    payment N (weight N) x - B90N03.test N x = 1 := by
  obtain ⟨hx,a,b,c,hf,hcb,hba,hw,ha,hd⟩ := mem_filter.mp hx
  have hp : ∀ p ∈ factors N x, Mertens52.start ≤ p := by
    rw [hf]
    simp only [mem_insert,mem_singleton]
    rintro _ (rfl|rfl|rfl) <;> omega
  have he : (factors N x).Nonempty := by rw [hf]; exact ⟨a,mem_insert_self ..⟩
  obtain ⟨hu,hz⟩ := expanded hn (mem_sdiff.mp hx).1 hp he
  change payment N (weight N) x - rough N x = 1
  rw [hu,hz,sub_zero,hf]
  exact three_sum hcb hba ha hd

theorem refund (hn : threshold ≤ N) : ((triples N).card:ℝ) ≤ B90N03.unused N := by
  let f := fun x ↦ payment N (weight N) x - B90N03.test N x
  have hs : triples N ⊆ B90N03.failed N := filter_subset _ _
  calc
    ((triples N).card:ℝ) = ∑ x ∈ triples N, f x := by
      rw [sum_congr rfl (fun x hx ↦ show f x = 1 from triple_pay hn hx)]
      simp
    _ ≤ ∑ x ∈ B90N03.failed N, f x :=
      sum_le_sum_of_subset_of_nonneg hs fun x hx _ ↦ sub_nonneg.mpr
        (A90N09.Joint.Flex.dominates _ _ hn (mem_sdiff.mp hx).1)
    _ = B90N03.unused N := by
      rw [B90N03.unused,B90N03.split_mass]
      unfold f
      rw [sum_sub_distrib]
      rfl

#print axioms expanded
#print axioms three_sum
#print axioms triple_pay
#print axioms refund

theorem counted_mass (hn : threshold ≤ N) (he : Even N) :
    mass N + ((triples N).card:ℝ) < 5.70684481737073859539304071532159 * H N :=
  lt_of_le_of_lt (add_le_add le_rfl (refund hn)) (mass_bound hn he)

theorem counted_waves (hn : threshold ≤ N) (he : Even N) :
    0.42501425786921798501495928467840 * H N + 8 * gains N +
      4 * rank N 5 + (triples N).card < pairWave N 4 + 8 * Close86.gap N ∧
    3.49094379548919627521895928467840 * H N + 12 * gains N +
      (triples N).card < pairWave N 6 + 12 * Close86.gap N := by
  obtain ⟨h,k⟩ := waves hn he
  unfold fourth at h
  unfold sixth at k
  exact ⟨lt_of_le_of_lt (add_le_add le_rfl (refund hn)) h,
    lt_of_le_of_lt (add_le_add le_rfl (refund hn)) k⟩

#print axioms counted_mass
#print axioms counted_waves

/-- If even the three smallest primes fail, only subsets of size ≤ 2 survive. -/
theorem four_sum {a b c d : ℕ} {D : ℝ} (hdc : d < c) (hcb : c < b) (hba : b < a)
    (ha : (a:ℝ)^3 < D) (hd : D ≤ (b:ℝ)*c*d^3) :
    (∑ T ∈ ({a,b,c,d} : Finset ℕ).powerset with DPlus D T, (-1:ℝ)^T.card) = 3 := by
  have hca := hcb.trans hba
  have hdb := hdc.trans hcb
  have hda := hdc.trans hca
  have hb : (b:ℝ)^3 < D := lt_of_le_of_lt (by gcongr) ha
  have hc : (c:ℝ)^3 < D := lt_of_le_of_lt (by gcongr) hb
  have he : (d:ℝ)^3 < D := lt_of_le_of_lt (by gcongr) hc
  have hacd : D ≤ (a:ℝ)*c*d^3 := hd.trans (by gcongr)
  have habd : D ≤ (a:ℝ)*b*d^3 := hacd.trans (by gcongr)
  have habc : D ≤ (a:ℝ)*b*c^3 := habd.trans (by gcongr)
  have sm (u : ℕ) : descPrimes {u} = [u] := sort_singleton _ _
  have se : descPrimes ∅ = [] := sort_empty _
  have nab : a ∉ ({b} : Finset ℕ) := by simp only [mem_singleton]; omega
  have sab : descPrimes {a,b} = [a,b] := by
    have h : ∀ v ∈ ({b} : Finset ℕ), a ≥ v := by
      simp only [mem_singleton]
      intro v hv
      omega
    rw [descPrimes,sort_insert _ h nab]
    exact congrArg (List.cons a) (sm b)
  have nac : a ∉ ({c} : Finset ℕ) := by simp only [mem_singleton]; omega
  have sac : descPrimes {a,c} = [a,c] := by
    have h : ∀ v ∈ ({c} : Finset ℕ), a ≥ v := by
      simp only [mem_singleton]
      intro v hv
      omega
    rw [descPrimes,sort_insert _ h nac]
    exact congrArg (List.cons a) (sm c)
  have nad : a ∉ ({d} : Finset ℕ) := by simp only [mem_singleton]; omega
  have sad : descPrimes {a,d} = [a,d] := by
    have h : ∀ v ∈ ({d} : Finset ℕ), a ≥ v := by
      simp only [mem_singleton]
      intro v hv
      omega
    rw [descPrimes,sort_insert _ h nad]
    exact congrArg (List.cons a) (sm d)
  have nbc : b ∉ ({c} : Finset ℕ) := by simp only [mem_singleton]; omega
  have sbc : descPrimes {b,c} = [b,c] := by
    have h : ∀ v ∈ ({c} : Finset ℕ), b ≥ v := by
      simp only [mem_singleton]
      intro v hv
      omega
    rw [descPrimes,sort_insert _ h nbc]
    exact congrArg (List.cons b) (sm c)
  have nbd : b ∉ ({d} : Finset ℕ) := by simp only [mem_singleton]; omega
  have sbd : descPrimes {b,d} = [b,d] := by
    have h : ∀ v ∈ ({d} : Finset ℕ), b ≥ v := by
      simp only [mem_singleton]
      intro v hv
      omega
    rw [descPrimes,sort_insert _ h nbd]
    exact congrArg (List.cons b) (sm d)
  have ncd : c ∉ ({d} : Finset ℕ) := by simp only [mem_singleton]; omega
  have scd : descPrimes {c,d} = [c,d] := by
    have h : ∀ v ∈ ({d} : Finset ℕ), c ≥ v := by
      simp only [mem_singleton]
      intro v hv
      omega
    rw [descPrimes,sort_insert _ h ncd]
    exact congrArg (List.cons c) (sm d)
  have nabc : a ∉ ({b,c} : Finset ℕ) := by simp only [mem_insert,mem_singleton]; omega
  have sabc : descPrimes {a,b,c} = [a,b,c] := by
    have h : ∀ v ∈ ({b,c} : Finset ℕ), a ≥ v := by
      simp only [mem_insert,mem_singleton]
      intro v hv
      omega
    rw [descPrimes,sort_insert _ h nabc]
    exact congrArg (List.cons a) (sbc)
  have nabd : a ∉ ({b,d} : Finset ℕ) := by simp only [mem_insert,mem_singleton]; omega
  have sabd : descPrimes {a,b,d} = [a,b,d] := by
    have h : ∀ v ∈ ({b,d} : Finset ℕ), a ≥ v := by
      simp only [mem_insert,mem_singleton]
      intro v hv
      omega
    rw [descPrimes,sort_insert _ h nabd]
    exact congrArg (List.cons a) (sbd)
  have nacd : a ∉ ({c,d} : Finset ℕ) := by simp only [mem_insert,mem_singleton]; omega
  have sacd : descPrimes {a,c,d} = [a,c,d] := by
    have h : ∀ v ∈ ({c,d} : Finset ℕ), a ≥ v := by
      simp only [mem_insert,mem_singleton]
      intro v hv
      omega
    rw [descPrimes,sort_insert _ h nacd]
    exact congrArg (List.cons a) (scd)
  have nbcd : b ∉ ({c,d} : Finset ℕ) := by simp only [mem_insert,mem_singleton]; omega
  have sbcd : descPrimes {b,c,d} = [b,c,d] := by
    have h : ∀ v ∈ ({c,d} : Finset ℕ), b ≥ v := by
      simp only [mem_insert,mem_singleton]
      intro v hv
      omega
    rw [descPrimes,sort_insert _ h nbcd]
    exact congrArg (List.cons b) (scd)
  have nabcd : a ∉ ({b,c,d} : Finset ℕ) := by simp only [mem_insert,mem_singleton]; omega
  have sabcd : descPrimes {a,b,c,d} = [a,b,c,d] := by
    have h : ∀ v ∈ ({b,c,d} : Finset ℕ), a ≥ v := by
      simp only [mem_insert,mem_singleton]
      intro v hv
      omega
    rw [descPrimes,sort_insert _ h nabcd]
    exact congrArg (List.cons a) (sbcd)

  have single (f : Finset ℕ → ℝ) : ∑ T ∈ ({d} : Finset ℕ).powerset, f T = f ∅ + f {d} := by
    simpa using sum_powerset_insert (notMem_empty d) f
  rw [sum_filter,sum_powerset_insert nabcd,sum_powerset_insert nbcd,sum_powerset_insert nbcd,
    sum_powerset_insert ncd,sum_powerset_insert ncd,sum_powerset_insert ncd,sum_powerset_insert ncd]
  simp only [single,insert_empty_eq,DPlus,sm,se,riCond,one_mul,ha,hb,hc,he,
    hd.not_gt,hacd.not_gt,habd.not_gt,habc.not_gt,card_singleton,card_empty,
    sab,card_insert_of_notMem nab,sac,card_insert_of_notMem nac,
    sad,card_insert_of_notMem nad,sbc,card_insert_of_notMem nbc,
    sbd,card_insert_of_notMem nbd,scd,card_insert_of_notMem ncd,
    sabc,card_insert_of_notMem nabc,sabd,card_insert_of_notMem nabd,
    sacd,card_insert_of_notMem nacd,sbcd,card_insert_of_notMem nbcd,
    sabcd,card_insert_of_notMem nabcd]
  norm_num

def quads (N : ℕ) := (B90N03.failed N).filter fun x ↦
  ∃ a b c d : ℕ, factors N x = {a,b,c,d} ∧ d < c ∧ c < b ∧ b < a ∧ Mertens52.start ≤ d ∧
    (a:ℝ)^3 < radius N ∧ radius N ≤ (b:ℝ)*c*d^3

theorem quad_pay (hn : threshold ≤ N) {x : ℕ × ℕ} (hx : x ∈ quads N) :
    payment N (weight N) x - B90N03.test N x = 3 := by
  obtain ⟨hx,a,b,c,d,hf,hdc,hcb,hba,hw,ha,hd⟩ := mem_filter.mp hx
  have hp : ∀ p ∈ factors N x, Mertens52.start ≤ p := by
    rw [hf]
    simp only [mem_insert,mem_singleton]
    rintro _ (rfl|rfl|rfl|rfl) <;> omega
  have he : (factors N x).Nonempty := by rw [hf]; exact ⟨a,mem_insert_self ..⟩
  obtain ⟨hu,hz⟩ := expanded hn (mem_sdiff.mp hx).1 hp he
  change payment N (weight N) x - rough N x = 3
  rw [hu,hz,sub_zero,hf]
  exact four_sum hdc hcb hba ha hd

#print axioms quad_pay

def rebate (N : ℕ) : ℝ := (triples N).card + 3 * ((quads N).card:ℝ)

theorem combined (hn : threshold ≤ N) : rebate N ≤ B90N03.unused N := by
  have ht : triples N ⊆ B90N03.failed N := filter_subset _ _
  have hq : quads N ⊆ B90N03.failed N := filter_subset _ _
  unfold rebate B90N03.unused
  rw [B90N03.split_mass]
  change _ ≤ (∑ x ∈ B90N03.failed N, payment N (weight N) x) - _
  rw [← sum_sub_distrib]
  have t := sum_boole (R:=ℝ) (fun x ↦ x ∈ triples N) (B90N03.failed N)
  have q := sum_boole (R:=ℝ) (fun x ↦ x ∈ quads N) (B90N03.failed N)
  rw [filter_mem_eq_inter,inter_eq_right.mpr ht] at t
  rw [filter_mem_eq_inter,inter_eq_right.mpr hq] at q
  rw [← t,← q,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun x hx ↦ ?_
  by_cases h : x ∈ triples N
  · have hk : x ∉ quads N := fun k ↦ by linarith only [triple_pay hn h,quad_pay hn k]
    rw [ite_eq_left h,ite_eq_right hk,triple_pay hn h]
    norm_num
  rw [ite_eq_right h]
  by_cases k : x ∈ quads N
  · rw [ite_eq_left k,quad_pay hn k]
    norm_num
  rw [ite_eq_right k,mul_zero,add_zero]
  exact sub_nonneg.mpr (A90N09.Joint.Flex.dominates _ _ hn (mem_sdiff.mp hx).1)

theorem joint (hn : threshold ≤ N) (he : Even N) :
    mass N + rebate N < 5.70684481737073859539304071532159 * H N ∧
    0.42501425786921798501495928467840 * H N + 8 * gains N +
      4 * rank N 5 + rebate N < pairWave N 4 + 8 * Close86.gap N ∧
    3.49094379548919627521895928467840 * H N + 12 * gains N +
      rebate N < pairWave N 6 + 12 * Close86.gap N := by
  obtain ⟨h,k⟩ := waves hn he
  unfold fourth at h
  unfold sixth at k
  exact ⟨lt_of_le_of_lt (add_le_add le_rfl (combined hn)) (mass_bound hn he),
    lt_of_le_of_lt (add_le_add le_rfl (combined hn)) h,
    lt_of_le_of_lt (add_le_add le_rfl (combined hn)) k⟩

#print axioms combined
#print axioms joint
end Article169.A93N08
