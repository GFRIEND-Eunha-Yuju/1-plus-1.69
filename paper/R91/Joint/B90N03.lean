import Ledger90
import A90N03

/-! The signed wave and the sieve payment are evaluated on exactly
the same ordered pairs. A rejected minus sign uses one unit of payment.
Only the remaining payment and the positive rejected phases are free. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 750000
open scoped Classical
namespace Article169.B90N03
open Finset Real
open GoldbachBelowTwo.Sieve GoldbachBelowTwo.Sieve.Linear
  GoldbachBelowTwo.Lower170 GoldbachBelowTwo.Lower170.Wire
open A90N09 (edge refund)
open A90N09.Coupled (band project pairWave phase wave)
open A90N09.Joint (cutPrimes payment weight z)
open A88N05 (region survivors)
open C86N05 (rem)
variable {N : ℕ}

abbrev domain (N : ℕ) := region (band N) (band N) N
abbrev primesOnly (N : ℕ) := survivors (band N) (band N) N
def failed (N : ℕ) := domain N \ primesOnly N
def test (N : ℕ) (x : ℕ × ℕ) := siftInd (cutPrimes N) (rem N x)
def plus (n : ℕ) := n.primeFactorsList.length % 4 = 1
def negative (N : ℕ) := ∑ x ∈ failed N, if plus (rem N x) then 0 else test N x
def falsePlus (N : ℕ) := ∑ x ∈ failed N, if plus (rem N x) then test N x else 0
def primeMass (N : ℕ) := ∑ x ∈ primesOnly N, test N x
def rough (N : ℕ) := ∑ x ∈ domain N, test N x
def unused (N : ℕ) := refund N edge - (negative N + falsePlus N)
def correction (N : ℕ) := unused N + 4 * falsePlus N

theorem test_nn (N : ℕ) (x : ℕ × ℕ) : 0 ≤ test N x := by
  unfold test siftInd
  split <;> norm_num

theorem falsePlus_nn (N : ℕ) : 0 ≤ falsePlus N :=
  sum_nonneg fun x _ => by split; exacts [test_nn _ _,le_rfl]

theorem split_mass (N : ℕ) :
    negative N + falsePlus N = ∑ x ∈ failed N, test N x := by
  unfold negative falsePlus
  rw [← sum_add_distrib]
  exact sum_congr rfl fun x _ => by split <;> simp

theorem unused_nn (hn : threshold ≤ N) : 0 ≤ unused N := by
  rw [unused,sub_nonneg,split_mass]
  change _ ≤ ∑ x ∈ failed N, payment N (weight N) x
  exact sum_le_sum fun x hx => A90N09.Joint.Flex.dominates _ _ hn (mem_sdiff.mp hx).1

theorem correction_nn (hn : threshold ≤ N) : 4 * falsePlus N ≤ correction N :=
  le_add_of_nonneg_left (unused_nn hn)

theorem rough_eq (N : ℕ) : rough N = negative N + falsePlus N + primeMass N := by
  rw [split_mass,primeMass,failed,sum_sdiff (show primesOnly N ⊆ domain N from filter_subset _ _)]
  rfl

theorem signed (hn : threshold ≤ N) :
    pairWave N 4 = 3 * primeMass N + 3 * falsePlus N - negative N := by
  rw [pairWave,project hn (fun x => wave N 4 (rem N x))]
  have h := sum_sdiff (f:=fun x => wave N 4 (rem N x))
    (show primesOnly N ⊆ domain N from filter_subset _ _)
  have hf : (∑ x ∈ failed N, wave N 4 (rem N x)) = 3 * falsePlus N - negative N := by
    unfold falsePlus negative
    rw [mul_sum,← sum_sub_distrib]
    refine sum_congr rfl fun x _ => ?_
    unfold wave phase test plus
    split <;> norm_num; ring
  have hp : (∑ x ∈ primesOnly N, wave N 4 (rem N x)) = 3 * primeMass N := by
    rw [primeMass,mul_sum]
    refine sum_congr rfl fun x hx => ?_
    have hp : (rem N x).Prime := (mem_filter.mp hx).2
    rw [wave,phase,Nat.primeFactorsList_prime hp,List.length_singleton]
    unfold test
    norm_num
    ring
  change (∑ x ∈ domain N, wave N 4 (rem N x)) = _
  change (∑ x ∈ failed N, wave N 4 (rem N x)) + _ = _ at h
  linarith only [h,hf,hp]

theorem exact_negative (hn : threshold ≤ N) :
    pairWave N 4 + 4 * negative N = 3 * rough N := by
  linarith only [signed hn,rough_eq N]

theorem net (hn : threshold ≤ N) :
    pairWave N 4 - correction N = 3 * primeMass N - refund N edge := by
  unfold correction unused
  linarith only [signed hn]

/-- Relax the lower side of the prime bridge only on the tiny boundary. -/
theorem prime_floor (hn : threshold ≤ N) :
    2 * (B b170 N:ℝ) ≤ primeMass N + 5 * (H N / 10^100) := by
  have hb := A88N05.band_above hn (show 0.166633 ≤ edge by norm_num [edge])
  have hr := (A88N05.band_ready _ hn hb).range
  have h := D89N06.bridge_finer hn (b:=b170) (a:=edge)
    (by norm_num [b170]) (by norm_num [b170,edge])
  have ht := A90N09.Joint.Flex.small_pairs (band N) (band N) hn hr hb
  have hm : ((primesOnly N).card:ℝ) ≤
      ((primesOnly N).filter (fun x => rem N x ≤ z N)).card + primeMass N := by
    rw [primeMass,← sum_boole,← sum_add_distrib,← mul_one ((primesOnly N).card:ℝ),
      ← nsmul_eq_mul,← sum_const]
    refine sum_le_sum fun x hx => ?_
    split
    · exact le_add_of_nonneg_right (test_nn _ _)
    next hz =>
      have hp : (rem N x).Prime := (mem_filter.mp hx).2
      rw [zero_add,test,siftInd]
      refine le_of_eq (ite_eq_left ?_).symm
      intro p ho hd
      apply hz
      rw [← (Nat.prime_dvd_prime_iff_eq (Sift.is_prime N _ p ho) hp).mp hd]
      exact Nat.le_floor (S10.small_lt_z hn ho).le
  linarith! only [hm,h,ht]

theorem adjusted (hn : threshold ≤ N) (he : Even N) :
    8 * (B b170 N:ℝ) + correction N ≤
      5.706844817370738606582 * H N + pairWave N 4 := by
  have h := A90N09.bad_with_refund hn he (b:=b170) (by norm_num [b170])
    (by norm_num [edge]) (by norm_num [edge]) (by norm_num [edge,b170]) A90N09.edge_log
  linarith only [prime_floor hn,net hn,h,P13.hpos (above hn)]

theorem obstruction (hn : threshold ≤ N) (he : Even N)
    (hd : (D b170 N:ℝ) ≤ (3439258:ℝ)/10^12 * H N) :
    0.388799613559136364066 * H N + 16/3 * A78N17.plus00 N + correction N <
      pairWave N 4 := by
  have h := Anchor90.signed hn he
  rw [P01.split b170,Nat.cast_add] at h
  linarith only [h,hd,adjusted hn he,P13.hpos (above hn)]


/-! Lower sieve on the projected pair domain. Use exactly the cutoff
of Coupled.wave. Adapt the upper transfer of A90N09.Joint to the lower
weights, with the absolute conductor estimate as in A90N03.Wide. -/
namespace Lower
open Wider51 LeanLab.PNTPort BV Sift Charge55
open A90N09.Joint (moduli Q conductors weights low_eq radius factors level_eq)
open A90N09.Joint.Flex (high ordinary_cost fee)
open Product85 (smooth_of_factors U w)
open A80N05 (Pair low atMod)
open A88N05 (PrimeBand)
open Product86 (exceptionSet)
open private Article169.A86N10.pre from A86N10
open private Article169.A86N20.log_large from A86N20
open private Article169.BG08.constant_lower from Route57.G08
attribute [local irreducible] Mertens52.start Mertens52.eps
variable {q : ℕ}

def lw (N : ℕ) := Kernel53.coeff false N 0.16666666666666666666 (radius N)
private theorem large (hn : threshold ≤ N) : (1:ℝ) < N := by
  exact_mod_cast (show 1 < N from above hn)

theorem unit (N q : ℕ) : |lw N q| ≤ 1 := T05.coeff_abs _ _ _ _ _

theorem support (hn : threshold ≤ N) (hw : lw N q ≠ 0) :
    q ∈ moduli N ∧ Squarefree q ∧ q.primeFactors ⊆ cutPrimes N ∧
      (q:ℝ) < (N:ℝ)^(0.49999999999999999999:ℝ) := by
  have hp := zero_lt_one.trans (large hn)
  have hl := log_pos (large hn)
  obtain ⟨hm,hs,hq,hc⟩ := T05.coeff_support hw
  have hd := Nat.mem_divisors.mp hm
  have hsub : q.primeFactors ⊆ cutPrimes N := by
    have ht := Nat.primeFactors_mono hd.1 hd.2
    rw [show (Sift.modulus (Sift.small N 0.16666666666666666666)).primeFactors = Sift.small N 0.16666666666666666666 from
      Nat.primeFactors_prod (Sift.is_prime N 0.16666666666666666666)] at ht
    exact ht
  have hlim : (q:ℝ) < (N:ℝ)^(0.49999999999999999999:ℝ) := by
    have hw' := T05.coeff_level hn (by norm_num : (0:ℝ) < 0.16666666666666666666) hw
    change (q:ℝ) < T17.pre N 0.16666666666666666666 * Kernel53.level N 0.16666666666666666666 (radius N) at hw'
    rw [level_eq hn,radius] at hw'
    refine hw'.trans_le ((mul_le_mul_of_nonneg_right
      (Article169.A86N10.pre hn 0.16666666666666666666) (by positivity)).trans_eq ?_)
    rw [← rpow_add hp]
    norm_num
  refine ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hq,Nat.le_floor hlim.le⟩,hc⟩,?_⟩,
    hs,hsub,hlim⟩
  apply smooth_of_factors
  intro d hd hdq
  have hd' := hsub (Nat.mem_primeFactors.mpr ⟨hd,hdq,hq.ne'⟩)
  have h := (div_lt_iff₀ hl).mp (mem_filter.mp hd').2.1
  linarith only [h,hl]

theorem transfer (hn : threshold ≤ N) (f : ℕ → ℝ) (hz : ∀ q, lw N q = 0 → f q = 0) :
    ∑ q ∈ moduli N, f q = ∑ q ∈ factors N, f q := by
  let s := (factors N).filter fun q ↦ lw N q ≠ 0
  have hl : s ⊆ moduli N := fun q h ↦ (support hn (mem_filter.mp h).2).1
  have hr : s ⊆ factors N := filter_subset _ _
  have ht : ∀ q, q ∉ s → f q = 0 := fun q h ↦ hz q (by
    by_contra hw
    exact h (mem_filter.mpr ⟨(T05.coeff_support hw).1,hw⟩))
  exact (sum_subset hl (fun q _ ↦ ht q)).symm.trans (sum_subset hr (fun q _ ↦ ht q))

def mass (N : ℕ) := ∑ q ∈ moduli N, lw N q / (q.totient:ℝ)

theorem mass_eq (hn : threshold ≤ N) :
    mass N = wDensity (cutPrimes N) Decomp.gShift (lw N) := by
  unfold mass
  rw [transfer hn _ (fun q h ↦ by rw [h,zero_div]),wDensity]
  refine sum_congr rfl fun q hq ↦ ?_
  by_cases hw : lw N q = 0
  · rw [hw,zero_div,zero_mul]
  rw [S09.gMul_gShift (support hn hw).2.1,one_div,div_eq_mul_inv]


theorem factor_min (hn : threshold ≤ N) :
    0.82303001 ≤ Kernel53.factor false N 0.16666666666666666666 (radius N) := by
  have hp := zero_lt_one.trans (large hn)
  have hl := log_pos (large hn)
  have hs : log (Kernel53.level N 0.16666666666666666666 (radius N)) / log (Core53.z N 0.16666666666666666666) = 3 := by
    rw [level_eq hn, radius, Core53.z, log_rpow hp, log_rpow hp, mul_div_mul_right _ _ hl.ne']
    norm_num

  have hlog : 0.69314718 ≤ log (3-1) := by
    rw [show (3:ℝ)-1=2 by norm_num]
    linarith only [Real.log_two_gt_d9]
  have hc := mul_le_mul Article169.BG08.constant_lower hlog (by norm_num) cBuchstab_pos.le
  simp only [Kernel53.factor,Bool.false_eq_true,ite_false,hs]
  rw [buchstabf_eq_on_2_4 _ (by norm_num) (by norm_num)]
  have herr : 25000 * Mertens52.eps ≤ 1 / 10^16 := by
    rw [S12.preGen_error]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by decide : 16 ≤ 9995))
  linarith only [herr,hc]

theorem mass_floor (hn : threshold ≤ N) (he : Even N) :
    5.545176 * CN N / log N ≤ mass N := by
  have h := D89N01.Density.density hn he
  have hc : Q11.density (small N ordinary) * (100 / 1149) ≤
      (1 + Mertens52.eps) * (Q11.density (small N 0.16666666666666666666) * 0.16666666666666666666) :=
    S17.density_compare hn (a := ordinary) (c := 0.16666666666666666666)
      (by norm_num [ordinary]) (by norm_num [ordinary])
  have hs := (positive_density he 0.16666666666666666666).le
  have hl := mul_le_mul_of_nonneg_right Positive54.eps_small hs

  have hx := (mul_le_mul_of_nonneg_left (factor_min hn) hs).trans
    (BL05.lower_density hn he (by norm_num) (radius N)).1
  rw [mass_eq hn]
  rw [mul_div_assoc] at h ⊢
  exact le_trans (by linarith only [h,hc,hs,hl]) hx

open Decomp (gShift)
open Sift (modulus)
def response (N d : ℕ) :=
  ∑ q ∈ moduli N, if d ∣ q then lw N q / (q.totient:ℝ) else 0

theorem conductor {p : Pair} {t : ℂ} (hn : threshold ≤ N) (he : Even N)
    (ht : Page81.Candidate N p t) : |response N p.1| ≤ (1/10^12) * CN N / log N := by
  have hs := (A80N05.active_real he (mem_filter.mp (mem_filter.mp ht.1).1).1
    (mem_filter.mp ht.1).2).1
  have hb := (A85N12.small_conductor hn ht).trans (U09.small_mono N
    (by norm_num : (0.079899:ℝ) ≤ 0.16666666666666666666))
  have hrec : modulus p.1.primeFactors = p.1 := Nat.prod_primeFactors_of_squarefree hs
  have hb' : 10^100 ≤ modulus p.1.primeFactors := hrec.symm ▸ Page81.large hn ht
  have hr : response N p.1 =
      Moment79.response (cutPrimes N) p.1.primeFactors gShift (lw N) := by
    rw [response,transfer hn _ (fun q h => by simp [h]),Moment79.response]
    refine sum_congr rfl fun q hq => ?_
    by_cases hw : lw N q = 0
    · simp [hw]
    have hsq := (support hn hw).2.1
    have hi : p.1 ∣ q ↔ p.1.primeFactors ⊆ q.primeFactors := by
      refine ⟨fun hdq => Nat.primeFactors_mono hdq hsq.ne_zero,fun hu => ?_⟩
      have hv := prod_dvd_prod_of_subset _ _ (fun a : ℕ => a) hu
      rwa [Nat.prod_primeFactors_of_squarefree hs,Nat.prod_primeFactors_of_squarefree hsq] at hv
    simp only [hi,S09.gMul_gShift hsq,one_div]
    split <;> simp [div_eq_mul_inv]
  have hm : |response N p.1| ≤ (1/10^12) * CN N / log N := by
    rw [hr]
    have hl' := log_pos (large hn)
    have hd := (le_div_iff₀ hl').mpr (BD10.density_upper hn he
      (by norm_num : (0.01:ℝ) ≤ 0.16666666666666666666) (by norm_num))
    refine (A85N12.response_bound hn he (by norm_num) hb hb' false (radius N)).trans ?_
    refine (mul_le_mul_of_nonneg_left hd (by norm_num : (0:ℝ) ≤ 29/10^15)).trans ?_
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ hl'.le
    linarith only [Sector.cn N]
  exact hm

variable (S B : Finset ℕ)
def Compatible (N : ℕ) : Prop :=
  ∀ q, lw N q ≠ 0 → (∀ m ∈ S, m.Coprime q) ∧ (∀ t ∈ B, t.Coprime q)
theorem projection (hc : Compatible S B N) (hw : lw N q ≠ 0) (hq : q ∈ moduli N) :
    ((A88N05.onAP S B N q).card:ℝ) * q.totient =
    (A88N05.region S B N).card + ∑ p ∈ atMod (Q N) q, A88N05.proj S B N p := by
  obtain ⟨hq,hs⟩ := mem_filter.mp hq
  have hsm : A88N05.smooth S B N q := ⟨hs,hc q hw⟩
  obtain ⟨hq,ha⟩ := mem_filter.mp hq
  obtain ⟨hq1,hq2⟩ := mem_Icc.mp hq
  have : NeZero q := ⟨by omega⟩
  have h := congrArg Complex.re (A88N05.orth S B ha.symm)
  rw [← sum_erase_add _ _ (mem_univ (1 : DirichletCharacter ℂ q)), add_comm,
    A88N05.principal S B ha.symm hsm, Complex.add_re,Complex.re_sum] at h
  rw [← A80N05.reindex hq2 (A88N05.proj S B N)]
  simp only [Complex.mul_re,Complex.natCast_re,Complex.natCast_im,zero_mul,sub_zero] at h
  refine h.trans ?_
  exact congrArg (_ + ·) (sum_congr rfl fun χ _ =>
    congrArg Complex.re (A88N05.lift S B ha.symm hsm χ))

theorem discrepancy (hn : threshold ≤ N) (hc : Compatible S B N) (hw : lw N q ≠ 0) (hq : q ∈ moduli N) :
    |((A88N05.onAP S B N q).card:ℝ) - A88N05.corrected S B N (exceptionSet N) q| ≤
      (q.totient:ℝ)⁻¹ * ∑ p ∈ atMod (Q N) q, A90N09.Joint.Flex.fee S B N p := by
  have hp : 0 < (q.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr
    (mem_Icc.mp (mem_filter.mp (mem_filter.mp hq).1).1).1)
  have hs : ((low N N ∩ exceptionSet N).filter fun p => p.1 ∣ q) =
      (atMod (Q N) q).filter fun p => ¬ U N < p.1 ∧ p ∈ exceptionSet N := by
    rw [← low_eq hn]
    ext p
    simp only [mem_filter,mem_inter,atMod,conductors,not_lt]
    exact ⟨fun ⟨⟨⟨⟨hp,_⟩,hs⟩,ht⟩,hd⟩ => ⟨⟨hp,hd⟩,hs,ht⟩,
      fun ⟨⟨hp,hd⟩,hs,ht⟩ => ⟨⟨⟨⟨hp,Nat.Coprime.of_dvd_left hd
        (mem_filter.mp (mem_filter.mp hq).1).2⟩,hs⟩,ht⟩,hd⟩⟩
  rw [A88N05.corrected,A88N05.row,← sum_filter,hs,sum_filter,
    ← mul_div_cancel_right₀ ((A88N05.onAP S B N q).card:ℝ) hp.ne', ← sub_div, abs_div,
    abs_of_pos hp, inv_mul_eq_div, projection S B hc hw hq,add_sub_add_left_eq_sub,← sum_sub_distrib]
  apply div_le_div_of_nonneg_right _ hp.le
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun p _ => ?_)
  have he : |A88N05.proj S B N p| ≤ ‖A88N05.twist S B N p.2‖ := by
    unfold A88N05.proj A88N05.raw
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul,Complex.norm_conj]
    exact mul_le_of_le_one_left (norm_nonneg _) (p.2.norm_le_one _)
  by_cases h : U N < p.1
  · simpa [A90N09.Joint.Flex.fee,A88N05.ordinary,h] using he
  by_cases ht : p ∈ exceptionSet N
  · simp [A90N09.Joint.Flex.fee,A88N05.ordinary,h,ht]
  simpa [A90N09.Joint.Flex.fee,A88N05.ordinary,h,ht] using he

theorem distribution (hn : threshold ≤ N) (hb : PrimeBand B N) (hr : S ⊆ Ioc (w N) N) (hc : Compatible S B N) (he : Even N) :
    ∑ q ∈ moduli N, |lw N q| * |((A88N05.onAP S B N q).card:ℝ) - A88N05.corrected S B N (exceptionSet N) q| ≤ H N / 10^241 := by
  have hf : ∀ p, 0 ≤ A90N09.Joint.Flex.fee S B N p := by
    intro p
    exact add_nonneg (by split <;> positivity) (A88N05.ordinary_nn S B _ _ _)
  have hL := Article169.A86N20.log_large hn
  have hl : 0 < log N := by linarith only [hL]
  refine (sum_le_sum (g:=fun q : ℕ => (q.totient:ℝ)⁻¹ * ∑ p ∈ atMod (Q N) q, A90N09.Joint.Flex.fee S B N p) ?_).trans
    ((weights hn he _ hf).trans (le_trans ?_ (A86N20.error_H hn)))
  · intro q hq
    by_cases hw : lw N q = 0
    · rw [hw,abs_zero,zero_mul]
      exact mul_nonneg (by positivity) (sum_nonneg fun _ _ => hf _)
    exact (mul_le_of_le_one_left (abs_nonneg _) (unit N q)).trans (discrepancy S B hn hc hw hq)
  simp only [A90N09.Joint.Flex.fee,add_div,sum_add_distrib]
  refine (mul_le_mul_of_nonneg_left (add_le_add (high S B hn hb hr) (ordinary_cost S B hn hb hr he)) hl.le).trans ?_
  unfold U
  field_simp
  linarith only [mul_le_mul_of_nonneg_right hL (Nat.cast_nonneg (α:=ℝ) N),
    Nat.cast_nonneg (α:=ℝ) N]

def retained (N : ℕ) :=
  ∑ p ∈ low N N ∩ exceptionSet N, response N p.1 * A88N05.proj S B N p

theorem collect (N : ℕ) :
    (∑ q ∈ moduli N, lw N q * A88N05.corrected S B N (exceptionSet N) q) =
      mass N * (A88N05.region S B N).card + retained S B N := by
  unfold retained response mass
  simp only [sum_mul]
  rw [sum_comm (s := low N N ∩ exceptionSet N),← sum_add_distrib]
  refine sum_congr rfl fun q _ => ?_
  rw [A88N05.corrected,A88N05.row,mul_div_assoc',mul_comm (lw N q) _,mul_div_assoc,
    add_mul,sum_mul]
  congr 1
  · ring
  exact sum_congr rfl fun p _ => by split <;> ring

theorem exceptional_cost (hn : threshold ≤ N) (he : Even N) :
    |retained S B N| ≤ ((1/10^12) * CN N / log N) * (A88N05.region S B N).card := by
  have hc : 0 ≤ CN N := by linarith only [Sector.cn N]
  have hl := log_natCast_nonneg N
  rcases (exceptionSet N).eq_empty_or_nonempty with h|⟨p,h⟩
  · simp only [retained,h,inter_empty,sum_empty]; positivity
  obtain ⟨hp,t,ht⟩ := mem_filter.mp h
  rw [retained,Product86.single hn ht,inter_eq_right.mpr (singleton_subset_iff.mpr hp),sum_singleton]

  rw [abs_mul]
  exact mul_le_mul (conductor hn he ht) (A88N05.proj_le S B N p)
    (abs_nonneg _) (by positivity)

theorem switched (hn : threshold ≤ N) (he : Even N) (hb : PrimeBand B N)
    (hr : S ⊆ Ioc (w N) N) (hc : Compatible S B N) :
    (5.545175999999 * CN N / log N) * (A88N05.region S B N).card ≤
      (∑ p ∈ A88N05.region S B N, payment N (lw N) p) + H N / 10^241 := by
  have h : (∑ q ∈ moduli N, lw N q * A88N05.corrected S B N (exceptionSet N) q) ≤
      (∑ p ∈ A88N05.region S B N, payment N (lw N) p) + H N / 10^241 := by
    unfold payment
    rw [sum_comm]
    refine le_trans ?_ (add_le_add le_rfl (distribution S B hn hb hr hc he))
    rw [← sum_add_distrib]
    refine sum_le_sum fun q hq => ?_
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    change _ ≤ ((A88N05.onAP S B N q).card:ℝ) * lw N q + _
    rw [← abs_mul]
    linarith only [(abs_le.mp (le_refl |lw N q * (((A88N05.onAP S B N q).card:ℝ) -
      A88N05.corrected S B N (exceptionSet N) q)|)).1]
  rw [collect] at h
  refine le_trans ?_ h
  have hh := add_le_add
    (mul_le_mul_of_nonneg_right (mass_floor hn he)
      (Nat.cast_nonneg (α:=ℝ) (A88N05.region S B N).card))
    (abs_le.mp (exceptional_cost S B hn he)).1
  exact le_trans (le_of_eq (by ring)) hh

variable {x : ℕ × ℕ}
theorem payment_eq (hn : threshold ≤ N) (hx : x ∈ A88N05.region S B N) :
    payment N (lw N) x = wSum (cutPrimes N) (lw N) (N - x.1*x.2) := by
  unfold payment
  rw [transfer hn _ (fun q h ↦ by simp [h]),wSum,sum_filter]
  refine sum_congr rfl fun q _ ↦ ?_
  have he : (N : ZMod q) = (↑(x.1*x.2:ℕ) : ZMod q) ↔ q ∣ N - x.1*x.2 := by
    rw [ZMod.natCast_eq_natCast_iff,Q10.dvd_sub_iff_modEq (mem_filter.mp hx).2]
    exact ⟨fun h ↦ h.symm,fun h ↦ h.symm⟩
  simp only [he]

theorem lower (hn : threshold ≤ N) (n : ℕ) :
    wSum (cutPrimes N) (lw N) n ≤ siftInd (cutPrimes N) n := by
  have hz := (S10.z_gt_one_iff hn).mpr (by norm_num : (0:ℝ)<0.16666666666666666666)
  have hle : Core53.z N 0.16666666666666666666 ≤ Kernel53.level N 0.16666666666666666666 (radius N) := le_max_left _ _
  have hsq : Core53.z N 0.16666666666666666666 ^ 2 ≤ Kernel53.level N 0.16666666666666666666 (radius N) := by
    rw [level_eq hn,radius,Core53.z,sq,← rpow_add (A88N09.npos hn)]
    exact rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ N from Nat.le_trans
      (by decide : 1 ≤ 2) (above hn))) (by norm_num)
  simp only [lw,Kernel53.coeff,Bool.false_eq_true,ite_false,lamPreLowerGen,ite_eq_left hsq]
  exact (lowerWeights_riLam_split (primeSplit_filter (is_prime N 0.16666666666666666666) Mertens52.start)
    (filter_union_split Mertens52.start) (hz.trans_le hle)
    (fun p h => (S10.small_lt_z hn (mem_filter.mp h).1).trans_le hle)).lower n

lemma eligible (hn : threshold ≤ N) {r : ℕ} (hr : r.Prime)
    (hl : 0.16666666666666666666 * log N ≤ log r) :
    w N < r ∧ ∀ q, lw N q ≠ 0 → r.Coprime q := by
  have hL : 0 < log N := by linarith only [Grid80.tall hn]
  constructor
  · by_contra! h
    have hp : (0:ℝ) < r := Nat.cast_pos.mpr hr.pos
    linarith only [hl, log_le_log hp (Nat.cast_le.mpr h), Product85.w_upper hn, hL]
  intro q hw
  apply (Nat.Prime.coprime_iff_not_dvd hr).mpr
  intro hd
  have hs := support hn hw
  have hq := (mem_Icc.mp (mem_filter.mp (mem_filter.mp hs.1).1).1).1
  have ht := hs.2.2.1 (Nat.mem_primeFactors.mpr ⟨hr,hd, (show 0 < q from hq).ne'⟩)
  have h := (div_lt_iff₀ hL).mp (mem_filter.mp ht).2.1
  linarith only [h,hl]
theorem units (hn : threshold ≤ N) {a : ℝ} (ha : 0.41175 ≤ a) {r q : ℕ}
    (hr : r ∈ A88N05.abovePrimes N a) (hw : lw N q ≠ 0) : r.Coprime q := by
  have hn' := zero_lt_one.trans (show (1:ℝ) < N by exact_mod_cast (above hn))
  have h := log_lt_log (rpow_pos_of_pos hn' _) (mem_filter.mp hr).2.2
  rw [log_rpow hn'] at h
  exact (eligible hn (mem_filter.mp hr).2.1
    ((mul_le_mul_of_nonneg_right (by linarith only [ha]) (log_natCast_nonneg N)).trans h.le)).2 q hw


theorem volume (hn : threshold ≤ N) :
    0.7133556 * ((N:ℝ) / log N) ≤ ((domain N).card:ℝ) := by
  have ha : 0.41175 ≤ edge := by norm_num [edge]
  rw [domain,band,C89N05.region_eq_band hn ha]
  have hl : 0.356677801 ≤ log ((1-edge)/edge) := by
    let x : ℝ := 1 - 2 * edge
    have h := Real.sum_range_le_log_div (by norm_num [x,edge] : 0 ≤ x) (by norm_num [x,edge]) 7
    rw [show (1+x)/(1-x) = (1-edge)/edge by norm_num [x,edge]] at h
    norm_num [sum_range_succ,x,edge] at h ⊢
    linarith only [h]
  have ht : 120/log N ≤ 120/10^40 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (Grid80.tall hn)
  exact (mul_le_mul_of_nonneg_right (by linarith only [hl,ht])
    (show 0 ≤ (N:ℝ)/log N by positivity)).trans (A86N05.band_lower hn ha (by norm_num [edge]))

theorem floor (hn : threshold ≤ N) (he : Even N) :
    3.95568 * H N ≤ rough N := by
  have ha : 0.41175 ≤ edge := by norm_num [edge]
  have hb := A88N05.band_above hn (show 0.166633 ≤ edge by norm_num [edge])
  have hr := (A88N05.band_ready _ hn hb).range
  have hc : Compatible (band N) (band N) N :=
    fun _ h => ⟨fun _ hm => units hn ha hm h,fun _ ht => units hn ha ht h⟩
  have hp : 0 ≤ CN N := by linarith only [Sector.cn N]
  have hl := log_natCast_nonneg N
  have hh := mul_le_mul_of_nonneg_left (volume hn)
    (by positivity : 0 ≤ 5.545175999999 * CN N / log N)
  rw [show 5.545175999999 * CN N / log N * (0.7133556 * ((N:ℝ)/log N)) =
      5.545175999999 * 0.7133556 * H N by unfold H; ring] at hh
  have hs := hh.trans (switched _ _ hn he hb hr hc)
  have hw : (∑ p ∈ domain N, payment N (lw N) p) ≤ rough N := by
    refine sum_le_sum fun x hx => ?_
    rw [payment_eq _ _ hn hx]
    exact lower hn _
  linarith! only [hs,hw,P13.hpos (above hn)]

end Lower

theorem negative_floor (hn : threshold ≤ N) (he : Even N) :
    11.86704 * H N ≤ pairWave N 4 + 4 * negative N := by
  linarith only [exact_negative hn,Lower.floor hn he]


def minusRows (N : ℕ) := (failed N).filter fun x => ¬plus (rem N x) ∧ test N x = 1
def composites (N : ℕ) := (minusRows N).filter fun x => 1 < rem N x

theorem negative_count (N : ℕ) : negative N = ((minusRows N).card:ℝ) := by
  rw [negative,minusRows,← sum_boole]
  refine sum_congr rfl fun x _ => ?_
  by_cases h : plus (rem N x)
  · simp [h]
  simp only [h,not_false_eq_true,true_and,ite_false]
  unfold test siftInd
  split <;> norm_num

theorem spec {x : ℕ × ℕ} (hx : x ∈ composites N) :
    x ∈ domain N ∧ 1 < rem N x ∧ ¬ (rem N x).Prime ∧ wave N 4 (rem N x) = -1 := by
  obtain ⟨hm,h1⟩ := mem_filter.mp hx
  obtain ⟨hf,hs,ht⟩ := mem_filter.mp hm
  obtain ⟨hr,hp⟩ := mem_sdiff.mp hf
  refine ⟨hr,h1,fun h => hp (mem_filter.mpr ⟨hr,h⟩),?_⟩
  unfold test at ht
  unfold plus at hs
  rw [wave,ht,phase,ite_eq_right hs,one_mul]

theorem boundary (hn : threshold ≤ N) :
    ((composites N).card:ℝ) ≤ negative N ∧
    negative N ≤ ((composites N).card:ℝ) + 4 * (H N / 10^100) := by
  rw [negative_count]
  have hs : composites N ⊆ minusRows N := filter_subset _ _
  refine ⟨Nat.cast_le.mpr (card_le_card hs),?_⟩
  have hN : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by have := above hn; omega)
  have hb : 1 ≤ A90N03.bound N := Nat.le_floor (by
    rw [Nat.cast_one]; exact one_le_rpow hN (by norm_num))
  have hsub : domain N ⊆ Product85.region N := by
    rw [domain,band,C89N05.region_eq_band hn (by norm_num [edge])]
    exact filter_subset _ _
  have ht : minusRows N \ composites N ⊆ Product85.tiny N (A90N03.bound N) := by
    intro x hx
    obtain ⟨hm,hc⟩ := mem_sdiff.mp hx
    have hu : rem N x ≤ 1 := le_of_not_gt fun h => hc (mem_filter.mpr ⟨hm,h⟩)
    exact mem_filter.mpr ⟨hsub (mem_sdiff.mp (mem_filter.mp hm).1).1,hu.trans hb⟩
  have h := (Nat.cast_le (α:=ℝ) |>.mpr (card_le_card ht)).trans (A90N03.tiny hn)
  have hc : (((minusRows N \ composites N).card:ℝ) + (composites N).card) =
      (minusRows N).card := by exact_mod_cast card_sdiff_add_card_eq_card hs
  linarith only [h,hc]

theorem composite_trade (hn : threshold ≤ N) (he : Even N) :
    11.867039999999999999 * H N ≤ pairWave N 4 + 4 * ((composites N).card:ℝ) := by
  linarith only [negative_floor hn he,(boundary hn).2,P13.hpos (above hn)]

/-- The two sign classes have different uses. Minus is already paid in
the signed wave, whereas a false positive can be reclaimed fourfold. -/
theorem fail_cap (hn : threshold ≤ N) (he : Even N)
    (hd : (D b170 N:ℝ) ≤ (3439258:ℝ)/10^12 * H N) :
    ((composites N).card:ℝ) + falsePlus N + unused N + 4/3 * A78N17.plus00 N <
      4.182933709638269866 * H N := by
  have h := Anchor90.signed hn he
  rw [P01.split b170,Nat.cast_add] at h
  unfold unused
  linarith only [h,hd,(boundary hn).1,A90N09.bad_bound hn he,P13.hpos (above hn)]

theorem net_signed (hn : threshold ≤ N) (he : Even N) :
    0.299271729158387674177 * H N + correction N / 8 ≤
      (D b170 N:ℝ) + Ledger90.cost N := by
  have h := Ledger90.balance hn he
  unfold C89N08.linearLoss at h
  unfold Ledger90.cost
  linarith only [h,adjusted hn he,A90N02.linear_lower hn he,P13.hpos (above hn)]

/- Use the same refund at the moving cutoff, with no extrapolation
from the broader band and no additional deduction for a minus row. -/
theorem log_cut :
    log ((1-0.476206872843832262233)/0.476206872843832262233) ≤ 0.095244444233276895704 := by
  have h := Real.sum_range_sub_log_div_le (x := 1-2*0.476206872843832262233) (by norm_num) 12
  norm_num [sum_range_succ] at h ⊢
  linarith only [(abs_le.mp h).2]

theorem count (hn : threshold ≤ N) (he : Even N) :
    0.0000034392580191 * H N + 2/3 * A78N17.plus00 N +
      refund N 0.476206872843832262233 / 2 < (D 0.90915067066516178 N:ℝ) := by
  have h := Anchor90.signed hn he
  rw [P01.split 0.90915067066516178, Nat.cast_add] at h
  have h' := A90N09.bad_with_refund hn he (b:=0.90915067066516178)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) log_cut
  linarith only [h,h',P13.hpos (above hn)]

theorem explicit_count (N : ℕ) (he : Even N) (hn : GoldbachBelowTwo.E 7 14000 ≤ N) :
    (3439258:ℝ)/10^12 * GoldbachBelowTwo.H N <
      (GoldbachBelowTwo.D 0.90915067066516178 N:ℝ) := by
  rw [← Nero.e] at hn
  rw [← Nero.d,← Nero.h]
  linarith only [count hn he,P13.hpos (above hn),A78N17.plus_nonneg N,
    A90N09.refund_nn hn 0.476206872843832262233]

theorem positive_count (hn : threshold ≤ N) (he : Even N) :
    0.000000000000001 * H N < (D 0.90915027981477908 N:ℝ) := by
  have h := Anchor90.chen hn he
  rw [P01.split 0.90915027981477908, Nat.cast_add] at h
  have hl : log ((1-0.476206765610396335712)/0.476206765610396335712) ≤
      0.095244874140529154293 := by
    have h := Real.sum_range_sub_log_div_le (x := 1-2*0.476206765610396335712) (by norm_num) 12
    norm_num [sum_range_succ] at h ⊢
    linarith only [(abs_le.mp h).2]
  have h' := A90N09.bad_with_refund hn he (b:=0.90915027981477908)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl
  linarith only [h,h',P13.hpos (above hn),A90N09.refund_nn hn 0.476206765610396335712]

theorem one_plus_1p90915027981477908 (N : ℕ) (he : Even N)
    (hn : GoldbachBelowTwo.E 7 14000 ≤ N) : GoldbachBelowTwo.LiLiu 0.90915027981477908 N := by
  rw [← Nero.e] at hn
  exact Chen89.standard hn (by norm_num) (positive_count hn he)


/- Transfer only the old rejected rows that still pass the new cutoff.
The two losses below are disjoint, before taking any cardinalities. -/
def outside (N : ℕ) := B89N05.composites N \ domain N
def overlap (N : ℕ) := B89N05.composites N ∩ domain N
def lost (N : ℕ) := (overlap N).filter fun x => test N x ≠ 1
def kept (N : ℕ) := (overlap N).filter fun x => test N x = 1
def losses (N : ℕ) := ((outside N).card:ℝ) + (lost N).card

theorem old_partition (N : ℕ) :
    ((B89N05.composites N).card:ℝ) = losses N + (kept N).card := by
  have h : (outside N).card + (overlap N).card = (B89N05.composites N).card := by
    exact card_sdiff_add_card_inter _ _
  have h' : (kept N).card + (lost N).card = (overlap N).card :=
    card_filter_add_card_filter_not (fun x => test N x = 1)
  unfold losses
  rw [← h,← h']
  push_cast
  ring

theorem overlap_failed (N : ℕ) : overlap N ⊆ failed N := by
  intro x hx
  obtain ⟨hc,hr⟩ := mem_inter.mp hx
  obtain ⟨ho,hn⟩ := mem_sdiff.mp (mem_filter.mp hc).1
  exact mem_sdiff.mpr ⟨hr,fun hp => hn (mem_filter.mpr ⟨ho,(mem_filter.mp hp).2⟩)⟩

theorem kept_bound (N : ℕ) :
    ((kept N).card:ℝ) ≤ ((composites N).card:ℝ) + falsePlus N := by
  have hs : kept N ⊆ failed N := Subset.trans (filter_subset _ _) (overlap_failed N)
  have hm : (kept N).filter (fun x => ¬plus (rem N x)) ⊆ composites N := by
    intro x hx
    obtain ⟨hk,hneg⟩ := mem_filter.mp hx
    obtain ⟨ho,ht⟩ := mem_filter.mp hk
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hs hk,hneg,ht⟩,
      (mem_filter.mp (mem_inter.mp ho).1).2.1⟩
  have hp : (((kept N).filter fun x => plus (rem N x)).card:ℝ) ≤ falsePlus N := by
    rw [← sum_boole,falsePlus]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs (fun x _ _ => by
      split; exacts [test_nn _ _,le_rfl]))
    exact sum_le_sum fun x hx => by rw [(mem_filter.mp hx).2]
  have h := card_filter_add_card_filter_not (s:=kept N) (fun x => plus (rem N x))
  rw [← h,Nat.cast_add,add_comm]
  exact add_le_add (Nat.cast_le.mpr (card_le_card hm)) hp

/-- Deduct the old excess, both support losses and the positive phase.
The remaining old mass can be charged to actual composite minus rows. -/
theorem transfer_waste (N : ℕ) :
    B89N05.waste N - (B89N05.waste N - ((B89N05.composites N).card:ℝ)) -
      losses N - falsePlus N ≤ ((composites N).card:ℝ) := by
  linarith only [old_partition N,kept_bound N]

theorem transferred (hn : threshold ≤ N) (he : Even N) :
    0.00000000010028 * H N ≤ ((composites N).card:ℝ) + falsePlus N + losses N := by
  linarith only [old_partition N,kept_bound N,A90N03.composites_floor hn he]

theorem old_wave (hn : threshold ≤ N) (he : Even N) :
    pairWave N 4 + 0.00000000010028 * H N ≤
      3 * primeMass N + 4 * falsePlus N + losses N := by
  linarith only [signed hn,transferred hn he,(boundary hn).1]

/-- The signed test is strictly harder to pass after removing all
positive rejected rows. This implication keeps the minus payment once. -/
theorem barrier (hn : threshold ≤ N) (he : Even N)
    (hd : (D b170 N:ℝ) ≤ (3439258:ℝ)/10^12 * H N) :
    0.388799613559136364066 * H N + 16/3 * A78N17.plus00 N +
      unused N + falsePlus N + ((composites N).card:ℝ) < 3 * primeMass N := by
  have h := obstruction hn he hd
  unfold correction at h
  linarith only [h,signed hn,(boundary hn).1]

private theorem length_power (y : ℝ) (hy : 0 ≤ y) (l : List ℕ)
    (h : ∀ r ∈ l, y ≤ (r:ℝ)) : y ^ l.length ≤ (l.prod:ℝ) := by
  induction l with
  | nil => simp
  | cons r l ih =>
    rw [List.length_cons,pow_succ',List.prod_cons,Nat.cast_mul]
    exact mul_le_mul (h r (by simp)) (ih (fun a ha => h a (by simp [ha])))
      (pow_nonneg hy _) (Nat.cast_nonneg _)

theorem cap (hn : threshold ≤ N) {x : ℕ × ℕ} (hx : x ∈ domain N)
    (ht : test N x = 1) : (rem N x).primeFactorsList.length ≤ 6 := by
  have hN : (1:ℝ) < N := by exact_mod_cast (above hn)
  have hp := zero_lt_one.trans hN
  have hl := log_pos hN
  let c : ℝ := 0.16666666666666666666
  have hq : ∀ r ∈ (rem N x).primeFactorsList, (N:ℝ)^c ≤ (r:ℝ) := by
    intro r hr
    obtain ⟨pr,hd,_⟩ := Nat.mem_primeFactors.mp
      (Nat.mem_primeFactors_iff_mem_primeFactorsList.mpr hr)
    by_contra! hsmall
    have hv : r < N := Nat.cast_lt.mp (hsmall.trans_le
      ((rpow_le_rpow_of_exponent_le hN.le (by norm_num [c] : c ≤ 1)).trans_eq (rpow_one _)))
    have hlog := log_lt_log (Nat.cast_pos.mpr pr.pos) hsmall
    rw [log_rpow hp] at hlog
    have hnd : ¬r ∣ N := by
      intro h
      have ha := Nat.dvd_sub h hd
      unfold rem at ha
      rw [Nat.sub_sub_self (mem_filter.mp hx).2] at ha
      have hbig : ∀ t ∈ band N, ¬r ∣ t := by
        intro t ht' hd'
        have heq := (Nat.prime_dvd_prime_iff_eq pr (mem_filter.mp ht').2.1).mp hd'
        have hle := rpow_le_rpow_of_exponent_le hN.le (by norm_num [edge,c] : c ≤ edge)
        exact (hsmall.trans_le hle).not_ge (heq.symm ▸ (mem_filter.mp ht').2.2.le)
      obtain ⟨h₁,h₂⟩ := mem_product.mp (mem_filter.mp hx).1
      exact (pr.dvd_mul.mp ha).elim (hbig _ h₁) (hbig _ h₂)
    have hi : r ∈ cutPrimes N := mem_filter.mpr
      ⟨mem_filter.mpr ⟨mem_range.mpr hv,pr⟩,(div_lt_iff₀ hl).mpr hlog,hnd⟩
    have hfail : ¬ ∀ r ∈ cutPrimes N, ¬ r ∣ rem N x := fun h => h r hi hd
    simp [test,siftInd,hfail] at ht
  by_cases hz : rem N x = 0
  · simp [hz]
  have hu := length_power _ (rpow_pos_of_pos hp c).le _ hq
  rw [Nat.prod_primeFactorsList hz] at hu
  have hm : (rem N x:ℝ) ≤ N := Nat.cast_le.mpr (Nat.sub_le _ _)
  by_contra! hh
  have ha : ((N:ℝ)^c)^7 ≤ N := (pow_le_pow_right₀
    (one_le_rpow hN.le (by norm_num [c] : 0 ≤ c)) (show 7 ≤ _ from hh)).trans (hu.trans hm)
  rw [← rpow_mul_natCast hp.le] at ha
  exact (not_le_of_gt ((rpow_one (N:ℝ)).symm.trans_lt
    (rpow_lt_rpow_of_exponent_lt hN (by norm_num [c])))) ha

def fives (N : ℕ) := (failed N).filter fun x =>
  (rem N x).primeFactorsList.length = 5 ∧ test N x = 1

theorem falsePlus_eq (hn : threshold ≤ N) : falsePlus N = ((fives N).card:ℝ) := by
  rw [falsePlus,fives,← sum_boole]
  refine sum_congr rfl fun x hx => ?_
  by_cases ht : test N x = 1
  · have h := cap hn (mem_sdiff.mp hx).1 ht
    have hne : (rem N x).primeFactorsList.length ≠ 1 := by
      intro h1
      obtain ⟨r,hr⟩ := List.length_eq_one_iff.mp h1
      have hz : rem N x ≠ 0 := by intro heq; simp [heq] at hr
      have hprod := Nat.prod_primeFactorsList hz
      have pr := Nat.prime_of_mem_primeFactorsList (show r ∈ (rem N x).primeFactorsList by simp [hr])
      rw [hr,List.prod_singleton] at hprod
      exact (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨(mem_sdiff.mp hx).1,hprod ▸ pr⟩)
    have heq : plus (rem N x) ↔ (rem N x).primeFactorsList.length = 5 := by
      unfold plus
      omega
    simp [ht,heq]
  have hz : test N x = 0 := by unfold test siftInd at ht ⊢; split <;> simp_all
  simp [hz]

theorem five_barrier (hn : threshold ≤ N) (he : Even N)
    (hd : (D b170 N:ℝ) ≤ (3439258:ℝ)/10^12 * H N) :
    0.388799613559136364066 * H N + 16/3 * A78N17.plus00 N + unused N +
      4 * ((fives N).card:ℝ) < pairWave N 4 := by
  have h := obstruction hn he hd
  unfold correction at h
  rw [falsePlus_eq hn] at h
  linarith only [h]

/-- Direct count with the five-factor excess retained, at the original b. -/
theorem anchor (hn : threshold ≤ N) (he : Even N) :
    0.048603390952892045508 * H N + 2/3 * A78N17.plus00 N +
      unused N / 8 + ((fives N).card:ℝ) / 2 <
      (D b170 N:ℝ) + pairWave N 4 / 8 := by
  have h := Anchor90.signed hn he
  rw [P01.split b170,Nat.cast_add] at h
  have h' := adjusted hn he
  rw [correction,falsePlus_eq hn] at h'
  linarith only [h,h',P13.hpos (above hn)]

theorem count_original_scale (hn : threshold ≤ N) (he : Even N) :
    0.0000034392580191 * H N < (D 0.90915067066516178 N:ℝ) := by
  linarith only [count hn he,A78N17.plus_nonneg N,A90N09.refund_nn hn 0.476206872843832262233]

theorem one_plus_1p90915067066516178 (N : ℕ) (he : Even N)
    (hn : GoldbachBelowTwo.E 7 14000 ≤ N) : GoldbachBelowTwo.LiLiu 0.90915067066516178 N := by
  rw [← Nero.e] at hn
  exact Chen89.standard hn (by norm_num) (count_original_scale hn he)

#print axioms anchor
#print axioms one_plus_1p90915067066516178
#print axioms five_barrier
#print axioms composite_trade
#print axioms net_signed
#print axioms old_wave
#print axioms explicit_count
#print axioms one_plus_1p90915027981477908
end Article169.B90N03
