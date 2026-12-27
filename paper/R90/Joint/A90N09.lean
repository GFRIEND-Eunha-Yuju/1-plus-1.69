import A86N10
import Fine89
import Tight89

/-! R90 task 09. Use the inequality on the complementary prime before switching. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 65536
open scoped Classical
namespace Article169.A90N09
open Finset Real
open A88N05 (abovePrimes survivors)
variable {N : ℕ}

/-- The off-diagonal rows inject into the bad complement count, with no diagonal cost. -/
theorem off_le_bad (N : ℕ) : OffDiagonal.count N ≤ B b170 N := by
  let S := (Q02.pairs N).filter fun x ↦ x.1 < x.2
  have hc : S.card = OffDiagonal.count N := Q16.offDiag_card N
  have hi : Set.InjOn (C86N05.rem N) (↑S) := by
    rintro ⟨p,q⟩ hx ⟨r,t⟩ hy e
    obtain ⟨hpq',hpq,hm,_⟩ := mem_filter.mp (mem_filter.mp hx).1
    obtain ⟨hrt',hrt,hn,_⟩ := mem_filter.mp (mem_filter.mp hy).1
    obtain ⟨hp',hq'⟩ := mem_product.mp hpq'
    obtain ⟨hr',ht'⟩ := mem_product.mp hrt'
    have hp := (mem_filter.mp hp').2
    have hq := (mem_filter.mp hq').2
    have hr := (mem_filter.mp hr').2
    have ht := (mem_filter.mp ht').2
    change N-p*q = N-r*t at e
    change p*q < N at hm
    change r*t < N at hn
    have he : p*q = r*t := by omega
    have hpr : p = r := by
      apply le_antisymm
      · have hd : r ∣ p*q := he.symm ▸ dvd_mul_right r t
        rcases hr.dvd_mul.mp hd with h|h
        · exact ((Nat.prime_dvd_prime_iff_eq hr hp).mp h).symm.le
        exact hpq.trans ((Nat.prime_dvd_prime_iff_eq hr hq).mp h).symm.le
      have hd : p ∣ r*t := he ▸ dvd_mul_right p q
      rcases hp.dvd_mul.mp hd with h|h
      · exact ((Nat.prime_dvd_prime_iff_eq hp hr).mp h).symm.le
      exact hrt.trans ((Nat.prime_dvd_prime_iff_eq hp ht).mp h).symm.le
    subst r
    exact Prod.ext rfl (Nat.mul_left_cancel hp.pos he)
  have hs : S.image (C86N05.rem N) ⊆ (primes N).filter (fun p ↦ Bad b170 (N-p)) := by
    intro p hp
    obtain ⟨⟨m,t⟩,hx,rfl⟩ := mem_image.mp hp
    obtain ⟨hmt,hle,hm,hp,hbad,_⟩ := mem_filter.mp (mem_filter.mp hx).1
    obtain ⟨hm',ht'⟩ := mem_product.mp hmt
    have pm := (mem_filter.mp hm').2
    have pt := (mem_filter.mp ht').2
    change m*t < N at hm
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr ?_,hp⟩,m,t,pm,pt,hle,?_,hbad⟩
    · exact Nat.sub_lt (Nat.zero_lt_of_lt hm) (Nat.mul_pos pm.pos pt.pos)
    · exact Nat.sub_sub_self hm.le
  rw [← hc, ← card_image_of_injOn hi]
  exact card_le_card hs

def edge : ℝ := 0.411764013840016282372

theorem edge_log : log ((1-edge)/edge) ≤ 0.356677801085671162198 := by
  unfold edge
  have h := Real.sum_range_sub_log_div_le (x := 1-2*0.411764013840016282372) (by norm_num) 16
  norm_num [sum_range_succ] at h ⊢
  linarith only [(abs_le.mp h).2]


/- Adapted from B89N05, lines 18–102, 210–272, 313–807 and 994–1286.
Rebuild the signed exceptional response and the product distribution at the
new level. The presieve costs at most 10^(-20) in the exponent by A86N10.pre.
The paired density retains the cancellation of exp(γ). -/
namespace Joint
set_option maxHeartbeats 6500000
open private Article169.A86N10.pre from A86N10
open Finset Real Wider51 LeanLab.PNTPort BV
open A80N05 (Pair active low packet atMod in_packet)
open Product85 (U w mask region twist onAP proj smooth survivors)
open Product86 (exceptionSet)
variable {N q d : ℕ}

def Q (N : ℕ) := ⌊(N:ℝ)^(0.49999999999999999999:ℝ)⌋₊
def moduli (N : ℕ) := ((Icc 1 (Q N)).filter (fun q => q.Coprime N)).filter (smooth N)
def conductors (N : ℕ) := (packet (Q N)).filter fun p => p.1.Coprime N

theorem limits (hn : threshold ≤ N) :
    U N ≤ (capN N:ℝ) ∧ capN N ≤ Q N ∧ Q N ≤ capN (N^2) ∧ (Q N:ℝ) ≤ √N / U N := by
  have hL := Sector.at_tower hn
  have hN : (1:ℝ) < N := by exact_mod_cast (above hn)
  have hn0 := zero_lt_one.trans hN
  have hl := log_pos hN
  have hu := Product85.sizeU hn
  have hu0 := zero_lt_one.trans_le hu
  have h : log (U N) ≤ 0.000000000000000000009 * log N := by
    have hx := log_le_sub_one_of_pos (show 0 < log N / 10^30 by positivity)
    rw [log_div hl.ne' (by positivity),log_pow] at hx
    unfold U
    rw [log_mul (by positivity) (by positivity),log_pow,log_pow]
    norm_num only [Nat.cast_ofNat] at hx ⊢
    linarith only [hx,K15.huge hn,log_le_sub_one_of_pos (show (0:ℝ)<10 by norm_num)]
  have hq : 2 * U N ≤ (N:ℝ)^(0.4999:ℝ) := by
    rw [← log_le_log_iff (by positivity) (by positivity),log_mul (by norm_num) hu0.ne',log_rpow hn0]
    linarith only [h,hL,log_two_lt_d9]
  refine ⟨?_,Nat.floor_mono (rpow_le_rpow_of_exponent_le hN.le (by norm_num)),?_,?_⟩
  · unfold capN
    linarith only [hq,hu,Nat.lt_floor_add_one ((N:ℝ)^(0.4999:ℝ))]
  · apply Nat.floor_mono
    rw [Nat.cast_pow,← rpow_natCast_mul hn0.le]
    exact rpow_le_rpow_of_exponent_le hN.le (by norm_num)
  refine (Nat.floor_le (by positivity : 0 ≤ (N:ℝ)^(0.49999999999999999999:ℝ))).trans ?_
  rw [← log_le_log_iff (by positivity) (by positivity),log_rpow hn0,
    log_div (by positivity) hu0.ne',log_sqrt hn0.le]
  linarith only [h,hl]

/-- The old estimate at N^2 is applied only to a positive totient sum. -/
theorem divisor_cost (hn : threshold ≤ N) (he : Even N) (hd : 0 < d) :
    ∑ q ∈ (moduli N).filter (fun q => d ∣ q), (q.totient:ℝ)⁻¹ ≤
      log N * (d.totient:ℝ)⁻¹ := by
  have hsub : (moduli N).filter (fun q => d ∣ q) ⊆ A76N12.multiples (N^2) d := by
    intro q hq
    obtain ⟨hq,hdq⟩ := mem_filter.mp hq
    obtain ⟨hq,hc⟩ := mem_filter.mp (mem_filter.mp hq).1
    obtain ⟨h1,h2⟩ := mem_Icc.mp hq
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr
      ⟨h1,h2.trans (limits hn).2.2.1⟩,hc.pow_right 2⟩,hdq⟩
  refine (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans
    ((A78N12.multiple_phi (hn.trans (Nat.le_self_pow (by decide : 2 ≠ 0) N))
      (he.pow_of_ne_zero (by decide)) hd).trans ?_)
  rw [Nat.cast_pow,log_pow]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  norm_num
  linarith only [log_natCast_nonneg N]

theorem weights (hn : threshold ≤ N) (he : Even N) (F : Pair → ℝ) (hF : ∀ p, 0 ≤ F p) :
    (∑ q ∈ moduli N, (q.totient:ℝ)⁻¹ * ∑ p ∈ atMod (Q N) q, F p) ≤
      log N * ∑ p ∈ conductors N, F p / p.1.totient := by
  have hid (q : ℕ) (hq : q ∈ moduli N) : atMod (Q N) q =
      (packet (Q N)).filter fun p => p.1.Coprime N ∧ p.1 ∣ q := by
    ext p
    simp only [atMod,mem_filter]
    exact ⟨fun h => ⟨h.1,Nat.Coprime.of_dvd_left h.2 (mem_filter.mp (mem_filter.mp hq).1).2,h.2⟩,
      fun h => ⟨h.1,h.2.2⟩⟩
  refine le_trans (le_of_eq (sum_congr rfl fun q hq =>
    congrArg (fun t : Finset Pair => (q.totient:ℝ)⁻¹ * ∑ p ∈ t, F p) (hid q hq))) ?_
  rw [BV.sum_swap_filter (moduli N) (packet (Q N)) (fun p => p.1.Coprime N)
    (fun p q => p.1 ∣ q) (fun q => (q.totient:ℝ)⁻¹) F,mul_sum]
  refine sum_le_sum fun p hp => ?_
  have hd : 0 < p.1 := lt_of_lt_of_le (by decide) (in_packet.mp (mem_filter.mp hp).1).1
  exact (mul_le_mul_of_nonneg_left (divisor_cost hn he hd) (hF p)).trans_eq
    (by rw [div_eq_mul_inv]; ring)

theorem low_eq (hn : threshold ≤ N) :
    (conductors N).filter (fun p => (p.1:ℝ) ≤ U N) = low N N := by
  ext p
  unfold conductors low active
  rw [mem_filter,mem_filter,in_packet,mem_filter,mem_filter,in_packet]
  obtain ⟨hl,hu,_⟩ := limits hn
  exact ⟨fun ⟨⟨⟨h,_,i⟩,c⟩,b⟩ => ⟨⟨⟨h,Nat.cast_le.mp (b.trans hl),i⟩,c⟩,b⟩,
    fun ⟨⟨⟨h,h',i⟩,c⟩,b⟩ => ⟨⟨⟨h,h'.trans hu,i⟩,c⟩,b⟩⟩

open private Article169.A86N20.log_large from A86N20
section Rosser
open GoldbachBelowTwo.Sieve GoldbachBelowTwo.Sieve.Linear
  GoldbachBelowTwo.Lower170 GoldbachBelowTwo.Lower170.Wire
attribute [local irreducible] Mertens52.start Mertens52.eps

open Product85 (smooth_of_factors)
variable {x : ℕ × ℕ}

def payment (N : ℕ) (a : ℕ → ℝ) (p : ℕ × ℕ) :=
  ∑ q ∈ moduli N, if (N : ZMod q) = ((p.1*p.2:ℕ):ZMod q) then a q else 0
def cutPrimes (N : ℕ) := Sift.small N 0.16666666666666666666
def z (N : ℕ) := ⌊Core53.z N 0.16666666666666666666⌋₊
def radius (N : ℕ) : ℝ := (N:ℝ) ^ (0.49999999999999999998:ℝ)
def weight (N : ℕ) := Kernel53.coeff true N 0.16666666666666666666 (radius N)
def factors (N : ℕ) := (Sift.modulus (cutPrimes N)).divisors

private theorem large (hn : threshold ≤ N) : (1:ℝ) < N := by
  exact_mod_cast (show 1 < N from above hn)

theorem level_eq (hn : threshold ≤ N) :
    Kernel53.level N 0.16666666666666666666 (radius N) = radius N :=
  max_eq_right (rpow_le_rpow_of_exponent_le (large hn).le
    (by norm_num : (0.16666666666666666666:ℝ) ≤ 0.49999999999999999998))

theorem unit (N q : ℕ) : |weight N q| ≤ 1 := T05.coeff_abs _ _ _ _ _

theorem support (hn : threshold ≤ N) (hw : weight N q ≠ 0) :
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

theorem transfer (hn : threshold ≤ N) (f : ℕ → ℝ) (hz : ∀ q, weight N q = 0 → f q = 0) :
    ∑ q ∈ moduli N, f q = ∑ q ∈ factors N, f q := by
  let s := (factors N).filter fun q ↦ weight N q ≠ 0
  have hl : s ⊆ moduli N := fun q h ↦ (support hn (mem_filter.mp h).2).1
  have hr : s ⊆ factors N := filter_subset _ _
  have ht : ∀ q, q ∉ s → f q = 0 := fun q h ↦ hz q (by
    by_contra hw
    exact h (mem_filter.mpr ⟨(T05.coeff_support hw).1,hw⟩))
  exact (sum_subset hl (fun q _ ↦ ht q)).symm.trans (sum_subset hr (fun q _ ↦ ht q))

def mass (N : ℕ) := ∑ q ∈ moduli N, weight N q / (q.totient:ℝ)

theorem mass_eq (hn : threshold ≤ N) :
    mass N = wDensity (cutPrimes N) Decomp.gShift (weight N) := by
  unfold mass
  rw [transfer hn _ (fun q h ↦ by rw [h,zero_div]),wDensity]
  refine sum_congr rfl fun q hq ↦ ?_
  by_cases hw : weight N q = 0
  · rw [hw,zero_div,zero_mul]
  rw [S09.gMul_gShift (support hn hw).2.1,one_div,div_eq_mul_inv]

theorem factor_le (hn : threshold ≤ N) :
    Kernel53.factor true N 0.16666666666666666666 (radius N) ≤ cBuchstab / 3 + 1 / 10^24 := by
  have hp := zero_lt_one.trans (large hn)
  have hl := log_pos (large hn)
  have hs : log (Kernel53.level N 0.16666666666666666666 (radius N)) / log (Core53.z N 0.16666666666666666666) = 3 := by
    rw [level_eq hn, radius, Core53.z, log_rpow hp, log_rpow hp, mul_div_mul_right _ _ hl.ne']
    norm_num
  simp only [Kernel53.factor,ite_true,hs]
  rw [buchstabF_on_zero_three _ (by norm_num) (by norm_num), S12.preGen_error]
  have heps := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 10^24)
    (pow_le_pow_right₀ (by norm_num) (by decide : 24 ≤ 9995))
  exact add_le_add le_rfl heps

theorem mass_bound (hn : threshold ≤ N) (he : Even N) :
    mass N ≤ 8.000000000000000015 * CN N / log N := by
  rw [mass_eq hn]
  have hl := log_pos (large hn)
  have hc : (0.01:ℝ) ≤ 0.16666666666666666666 := by norm_num
  have hd := BD10.density_upper hn he hc (by norm_num)
  have hpair := A86N10.paired_density hn he hc (by norm_num)
  have hp := Sift.positive_density he 0.16666666666666666666
  refine (BL05.upper_density hn he (by norm_num : (0:ℝ) < 0.16666666666666666666) (radius N)).2.trans ?_
  refine (mul_le_mul_of_nonneg_left (factor_le hn) hp.le).trans ?_
  apply (le_div_iff₀ hl).mpr
  linarith only [hpair,hd,Sector.cn N]
theorem mass_pos (hn : threshold ≤ N) (he : Even N) : 0 < mass N := by
  rw [mass_eq hn]
  exact (Sift.positive_density he 0.16666666666666666666).trans_le
    (BL05.upper_density hn he (by norm_num : (0:ℝ) < 0.16666666666666666666) (radius N)).1
/-! Group the signed small-conductor term *before* taking absolute values.
For a squarefree conductor d with prime set T the multiplier is the signed
Euler average below. Replacing an absent-prime probability 1-g by -g
annihilates the moduli not divisible by that prime. -/
open Decomp (gShift)
open Sift (modulus)
variable {T U : Finset ℕ} {p : ℕ}

def response (N d : ℕ) :=
  ∑ q ∈ moduli N, if d ∣ q then weight N q / (q.totient:ℝ) else 0

def absent (T : Finset ℕ) (p : ℕ) := if p ∈ T then -gShift p else 1 - gShift p
def prob (N : ℕ) (T U : Finset ℕ) :=
  (∏ p ∈ U, gShift p) * ∏ p ∈ cutPrimes N \ U, absent T p
def payoff (N : ℕ) (U : Finset ℕ) := wSum (cutPrimes N) (weight N) (modulus U)
def ratio (T : Finset ℕ) := ∏ p ∈ T, (-1:ℝ) / ((p:ℝ)-2)

theorem response_zero (hd : d ∉ factors N) : response N d = 0 := by
  apply sum_eq_zero
  intro q hq
  by_cases hw : weight N q = 0
  · simp [hw]
  refine ite_eq_right fun h ↦ hd ?_
  have hm := Nat.mem_divisors.mp (T05.coeff_support hw).1
  exact Nat.mem_divisors.mpr ⟨dvd_trans h hm.1,hm.2⟩

private theorem factor_sub (hq : q ∈ factors N) : q.primeFactors ⊆ cutPrimes N := by
  obtain ⟨hd,hne⟩ := Nat.mem_divisors.mp hq
  have h := Nat.primeFactors_mono hd hne
  rw [show (modulus (cutPrimes N)).primeFactors = cutPrimes N from
    Nat.primeFactors_prod (Sift.is_prime N _)] at h
  exact h

private theorem recover (hq : q ∈ factors N) : modulus q.primeFactors = q := by
  have hs := Nat.squarefree_prod_primeFactors (modulus (cutPrimes N))
  rw [show (modulus (cutPrimes N)).primeFactors = cutPrimes N from
    Nat.primeFactors_prod (Sift.is_prime N _)] at hs
  exact Nat.prod_primeFactors_of_squarefree (hs.squarefree_of_dvd (Nat.mem_divisors.mp hq).1)

/-- A signed version of the independent divisibility average. -/
theorem signed_divisibility (hd : d ∈ factors N) (hq : q ∈ factors N) :
    (if d ∣ q then gMul gShift q else 0) =
    ∑ U ∈ (cutPrimes N).powerset, if q ∣ modulus U then prob N d.primeFactors U else 0 := by
  have hs := factor_sub hq
  have hfil : (cutPrimes N).filter (· ∈ q.primeFactors) = q.primeFactors :=
    by ext p; exact mem_filter.trans ⟨And.right,fun h ↦ ⟨hs h,h⟩⟩
  have hx : (if d ∣ q then gMul gShift q else 0) =
      ∏ p ∈ cutPrimes N, (gShift p + if p ∈ q.primeFactors then 0 else absent d.primeFactors p) := by
    by_cases h : d ∣ q
    · rw [ite_eq_left h,gMul]
      have hsub := Nat.primeFactors_mono h (Nat.pos_of_mem_divisors hq).ne'
      conv_lhs => rw [← hfil,prod_filter]
      refine prod_congr rfl fun p _ ↦ ?_
      by_cases hm : p ∈ q.primeFactors
      · simp [hm]
      simp [hm,absent,show p ∉ d.primeFactors from fun hp ↦ hm (hsub hp)]
    have hn : ¬d.primeFactors ⊆ q.primeFactors := by
      intro hsub
      have hv := prod_dvd_prod_of_subset _ _ (fun p : ℕ ↦ p) hsub
      change modulus d.primeFactors ∣ modulus q.primeFactors at hv
      rw [recover hd,recover hq] at hv
      exact h hv
    obtain ⟨p,hp,ho⟩ := not_subset.mp hn
    rw [ite_eq_right h]
    exact (prod_eq_zero (factor_sub hd hp) (by simp [ho,absent,hp])).symm
  rw [hx,prod_add]
  refine sum_congr rfl fun U hU ↦ ?_
  have hu : ∀ p ∈ U, p.Prime := fun p hp ↦ Sift.is_prime N _ p (mem_powerset.mp hU hp)
  split
  · rename_i h
    have hsub := Nat.primeFactors_mono h (Bridge.prodP_ne_zero hu)
    rw [show (modulus U).primeFactors = U from Nat.primeFactors_prod hu] at hsub
    exact congrArg _ (prod_congr rfl fun p hp ↦ ite_eq_right
      (fun hm ↦ (mem_sdiff.mp hp).2 (hsub hm)))
  · rename_i h
    have hn : ¬q.primeFactors ⊆ U := by
      intro ht
      exact h ((recover hq) ▸ prod_dvd_prod_of_subset _ _ (fun p ↦ p) ht)
    obtain ⟨p,hp,hout⟩ := not_subset.mp hn
    exact mul_eq_zero_of_right _ (prod_eq_zero (mem_sdiff.mpr ⟨hs hp,hout⟩) (ite_eq_left hp))

theorem response_avg (hn : threshold ≤ N) (hd : d ∈ factors N) :
    response N d = ∑ U ∈ (cutPrimes N).powerset, prob N d.primeFactors U * payoff N U := by
  rw [response,transfer hn _ (fun q h ↦ by simp [h])]
  simp only [payoff,wSum,sum_filter,mul_sum]
  rw [sum_comm (s := (cutPrimes N).powerset)]
  refine sum_congr rfl fun q hq ↦ ?_
  have h : (if d ∣ q then weight N q / (q.totient:ℝ) else 0) =
      weight N q * (if d ∣ q then gMul gShift q else 0) := by
    by_cases hw : weight N q = 0
    · simp [hw]
    rw [S09.gMul_gShift (support hn hw).2.1]
    split <;> ring
  rw [h,signed_divisibility hd hq,mul_sum]
  refine sum_congr rfl fun U _ ↦ ?_
  split <;> simp [mul_comm]

theorem payoff_nonneg (hn : threshold ≤ N) (U : Finset ℕ) : 0 ≤ payoff N U := by
  have hD : 1 < Kernel53.level N 0.16666666666666666666 (radius N) :=
    ((S10.z_gt_one_iff hn).mpr (by norm_num : (0:ℝ) < 0.16666666666666666666)).trans_le (le_max_left _ _)
  exact le_trans (by unfold siftInd; split <;> norm_num)
    ((upperWeights_riLam_split (primeSplit_filter (Sift.is_prime N 0.16666666666666666666) Mertens52.start)
      (filter_union_split Mertens52.start) hD).upper (modulus U))

theorem mass_avg (hn : threshold ≤ N) :
    mass N = ∑ U ∈ (cutPrimes N).powerset, prob N ∅ U * payoff N U := by
  have h1 : 1 ∈ factors N := Nat.mem_divisors.mpr ⟨one_dvd _,
    Bridge.prodP_ne_zero (Sift.is_prime N _)⟩
  simpa [response,mass] using response_avg hn h1

theorem payoff_empty (N : ℕ) : payoff N ∅ = 1 := by
  have hp : ∀ p ∈ cutPrimes N, p.Prime := Sift.is_prime N 0.16666666666666666666
  rw [payoff,Bridge.wSum_eq_sum_divisors_gcd hp]
  simp [modulus,weight,T06.coeff_upper_one]

theorem payoff_pre (hU : U ∈ (cutPrimes N).powerset)
    (hp : p ∈ U) (ht : p < Mertens52.start) : payoff N U = 0 := by
  have hP : ∀ p ∈ cutPrimes N, p.Prime := Sift.is_prime N _
  have hs := mem_powerset.mp hU
  have hu : ∀ p ∈ U, p.Prime := fun p h ↦ hP p (hs h)
  have hne : modulus U ≠ 0 := Bridge.prodP_ne_zero hu
  have hg : Nat.gcd (modulus U) (∏ p ∈ cutPrimes N, p) = modulus U :=
    Nat.gcd_eq_left (prod_dvd_prod_of_subset _ _ _ hs)
  have hn : (cutPrimes N).filter (· < Mertens52.start) ∩
      (modulus U).primeFactors ≠ ∅ := by
    rw [show (modulus U).primeFactors = U from Nat.primeFactors_prod hu]
    exact nonempty_iff_ne_empty.mp ⟨p,mem_inter.mpr ⟨mem_filter.mpr ⟨hs hp,ht⟩,hp⟩⟩
  rw [payoff,Bridge.wSum_eq_sum_divisors_gcd hP,hg]
  change (∑ q ∈ (modulus U).divisors, riLam
    ((cutPrimes N).filter (· < Mertens52.start))
    ((cutPrimes N).filter (fun p ↦ ¬p < Mertens52.start))
    (DPlus (Kernel53.level N 0.16666666666666666666 (radius N))) q) = _
  rw [riLam_divSum (primeSplit_filter hP Mertens52.start) hne,
    sum_powerset_neg_one_real,ite_eq_right hn,zero_mul]

private theorem three (he : Even N) (hp : p ∈ cutPrimes N) : (3:ℝ) ≤ p := by
  have hne : 2 ≠ p := fun h ↦ (mem_filter.mp hp).2.2 (h ▸ even_iff_two_dvd.mp he)
  exact_mod_cast (show 3 ≤ p from (Sift.is_prime N _ _ hp).two_le.lt_of_ne hne)

theorem prob_split (he : Even N) (ht : T ⊆ cutPrimes N) (U : Finset ℕ) :
    prob N T U = prob N ∅ U * ratio (T \ U) := by
  have hfil : (cutPrimes N \ U).filter (· ∈ T) = T \ U := by
    ext p
    simp only [mem_filter,mem_sdiff]
    exact ⟨fun h ↦ ⟨h.2,h.1.2⟩,fun h ↦ ⟨⟨ht h.1,h.2⟩,h.1⟩⟩
  rw [prob,prob,ratio,← hfil,prod_filter,mul_assoc,← prod_mul_distrib]
  refine congrArg _ (prod_congr rfl fun p hp ↦ ?_)
  by_cases h : p ∈ T
  · have h3 := three he (mem_sdiff.mp hp).1
    have h1 : (p:ℝ)-1 ≠ 0 := by linarith only [h3]
    have h2 : (p:ℝ)-2 ≠ 0 := by linarith only [h3]
    simp only [absent,h,ite_true,notMem_empty,ite_false,gShift]
    field_simp
    ring
  simp [absent,h]

theorem prob_nonneg (he : Even N) (hU : U ∈ (cutPrimes N).powerset) :
    0 ≤ prob N ∅ U := by
  refine mul_nonneg (prod_nonneg fun p hp ↦
    (S10.small_gShift he (mem_powerset.mp hU hp)).2.1) ?_
  refine prod_nonneg fun p hp ↦ ?_
  simpa [absent] using sub_nonneg.mpr (S10.small_gShift he (mem_sdiff.mp hp).1).2.2.le

theorem ratio_le (he : Even N) (ht : T ⊆ cutPrimes N) : |ratio T| ≤ 1 := by
  rw [ratio,abs_prod]
  apply prod_le_one₀ (fun _ _ ↦ abs_nonneg _)
  intro p hp
  have h3 := three he (ht hp)
  have h : (1:ℝ) ≤ p-2 := by linarith only [h3]
  rw [abs_div,abs_of_pos (zero_lt_one.trans_le h),abs_neg,abs_one]
  exact div_le_one_of_le₀ h (zero_le_one.trans h)

theorem response_exact (hn : threshold ≤ N) (he : Even N) (hd : d ∈ factors N)
    (hpre : ∀ p ∈ d.primeFactors, p < Mertens52.start) :
    response N d = mass N * ratio d.primeFactors := by
  rw [response_avg hn hd,mass_avg hn,sum_mul]
  refine sum_congr rfl fun U hU ↦ ?_
  by_cases hh : Disjoint d.primeFactors U
  · rw [prob_split he (factor_sub hd),sdiff_eq_self_of_disjoint hh]
    ring
  obtain ⟨p,hp,hp'⟩ := not_disjoint_iff.mp hh
  rw [payoff_pre hU hp' (hpre p hp),mul_zero,mul_zero,zero_mul]
def pre (d : ℕ) : Prop := ∀ p ∈ d.primeFactors, p < Mertens52.start

open private Article169.Ux04.divisibility from Route54.U04
variable {k : ℕ} {S : Finset ℕ}
def K : ℝ := 10^100
def amp (k p : ℕ) : ℝ := if k = p then K else 1
def raised (k p : ℕ) := amp k p * gShift p
def measure (N k : ℕ) (U : Finset ℕ) :=
  (∏ p ∈ U, raised k p) * ∏ p ∈ cutPrimes N \ U, (1 - raised k p)

private theorem start_large : 10^110 ≤ Mertens52.start := by
  unfold Mertens52.start
  have h (j : ℕ) (hj : 110 ≤ j) : 10^110 ≤ E 1 j := by
    rw [E_one]
    exact Nat.pow_le_pow_right (by decide) hj
  exact (h 10000 (by decide)).trans ((P20.steps 10000 (by decide)).monotone (by decide : 1 ≤ 2))

private theorem tiny (hk : Mertens52.start ≤ k) :
    K * gShift k ≤ 1 / 10^8 := by
  have h : (10:ℝ)^110 ≤ k := by exact_mod_cast start_large.trans hk
  rw [K,gShift,← mul_div_assoc,div_le_iff₀ (by linarith only [h] : 0 < (k:ℝ)-1)]
  linarith only [h]

private theorem local_half (he : Even N) (hp : p ∈ cutPrimes N) :
    0 ≤ gShift p ∧ gShift p ≤ 1/2 := by
  have hne : 2 ≠ p := fun h ↦ (mem_filter.mp hp).2.2 (h ▸ even_iff_two_dvd.mp he)
  have h3 : (3:ℝ) ≤ p := by
    exact_mod_cast (show 3 ≤ p from (Sift.is_prime N _ _ hp).two_le.lt_of_ne hne)
  exact ⟨(S10.small_gShift he hp).2.1,one_div_le_one_div_of_le (by norm_num)
    (by linarith only [h3])⟩

theorem raised_bounds (he : Even N) (hk : Mertens52.start ≤ k) (hp : p ∈ cutPrimes N) :
    0 ≤ gShift p ∧ gShift p ≤ raised k p ∧ raised k p ≤ 1/2 := by
  obtain ⟨h0,h1⟩ := local_half he hp
  refine ⟨h0,le_mul_of_one_le_left h0 ?_,?_⟩
  · unfold amp; split <;> norm_num [K]
  by_cases h : k = p
  · subst p
    rw [raised,amp,ite_eq_left rfl]
    exact (tiny hk).trans (by norm_num)
  simpa [raised,amp,h] using h1

theorem local_absent (he : Even N) (hk : Mertens52.start ≤ k) (ht : k ∈ T)
    (hp : p ∈ cutPrimes N) :
    amp k p * |absent T p| ≤ 1 - raised k p := by
  obtain ⟨h0,h1⟩ := local_half he hp
  by_cases h : k = p
  · subst p
    rw [absent,ite_eq_left ht,abs_neg,abs_of_nonneg h0,raised,amp,ite_eq_left rfl]
    linarith only [tiny hk]
  rw [raised,amp,ite_eq_right h,one_mul,one_mul,absent]
  split
  · rw [abs_neg,abs_of_nonneg h0]; linarith only [h1]
  · rw [abs_of_nonneg (by linarith only [h1] : 0 ≤ 1 - gShift p)]

theorem amplify (he : Even N) (hk : Mertens52.start ≤ k) (hP : k ∈ cutPrimes N)
    (ht : k ∈ T) (hU : U ∈ (cutPrimes N).powerset) :
    K * |prob N T U| ≤ measure N k U := by
  have hsub := mem_powerset.mp hU
  have hK : (∏ p ∈ U, amp k p) * (∏ p ∈ cutPrimes N \ U, amp k p) = K := by
    rw [mul_comm,prod_sdiff hsub]
    simp [amp,prod_ite_eq,hP]
  have hg : 0 ≤ ∏ p ∈ U, gShift p :=
    prod_nonneg fun p hp ↦ (local_half he (hsub hp)).1
  have hb : 0 ≤ ∏ p ∈ U, raised k p := prod_nonneg fun p hp ↦ by
    obtain ⟨h0,hle,_⟩ := raised_bounds he hk (hsub hp)
    exact h0.trans hle
  rw [prob,abs_mul,abs_of_nonneg hg,← hK,mul_mul_mul_comm,
    ← prod_mul_distrib,abs_prod,← prod_mul_distrib,measure]
  apply mul_le_mul_of_nonneg_left _ hb
  apply prod_le_prod₀
  · intro p hp
    apply mul_nonneg _ (abs_nonneg _)
    unfold amp; split <;> norm_num [K]
  exact fun p hp ↦ local_absent he hk ht (mem_sdiff.mp hp).1

theorem raised_avg (N k : ℕ) :
    wDensity (cutPrimes N) (raised k) (weight N) =
      ∑ U ∈ (cutPrimes N).powerset, measure N k U * payoff N U := by
  have hp : ∀ p ∈ cutPrimes N, p.Prime := Sift.is_prime N _
  simp only [payoff,wSum,sum_filter,mul_sum]
  rw [sum_comm,wDensity]
  refine sum_congr rfl fun d hd ↦ ?_
  rw [Article169.Ux04.divisibility hp (raised k) hd,mul_sum]
  refine sum_congr rfl fun U _ ↦ ?_
  by_cases h : d ∣ modulus U <;> simp [measure,h,mul_comm]

theorem amplified_response (hn : threshold ≤ N) (he : Even N)
    (hd : d ∈ factors N) (hp : k ∈ d.primeFactors) (hk : Mertens52.start ≤ k) :
    K * |response N d| ≤ wDensity (cutPrimes N) (raised k) (weight N) := by
  have hP : k ∈ cutPrimes N := by
    obtain ⟨hdv,hne⟩ := Nat.mem_divisors.mp hd
    have hsub := Nat.primeFactors_mono hdv hne
    rw [show (modulus (cutPrimes N)).primeFactors = cutPrimes N from
      Nat.primeFactors_prod (Sift.is_prime N _)] at hsub
    exact hsub hp
  rw [response_avg hn hd,raised_avg]
  refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by norm_num [K] : 0 ≤ K)).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun U hU ↦ ?_
  rw [abs_mul,abs_of_nonneg (payoff_nonneg hn U),← mul_assoc]
  exact mul_le_mul_of_nonneg_right (amplify he hk hP hp hU) (payoff_nonneg hn U)

theorem euler_compare (he : Even N) (hk : Mertens52.start ≤ k)
    (hs : S ⊆ cutPrimes N) :
    0 ≤ sieveV (raised k) S ∧ sieveV (raised k) S ≤ sieveV gShift S ∧
      sieveV gShift S ≤ 1.0001 * sieveV (raised k) S := by
  have h0 : ∀ p ∈ S, 0 ≤ 1 - raised k p := by
    intro p hp
    linarith only [(raised_bounds he hk (hs hp)).2.2]
  have hpos : 0 ≤ sieveV (raised k) S := prod_nonneg h0
  refine ⟨hpos,prod_le_prod₀ h0 (fun p hp ↦
    sub_le_sub_left (raised_bounds he hk (hs hp)).2.1 _),?_⟩
  have heq : ∀ p ∈ S, p ≠ k → 1 - gShift p = 1 - raised k p := by
    intro p _ h
    simp [raised,amp,Ne.symm h]
  by_cases hm : k ∈ S
  · unfold sieveV
    rw [← mul_prod_erase _ _ hm,← mul_prod_erase S (fun p ↦ 1 - raised k p) hm,
      prod_congr (s₂ := S.erase k) (f := fun p ↦ 1 - gShift p) rfl
        (fun p hp ↦ heq p (mem_erase.mp hp).2 (mem_erase.mp hp).1),← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (prod_nonneg fun p hp ↦ h0 p (mem_erase.mp hp).2)
    rw [raised,amp,ite_eq_left rfl]
    linarith only [tiny hk,(local_half he (hs hm)).1]
  have eq : sieveV gShift S = sieveV (raised k) S :=
    prod_congr rfl fun p hp ↦ heq p hp (fun e ↦ hm (e ▸ hp))
  rw [eq]
  exact le_mul_of_one_le_left hpos (by norm_num)

private theorem eps_le : Mertens52.eps ≤ 0.0001 := by
  have hu : (10:ℝ)^5 ≤ 10^10000 := pow_le_pow_right₀ (by norm_num) (by decide)
  unfold Mertens52.eps
  exact (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hu).trans (by norm_num)

theorem mertens (he : Even N) (hk : Mertens52.start ≤ k) :
    AllLevelsMertensCond (raised k)
      ((cutPrimes N).filter (fun p ↦ ¬p < Mertens52.start)) (1 + 1/1000) := by
  intro w y hw hy
  let P := (cutPrimes N).filter fun p ↦ ¬p < Mertens52.start
  let S := fun t : ℝ ↦ P.filter fun p : ℕ ↦ (p:ℝ) < t
  have hs (t : ℝ) : S t ⊆ cutPrimes N := (filter_subset _ _).trans (filter_subset _ _)
  have hP : ∀ p ∈ cutPrimes N, p.Prime := Sift.is_prime N _
  have h := PreGen52.condition hP hw hy
  have hl := div_nonneg (log_pos (hw.trans_le hy)).le (log_pos hw).le
  have hc := euler_compare he hk (hs y)
  refine (euler_compare he hk (hs w)).2.1.trans (h.trans ?_)
  refine (mul_le_mul_of_nonneg_left hc.2.2
    (mul_nonneg (add_nonneg zero_le_one Mertens52.eps_nonneg) hl)).trans ?_
  have ht := mul_le_mul_of_nonneg_right eps_le (mul_nonneg hl hc.1)
  change (1+Mertens52.eps) * (log y/log w) * (1.0001 * sieveV (raised k) (S y)) ≤
    (1+1/1000) * (log y/log w) * sieveV (raised k) (S y)
  linarith only [ht,mul_nonneg hl hc.1]

theorem raised_density (hn : threshold ≤ N) (he : Even N) (hk : Mertens52.start ≤ k) :
    wDensity (cutPrimes N) (raised k) (weight N) ≤ 177 * CN N / log N := by
  have hp : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have hl := log_pos hp
  have hP : ∀ p ∈ cutPrimes N, p.Prime := Sift.is_prime N _
  have hz := (S10.z_gt_one_iff hn).mpr (by norm_num : (0:ℝ) < 0.16666666666666666666)
  have hd : Core53.z N 0.16666666666666666666 ≤ Kernel53.level N 0.16666666666666666666 (radius N) := le_max_left _ _
  have hg : ∀ p ∈ cutPrimes N, 0 ≤ raised k p ∧ raised k p ≤ 1 := by
    intro p h
    obtain ⟨h0,hh,hu⟩ := raised_bounds he hk h
    exact ⟨h0.trans hh,hu.trans (by norm_num)⟩
  refine (wDensity_upper_split (primeSplit_filter hP Mertens52.start)
    (filter_union_split Mertens52.start) (raised k) hz hd (by norm_num : (0:ℝ) < 1/1000)
    le_rfl (fun p h ↦ S10.small_lt_z hn (mem_filter.mp h).1) hg (mertens he hk)).trans ?_
  have hs : log (Kernel53.level N 0.16666666666666666666 (radius N)) / log (Core53.z N 0.16666666666666666666) = 3 := by
    rw [level_eq hn,radius,Core53.z,log_rpow (zero_lt_one.trans hp),
      log_rpow (zero_lt_one.trans hp),mul_div_mul_right _ _ hl.ne']
    norm_num
  rw [hs,buchstabF_on_zero_three _ (by norm_num) (by norm_num)]
  have hu : cBuchstab / 3 + 25000 * (1/1000) ≤ 26.19 := by linarith only [BP15.constant_upper]
  have hv := euler_compare he hk (Subset.refl (cutPrimes N))
  have hb := (le_div_iff₀ hl).mpr (BD10.density_upper hn he
    (by norm_num : (0.01:ℝ) ≤ 0.16666666666666666666) (by norm_num))
  refine (mul_le_mul_of_nonneg_left hu hv.1).trans ?_
  refine (mul_le_mul_of_nonneg_right (hv.2.1.trans hb) (by norm_num : (0:ℝ) ≤ 26.19)).trans ?_
  rw [div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ hl.le
  linarith only [Sector.cn N]

private theorem scale_pos (hn : threshold ≤ N) : 0 < CN N / log N :=
  div_pos (lt_trans (by norm_num) (Sector.cn N))
    (log_pos (by exact_mod_cast (show 1 < N from above hn)))

/-- A single unpresieved factor suffices, independently of how many other
primes divide the conductor. -/
theorem response_nonpre (hn : threshold ≤ N) (he : Even N) (h : ¬pre d) :
    |response N d| ≤ (177 / 10^100) * (CN N / log N) := by
  by_cases hd : d ∈ factors N
  · unfold pre at h
    push Not at h
    obtain ⟨k,hp,hk⟩ := h
    have hb := (amplified_response hn he hd hp hk).trans (raised_density hn he hk)
    rw [K,mul_div_assoc] at hb
    rw [div_mul_eq_mul_div,le_div_iff₀ (by norm_num),mul_comm]
    exact hb
  rw [response_zero hd,abs_zero]
  exact mul_nonneg (by norm_num) (scale_pos hn).le

/-- On the presieved branch the exact Euler factor is retained; on the
other branch the amplification removes the former linear sieve excess. -/
theorem response_of_ratio (hn : threshold ≤ N) (he : Even N) {c : ℝ}
    (hc : 177 / 10^100 ≤ 8.000000000000000015 * c)
    (hr : d ∈ factors N → |ratio d.primeFactors| ≤ c) :
    |response N d| ≤ 8.000000000000000015 * c * (CN N / log N) := by
  have hu := mul_le_mul_of_nonneg_right hc (scale_pos hn).le
  by_cases hp : pre d
  · by_cases hd : d ∈ factors N
    · rw [response_exact hn he hd hp,abs_mul,abs_of_pos (mass_pos hn he)]
      have hm := mass_bound hn he
      rw [mul_div_assoc] at hm
      rw [mul_right_comm]
      exact mul_le_mul hm (hr hd) (abs_nonneg _) ((mass_pos hn he).le.trans hm)
    rw [response_zero hd,abs_zero]
    exact le_trans (mul_nonneg (by norm_num) (scale_pos hn).le) hu
  exact (response_nonpre hn he hp).trans hu
theorem ratio_sq (he : Even N) (hd : d ∈ factors N) :
    (d:ℝ) * |ratio d.primeFactors| ^ 2 ≤ 3 := by
  have hs := factor_sub hd
  have h0 := Nat.squarefree_prod_primeFactors (Sift.modulus (cutPrimes N))
  rw [show (Sift.modulus (cutPrimes N)).primeFactors = cutPrimes N from
    Nat.primeFactors_prod (Sift.is_prime N _)] at h0
  have hsf := h0.squarefree_of_dvd (Nat.mem_divisors.mp hd).1
  have id : (d:ℝ) = ∏ p ∈ d.primeFactors, (p:ℝ) := by
    rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hsf]
  unfold ratio
  rw [id, sq_abs, ← prod_pow, ← prod_mul_distrib]
  refine le_trans (Finset.prod_le_prod₀ (g:=fun p : ℕ => if p = 3 then (3:ℝ) else 1)
    (fun p _ => by positivity) ?_) ?_
  · intro p hp
    have hp3 := three he (hs hp)
    by_cases h : p = 3
    · subst p; norm_num
    rw [ite_eq_right h]
    have hprime := Nat.prime_of_mem_primeFactors hp
    have hn4 : p ≠ 4 := by rintro rfl; exact (by decide : ¬ Nat.Prime 4) hprime
    have h3 : 3 ≤ p := by exact_mod_cast hp3
    have h5 : (5:ℝ) ≤ p := by exact_mod_cast (show 5 ≤ p by omega)
    have h2 : 0 < (p:ℝ) - 2 := by linarith
    field_simp
    nlinarith only [h5]
  rw [prod_ite_eq']
  split <;> norm_num

theorem tiny_ratio (he : Even N) (hd : d ∈ factors N) (hh : 10^100 ≤ d) :
    |ratio d.primeFactors| ≤ 1/10^40 := by
  have h1 : (10:ℝ)^100 ≤ d := by exact_mod_cast hh
  have h2 := (mul_le_mul_of_nonneg_right h1 (sq_nonneg _)).trans (ratio_sq he hd)
  nlinarith only [h2,abs_nonneg (ratio d.primeFactors)]

theorem exceptional_mass (hn : threshold ≤ N) (he : Even N) (hh : 10^100 ≤ d) :
    |response N d| ≤ (8.000000000000000015 * (1/10^40)) * CN N / log N := by
  rw [mul_div_assoc]
  exact response_of_ratio hn he (by norm_num) (fun hd => tiny_ratio he hd hh)
#print axioms support
#print axioms mass_bound
#print axioms exceptional_mass
end Rosser
open GoldbachBelowTwo.Sieve GoldbachBelowTwo.Sieve.Linear GoldbachBelowTwo.Lower170 GoldbachBelowTwo.Lower170.Wire
/- Retain the full two-mask switch with the enlarged level.  Only the
unit condition changes, since the new Rosser support has a slightly
higher largest prime.  No independence of the two masks is used. -/
namespace Flex
open C86N05 (first rem)
open A88N05 (PrimeBand)
variable (S B : Finset ℕ)

def Compatible (N : ℕ) : Prop :=
  ∀ q, weight N q ≠ 0 → (∀ m ∈ S, m.Coprime q) ∧ (∀ t ∈ B, t.Coprime q)
theorem high (hn : threshold ≤ N) (hb : PrimeBand B N) (hr : S ⊆ Ioc (w N) N) :
    ∑ p ∈ conductors N, (if U N < p.1 then ‖A88N05.twist S B N p.2‖ else 0) / (p.1.totient:ℝ) ≤
      50000 * log N ^ 2 * ((N:ℝ)/U N) := by
  have hm : ∀ r, ‖first B r‖ ≤ 1 := by intro r; unfold first; split <;> simp
  have hf : ∀ r, ‖first S r‖ ≤ 1 := by intro r; unfold first; split <;> simp
  have hN : (2:ℝ) ≤ N := by exact_mod_cast above hn
  have hw : log N * U N ≤ √(w N) :=
    (le_sqrt (mul_nonneg (log_natCast_nonneg N) (zero_le_one.trans (Product85.sizeU hn)))
      (by positivity)).mpr (Nat.le_ceil _)
  refine le_trans ?_ (Product85.large _ _ hf hm hN (by linarith only [Sector.at_tower hn])
    (Product85.sizeU hn) hw (limits hn).2.2.2)
  have hs : conductors N ⊆ primSigma (Q N) := (filter_subset _ _).trans (filter_subset _ _)
  refine (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by split <;> positivity)).trans_eq ?_
  rw [Product85.tail,sum_filter]
  refine sum_congr rfl fun p _ => ?_
  rw [A88N05.exact_twist S B hn hb hr]
  split <;> simp

theorem ordinary_cost (hn : threshold ≤ N) (hb : PrimeBand B N) (hr : S ⊆ Ioc (w N) N) (he : Even N) :
    ∑ p ∈ conductors N, A88N05.ordinary S B N (exceptionSet N) p / p.1.totient ≤
      (10^8 * (N:ℝ) / log N ^ 12) * (U N / 2) := by
  have sub : low N N ⊆ conductors N := by rw [← low_eq hn]; exact filter_subset _ _
  rw [← sum_subset sub (f:=fun p : Pair => A88N05.ordinary S B N (exceptionSet N) p / p.1.totient)
    (fun p hp hnot => by
      rw [← low_eq hn] at hnot
      have hhi : U N < p.1 := lt_of_not_ge fun hc => hnot (mem_filter.mpr ⟨hp,hc⟩)
      simp [A88N05.ordinary,hhi])]
  refine le_trans ?_ (A88N05.primitive S B (T:=exceptionSet N) he
    (fun _ hp h => A88N05.character S B hn hb hr _ hp h))
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun p _ _ =>
    div_nonneg (A88N05.ordinary_nn S B _ _ _) (by positivity))

theorem projection (hc : Compatible S B N) (hw : weight N q ≠ 0) (hq : q ∈ moduli N) :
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

def fee (N : ℕ) (p : Pair) : ℝ :=
  (if U N < p.1 then ‖A88N05.twist S B N p.2‖ else 0) + A88N05.ordinary S B N (exceptionSet N) p

theorem discrepancy (hn : threshold ≤ N) (hc : Compatible S B N) (hw : weight N q ≠ 0) (hq : q ∈ moduli N) :
    |((A88N05.onAP S B N q).card:ℝ) - A88N05.corrected S B N (exceptionSet N) q| ≤
      (q.totient:ℝ)⁻¹ * ∑ p ∈ atMod (Q N) q, fee S B N p := by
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
  · simpa [fee,A88N05.ordinary,h] using he
  by_cases ht : p ∈ exceptionSet N
  · simp [fee,A88N05.ordinary,h,ht]
  simpa [fee,A88N05.ordinary,h,ht] using he

theorem distribution (hn : threshold ≤ N) (hb : PrimeBand B N) (hr : S ⊆ Ioc (w N) N) (hc : Compatible S B N) (he : Even N) :
    ∑ q ∈ moduli N, |weight N q| * |((A88N05.onAP S B N q).card:ℝ) - A88N05.corrected S B N (exceptionSet N) q| ≤ H N / 10^241 := by
  have hf : ∀ p, 0 ≤ fee S B N p := by
    intro p
    exact add_nonneg (by split <;> positivity) (A88N05.ordinary_nn S B _ _ _)
  have hL := Article169.A86N20.log_large hn
  have hl : 0 < log N := by linarith only [hL]
  refine (sum_le_sum (g:=fun q : ℕ => (q.totient:ℝ)⁻¹ * ∑ p ∈ atMod (Q N) q, fee S B N p) ?_).trans
    ((weights hn he _ hf).trans (le_trans ?_ (A86N20.error_H hn)))
  · intro q hq
    by_cases hw : weight N q = 0
    · rw [hw,abs_zero,zero_mul]
      exact mul_nonneg (by positivity) (sum_nonneg fun _ _ => hf _)
    exact (mul_le_of_le_one_left (abs_nonneg _) (unit N q)).trans (discrepancy S B hn hc hw hq)
  simp only [fee,add_div,sum_add_distrib]
  refine (mul_le_mul_of_nonneg_left (add_le_add (high S B hn hb hr) (ordinary_cost S B hn hb hr he)) hl.le).trans ?_
  unfold U
  field_simp
  linarith only [mul_le_mul_of_nonneg_right hL (Nat.cast_nonneg (α:=ℝ) N),
    Nat.cast_nonneg (α:=ℝ) N]

def retained (N : ℕ) :=
  ∑ p ∈ low N N ∩ exceptionSet N, response N p.1 * A88N05.proj S B N p

theorem collect (N : ℕ) :
    (∑ q ∈ moduli N, weight N q * A88N05.corrected S B N (exceptionSet N) q) =
      mass N * (A88N05.region S B N).card + retained S B N := by
  unfold retained response mass
  simp only [sum_mul]
  rw [sum_comm (s := low N N ∩ exceptionSet N),← sum_add_distrib]
  refine sum_congr rfl fun q _ => ?_
  rw [A88N05.corrected,A88N05.row,mul_div_assoc',mul_comm (weight N q) _,mul_div_assoc,
    add_mul,sum_mul]
  congr 1
  · ring
  exact sum_congr rfl fun p _ => by split <;> ring

theorem exceptional_cost (hn : threshold ≤ N) (he : Even N) :
    retained S B N ≤ (8.000000000000000015 * (1/10^40) * CN N / log N) * (A88N05.region S B N).card := by
  have hc : 0 ≤ CN N := by linarith only [Sector.cn N]
  have hl := log_natCast_nonneg N
  rcases (exceptionSet N).eq_empty_or_nonempty with h|⟨p,h⟩
  · simp only [retained,h,inter_empty,sum_empty]; positivity
  obtain ⟨hp,t,ht⟩ := mem_filter.mp h
  rw [retained,Product86.single hn ht,inter_eq_right.mpr (singleton_subset_iff.mpr hp),sum_singleton]
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_mul (exceptional_mass hn he (Page81.large hn ht)) (A88N05.proj_le S B N p)
    (abs_nonneg _) (by positivity)


#print axioms distribution
theorem switched (hn : threshold ≤ N) (he : Even N) (hb : PrimeBand B N)
    (hr : S ⊆ Ioc (w N) N) (hc : Compatible S B N) :
    (∑ p ∈ A88N05.region S B N, payment N (weight N) p) ≤
      ((8.000000000000000015 + 8.000000000000000015 * (1/10^40)) * CN N / log N) * (A88N05.region S B N).card +
      H N / 10^241 := by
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
  exact add_le_add (mul_le_mul_of_nonneg_right (mass_bound hn he) (Nat.cast_nonneg _))
    (exceptional_cost S B hn he)

variable {x : ℕ × ℕ}
theorem payment_eq (hn : threshold ≤ N) (hx : x ∈ A88N05.region S B N) :
    payment N (weight N) x = wSum (cutPrimes N) (weight N) (N - x.1*x.2) := by
  unfold payment
  rw [transfer hn _ (fun q h ↦ by simp [h]),wSum,sum_filter]
  refine sum_congr rfl fun q _ ↦ ?_
  have he : (N : ZMod q) = (↑(x.1*x.2:ℕ) : ZMod q) ↔ q ∣ N - x.1*x.2 := by
    rw [ZMod.natCast_eq_natCast_iff,Q10.dvd_sub_iff_modEq (mem_filter.mp hx).2]
    exact ⟨fun h ↦ h.symm,fun h ↦ h.symm⟩
  simp only [he]

theorem dominates (hn : threshold ≤ N) (hx : x ∈ A88N05.region S B N) :
    siftInd (cutPrimes N) (N - x.1*x.2) ≤ payment N (weight N) x := by
  rw [payment_eq S B hn hx]
  have hD : 1 < Kernel53.level N 0.16666666666666666666 (radius N) :=
    ((S10.z_gt_one_iff hn).mpr (by norm_num : (0:ℝ) < 0.16666666666666666666)).trans_le (le_max_left _ _)
  exact (upperWeights_riLam_split (primeSplit_filter (Sift.is_prime N 0.16666666666666666666) Mertens52.start)
    (filter_union_split Mertens52.start) hD).upper _

theorem prime_eq (hn : threshold ≤ N) (hx : x ∈ A88N05.survivors S B N)
    (hz : z N < N - x.1*x.2) : payment N (weight N) x = 1 := by
  obtain ⟨hr,hp⟩ := mem_filter.mp hx
  have h1 : weight N 1 = 1 := T06.coeff_upper_one _ _ _
  have hm := (support hn (q:=1) (by rw [h1]; norm_num)).1
  unfold payment
  rw [sum_eq_single_of_mem 1 hm,ite_eq_left (Subsingleton.elim _ _),h1]
  intro q hq hne
  split
  · rename_i he
    rw [ZMod.natCast_eq_natCast_iff] at he
    have hd := (Q10.dvd_sub_iff_modEq (mem_filter.mp hr).2).mpr he.symm
    have eq := (Nat.dvd_prime hp).mp hd
    have heq := eq.resolve_left hne
    subst q
    by_contra hw
    have hs := (support hn hw).2.2.1
    have hmem := hs (Nat.mem_primeFactors.mpr ⟨hp,dvd_refl _,hp.ne_zero⟩)
    exact hz.not_ge (Nat.le_floor (S10.small_lt_z hn hmem).le)
  · rfl

lemma small_pairs (hn : threshold ≤ N) (hr : S ⊆ Ioc (w N) N) (hb : PrimeBand B N) :
    (((A88N05.survivors S B N).filter fun x => rem N x ≤ z N).card:ℝ) ≤
      4 * (H N / 10^100) := by
  let F := (A88N05.survivors S B N).filter fun x => rem N x ≤ z N
  let code (x : ℕ × ℕ) := (rem N x, min x.1 x.2, decide (x.1 ≤ x.2))
  have fact {x : ℕ × ℕ} (hx : x ∈ F) :
      0 < x.1 ∧ 0 < x.2 ∧ x.1*x.2 ≤ N ∧ rem N x ≤ z N := by
    obtain ⟨hx,hz⟩ := mem_filter.mp hx
    obtain ⟨hx,hu⟩ := mem_filter.mp (mem_filter.mp hx).1
    obtain ⟨ha,hb'⟩ := mem_product.mp hx
    exact ⟨lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp (hr ha)).1,
      (hb.point _ hb').1.pos,hu,hz⟩
  have hc : F.card ≤ ((range (z N+1)) ×ˢ (Icc 1 (Nat.sqrt N) ×ˢ (univ : Finset Bool))).card := by
    apply card_le_card_of_injOn code
    · intro x hx
      obtain ⟨ha,hb',hu,hz⟩ := fact hx
      exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hz),mem_product.mpr
        ⟨mem_Icc.mpr ⟨le_min ha hb',Nat.le_sqrt.mpr
          ((Nat.mul_le_mul (min_le_left _ _) (min_le_right _ _)).trans hu)⟩,mem_univ _⟩⟩
    intro x hx y hy e
    obtain ⟨ha,hb',hu,_⟩ := fact hx
    obtain ⟨_,_,hv,_⟩ := fact hy
    simp only [code,Prod.mk.injEq,rem,decide_eq_decide] at e
    have heq : x.1*x.2 = y.1*y.2 := by omega
    have em := e.2.1
    by_cases h : x.1 ≤ x.2
    · rw [min_eq_left h,min_eq_left (e.2.2.mp h)] at em
      rw [← em] at heq
      exact Prod.ext em (Nat.mul_left_cancel ha heq)
    rw [min_eq_right (by omega : x.2 ≤ x.1),min_eq_right (by omega : y.2 ≤ y.1)] at em
    rw [← em] at heq
    exact Prod.ext (Nat.mul_right_cancel hb' heq) em
  simp only [card_product,card_range,Nat.card_Icc,Nat.add_sub_cancel,card_univ,
    Fintype.card_bool] at hc
  have h := Nat.cast_le (α:=ℝ) |>.mpr hc
  push_cast at h
  have hN : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by have := above hn; omega)
  have hz : (z N:ℝ) ≤ (N:ℝ)^(1/4:ℝ) :=
    (Nat.floor_le (show 0 ≤ (N:ℝ)^(0.16666666666666666666:ℝ) by positivity)).trans
      (rpow_le_rpow_of_exponent_le hN (by norm_num))
  have h1 := one_le_rpow hN (show (0:ℝ) ≤ 1/4 by norm_num)
  change (F.card:ℝ) ≤ _
  linarith only [h,X06.sqrt_mul_quarter hn,
    mul_le_mul_of_nonneg_left (add_le_add hz h1) (Nat.cast_nonneg (α:=ℝ) (Nat.sqrt N))]

lemma eligible (hn : threshold ≤ N) {r : ℕ} (hr : r.Prime)
    (hl : 0.16666666666666666666 * log N ≤ log r) :
    w N < r ∧ ∀ q, weight N q ≠ 0 → r.Coprime q := by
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


end Flex
end Joint

open Article169.A90N09.Joint (payment weight z)
open A88N05 (region)
open C86N05 (rem)
open GoldbachBelowTwo.Sieve GoldbachBelowTwo.Sieve.Linear GoldbachBelowTwo.Lower170 GoldbachBelowTwo.Lower170.Wire

/-- Non-prime p on the restricted prime support. -/
def refund (N : ℕ) (a : ℝ) :=
  let S := abovePrimes N a
  ∑ x ∈ region S S N \ survivors S S N, payment N (weight N) x

theorem pay_nn (hn : threshold ≤ N) {S T : Finset ℕ} {x : ℕ × ℕ}
    (hx : x ∈ region S T N) : 0 ≤ payment N (weight N) x :=
  le_trans (by unfold siftInd; split <;> norm_num) (Joint.Flex.dominates S T hn hx)

theorem refund_nn (hn : threshold ≤ N) (a : ℝ) : 0 ≤ refund N a :=
  sum_nonneg fun _ hx ↦ pay_nn hn (mem_sdiff.mp hx).1

variable {a b c : ℝ}
theorem units (hn : threshold ≤ N) (ha : 0.41175 ≤ a) {r q : ℕ}
    (hr : r ∈ abovePrimes N a) (hw : weight N q ≠ 0) : r.Coprime q := by
  have hn' := zero_lt_one.trans (show (1:ℝ) < N by exact_mod_cast (above hn))
  have h := log_lt_log (rpow_pos_of_pos hn' _) (mem_filter.mp hr).2.2
  rw [log_rpow hn'] at h
  exact (Joint.Flex.eligible hn (mem_filter.mp hr).2.1
    ((mul_le_mul_of_nonneg_right (by linarith only [ha]) (log_natCast_nonneg N)).trans h.le)).2 q hw

def rate (N : ℕ) := 8.000000000000000016 * CN N / log N

theorem rate_nn (N : ℕ) : 0 ≤ rate N :=
  div_nonneg (mul_nonneg (by norm_num) (by linarith only [Sector.cn N])) (log_natCast_nonneg _)

theorem rate_le (N : ℕ) :
    (8.000000000000000015 + 8.000000000000000015 * (1/10^40)) * CN N / log N ≤
      rate N := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num)
        (by linarith only [Sector.cn N])) (log_natCast_nonneg N)

theorem prime_charge (hn : threshold ≤ N) (he : Even N) (ha : 0.41175 ≤ a) :
    let S := abovePrimes N a
    ((survivors S S N).card:ℝ) + refund N a ≤
      rate N * (region S S N).card + H N / 10^99 := by
  let S := abovePrimes N a
  have hb := A88N05.band_above hn (show 0.166633 ≤ a by linarith only [ha])
  have hr := (A88N05.band_ready _ hn hb).range
  have hc : Joint.Flex.Compatible S S N :=
    fun _ h ↦ ⟨fun _ hm ↦ units hn ha hm h,fun _ ht ↦ units hn ha ht h⟩
  have h : ((survivors S S N).card:ℝ) ≤
      ((survivors S S N).filter (fun x ↦ rem N x ≤ z N)).card +
        ∑ x ∈ survivors S S N, payment N (weight N) x := by
    rw [← sum_boole,← sum_add_distrib,← mul_one ((survivors S S N).card:ℝ),
      ← nsmul_eq_mul,← sum_const]
    refine sum_le_sum fun x hx ↦ ?_
    split
    · exact le_add_of_nonneg_right (pay_nn hn (mem_filter.mp hx).1)
    · rename_i hz
      rw [zero_add,Joint.Flex.prime_eq S S hn hx (lt_of_not_ge hz)]
  have hx := sum_sdiff (f:=payment N (weight N))
    (show survivors S S N ⊆ region S S N from filter_subset _ _)
  change ((survivors S S N).card:ℝ) +
    (∑ x ∈ region S S N \ survivors S S N, payment N (weight N) x) ≤ _
  linarith only [h,hx,Joint.Flex.small_pairs S S hn hr hb,
    Joint.Flex.switched S S hn he hb hr hc,
    mul_le_mul_of_nonneg_right (rate_le N) (Nat.cast_nonneg (α:=ℝ) (region S S N).card),
    P13.hpos (above hn)]

theorem bad_with_refund (hn : threshold ≤ N) (he : Even N)
    (hb : 0 ≤ b) (ha : 0.41175 ≤ a) (ha' : a ≤ 0.5)
    (hcut : (1+b) * a ≤ b * (1 - 1 / 10^236))
    (hc : log ((1-a)/a) ≤ c) :
    (B b N:ℝ) + refund N a / 2 ≤ (8.000000000000000016 * c + 1/10^37) * H N := by
  have ht := mul_le_mul_of_nonneg_left (C89N05.region_card hn ha ha') (rate_nn N)
  rw [show rate N * ((2 * log ((1-a)/a) + 90 / log N) * ((N:ℝ) / log N)) =
      8.000000000000000016 * (2 * log ((1-a)/a) + 90 / log N) * H N by
    unfold rate H; ring] at ht
  have hu : 90 / log N ≤ 90 / 10^40 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (Grid80.tall hn)
  have hp := P13.hpos (above hn)
  linarith only [D89N06.bridge_finer hn hb hcut,prime_charge hn he ha,ht,hp,
    mul_le_mul_of_nonneg_right hu hp.le,mul_le_mul_of_nonneg_right hc hp.le]

theorem bad_bound (hn : threshold ≤ N) (he : Even N) :
    (B b170 N:ℝ) + refund N edge / 2 ≤ 2.853422408685369304 * H N := by
  have h := bad_with_refund hn he (b:=b170) (by norm_num [b170])
    (by norm_num [edge]) (by norm_num [edge]) (by norm_num [edge,b170]) edge_log
  linarith only [h,P13.hpos (above hn)]

theorem off_with_refund (hn : threshold ≤ N) (he : Even N) :
    (OffDiagonal.count N:ℝ) + refund N edge / 2 ≤ 2.853422408685369304 * H N :=
  (add_le_add (Nat.cast_le.mpr (off_le_bad N)) le_rfl).trans (bad_bound hn he)

theorem off_diagonal (hn : threshold ≤ N) (he : Even N) :
    (OffDiagonal.count N:ℝ) ≤ 2.853422408685369304 * H N := by
  linarith only [off_with_refund hn he,refund_nn hn edge]

theorem slack (hn : threshold ≤ N) (he : Even N) :
    0.001039887131561696 * H N + refund N edge / 2 ≤ Balance87.productSlack N := by
  unfold Balance87.productSlack
  linarith only [off_with_refund hn he]

#print axioms off_le_bad
#print axioms bad_bound
#print axioms off_with_refund
#print axioms off_diagonal
#print axioms slack

/- The same switch with one nonunit factor on the t-side. Adapted from
Primitive88, Tag88, Projection89 and Chen89. The ambient slice and
the tag condition must both be enlarged, including in the erasure step. -/
namespace Lift
open Finset Real Wider51 LeanLab.PNTPort BV
open A80N05 (Pair atMod active low packet)
open Product85 (w U)
open Product86 (exceptionSet)
open Article169.A90N09.Joint (moduli Q cutPrimes support unit low_eq conductors weights)
open Article169.A90N09.Joint.Flex (fee high ordinary_cost collect exceptional_cost)
open A88N05 (PrimeBand onAP proj twist outputs)
open Switch88 (atom test tau)
open Shift89 (third third_band side_large)
open V04 (size)
open private Article169.A86N20.log_large from A86N20
variable {n q r u : ℕ} {S B : Finset ℕ}

def wideSlice (N : ℕ) := (Icc 1 (Q N)).filter (fun q ↦ q.Coprime N)
def total (N n q : ℕ) : ℝ := 1 + ∑ p ∈ atMod (Q N) q, atom N n p

theorem unit_total (hn : n ≤ N) (hq : q ∈ wideSlice N) (hc : n.Coprime q) :
    total N n q = test N n q * q.totient := by
  obtain ⟨hq,ha⟩ := mem_filter.mp hq
  obtain ⟨hl,hu⟩ := mem_Icc.mp hq
  have : NeZero q := ⟨by omega⟩
  have hN : IsUnit (N : ZMod q) := (BV.isUnit_natCast_iff N).2 ha.symm
  have hx : IsUnit (n : ZMod q) := (BV.isUnit_natCast_iff n).2 hc
  let f := fun χ : DirichletCharacter ℂ q => (starRingEnd ℂ) (χ N) * χ n
  have e : ∑ χ, f χ = if q ∣ N-n then (q.totient:ℂ) else 0 := by
    simp only [f,LargeSieve.conj_char_of_isUnit _ hN]
    rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ hN]
    have hiff : ((N:ZMod q) = n) ↔ q ∣ N-n := by
      rw [eq_comm,ZMod.natCast_eq_natCast_iff,Nat.modEq_iff_dvd' hn]
    simp only [hiff]
  have h1 : f 1 = 1 := by simp [f,MulChar.one_apply hN,MulChar.one_apply hx]
  rw [← sum_erase_add _ _ (mem_univ (1 : DirichletCharacter ℂ q)),h1,add_comm] at e
  have h := congrArg Complex.re e
  rw [Complex.add_re,Complex.one_re,Complex.re_sum] at h
  rw [total,← A80N05.reindex hu (atom N n)]
  have lift (χ : DirichletCharacter ℂ q) (a : ℕ) (h : a.Coprime q) :
      χ a = χ.primitiveCharacter a := by
    simpa using (χ.primitiveCharacter_apply_of_isCoprime (a := (a:ℤ)) h.isCoprime).symm
  have t (χ : DirichletCharacter ℂ q) : atom N n (A80N05.desc χ) = (f χ).re := by
    unfold f
    rw [lift χ N ha.symm,lift χ n hc]
    rfl
  simp_rw [t]
  exact h.trans (by unfold test;split <;> simp_all only [Complex.natCast_re,Complex.zero_re,
    one_mul,zero_mul,ite_true,ite_false])

theorem drop (_hr : r.Prime) (hd : r ∣ n) :
    total N n (r*u) = total N n u := by
  unfold total
  congr 1
  symm
  have sub : atMod (Q N) u ⊆ atMod (Q N) (r*u) := by
    intro p hp
    exact mem_filter.mpr ⟨(mem_filter.mp hp).1,dvd_mul_of_dvd_right (mem_filter.mp hp).2 r⟩
  refine sum_subset sub fun p hp hpu => ?_
  have h : ¬n.Coprime p.1 := by
    intro hn
    have hx := Nat.Coprime.of_dvd_left hd hn
    exact hpu (mem_filter.mpr ⟨(mem_filter.mp hp).1,
      hx.symm.dvd_of_dvd_mul_left (mem_filter.mp hp).2⟩)
  have hz : p.2 n = 0 := MulChar.map_nonunit _ (mt (BV.isUnit_natCast_iff n).mp h)
  simp [atom,hz]

theorem erase_exact (hn : n ≤ N) (hq : r*u ∈ wideSlice N)
    (hs : Squarefree (r*u)) (hr : r.Prime) (hd : r ∣ n) (hu : n.Coprime u) :
    total N n (r*u) / ((r*u).totient:ℝ) - test N n (r*u) =
      test N n u / ((r:ℝ)-1) := by
  obtain ⟨hq,ha⟩ := mem_filter.mp hq
  obtain ⟨hl,hb⟩ := mem_Icc.mp hq
  have hup : 0 < u := Nat.pos_of_mul_pos_left hl
  have huq : u ∈ wideSlice N := mem_filter.mpr ⟨mem_Icc.mpr
    ⟨hup,(Nat.le_mul_of_pos_left u hr.pos).trans hb⟩,
    Nat.Coprime.of_dvd_left (dvd_mul_left u r) ha⟩
  have hnot : ¬r*u ∣ N-n := by
    intro h
    have hN : r ∣ N := by
      simpa [Nat.sub_add_cancel hn] using dvd_add (dvd_trans (dvd_mul_right r u) h) hd
    exact (hr.coprime_iff_not_dvd.mp (Nat.Coprime.of_dvd_left (dvd_mul_right r u) ha)) hN
  have ht : test N n (r*u) = 0 := ite_eq_right hnot
  rw [ht,sub_zero,drop hr hd,unit_total hn huq hu,Nat.totient_mul (Nat.coprime_of_squarefree_mul hs),
    Nat.totient_prime hr,Nat.cast_mul,Nat.cast_sub hr.one_le,Nat.cast_one]
  have hp : 0 < (u.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hup)
  have hrp : 0 < (r:ℝ)-1 := sub_pos.mpr (by exact_mod_cast hr.one_lt)
  field_simp

def Tagged (N n : ℕ) : Prop :=
  ∃ r, ∀ p ∈ cutPrimes N, p ∣ n → p = r ∧ log N ^ 6 ≤ (p:ℝ)-1

structure Admissible (S : Finset ℕ) (N : ℕ) : Prop where
  range : S ⊆ Ioc (w N) N
  tag : ∀ m ∈ S, Tagged N m

def defect (N n q : ℕ) : ℝ := total N n q / (q.totient:ℝ) - test N n q

theorem unit_zero (hn : n ≤ N) (hq : q ∈ wideSlice N) (hc : n.Coprime q) :
    defect N n q = 0 := by
  have hp : 0 < (q.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr
    (mem_Icc.mp (mem_filter.mp hq).1).1)
  rw [defect,unit_total hn hq hc,mul_div_cancel_right₀ _ hp.ne',sub_self]

theorem drop_bound (hn : threshold ≤ N) (hle : n ≤ N)
    (ht : ∀ p ∈ cutPrimes N, p ∣ n → p = r ∧ log N ^ 6 ≤ (p:ℝ)-1)
    (hw : weight N q ≠ 0) (hc : ¬ n.Coprime q) :
    r ∣ q ∧ N ≠ n ∧ |defect N n q| ≤ test N n (q/r) / log N ^ 6 := by
  obtain ⟨hm,hs,hp,_⟩ := support hn hw
  have hq := (mem_filter.mp hm).1
  have ha := (mem_filter.mp hq).2
  have hq0 : q ≠ 0 := (show 0 < q from (mem_Icc.mp (mem_filter.mp hq).1).1).ne'
  obtain ⟨l,hl,hd,hv⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
  obtain ⟨rfl,hsz⟩ := ht l (hp (Nat.mem_primeFactors.mpr ⟨hl,hv,hq0⟩)) hd
  have hne : N ≠ n := by
    intro h
    exact hc (h ▸ ha.symm)
  refine ⟨hv,hne,?_⟩
  obtain ⟨u,rfl⟩ := hv
  have hcop := Nat.coprime_of_squarefree_mul hs
  have hnc : n.Coprime u := by
    refine Nat.coprime_of_dvd fun p hpp hpn hpu => ?_
    have hv' := dvd_mul_of_dvd_right hpu l
    have e := (ht p (hp (Nat.mem_primeFactors.mpr ⟨hpp,hv',hq0⟩)) hpn).1
    exact hl.coprime_iff_not_dvd.mp hcop (e ▸ hpu)
  have hl0 : 0 < log N := by linarith only [Grid80.tall hn]
  have ht0 : 0 ≤ test N n u := by unfold test; split <;> norm_num
  rw [defect,erase_exact hle hq hs hl hd hnc,Nat.mul_div_cancel_left _ hl.pos,
    abs_of_nonneg (div_nonneg ht0 ((pow_pos hl0 _).le.trans hsz))]
  exact div_le_div_of_nonneg_left ht0 (pow_pos hl0 _) hsz

theorem single_cost (hn : threshold ≤ N) (hle : n ≤ N) (ht : Tagged N n) :
    ∑ q ∈ moduli N, |weight N q * defect N n q| ≤ tau (N-n) / log N ^ 6 := by
  obtain ⟨r,ht⟩ := ht
  let F := (moduli N).filter fun q => r ∣ q ∧ q/r ∈ (N-n).divisors
  have hc : F.card ≤ (N-n).divisors.card := by
    refine card_le_card_of_injOn (fun q => q/r) (fun q h => (mem_filter.mp h).2.2) ?_
    intro x hx y hy h
    exact (Nat.mul_div_cancel' (mem_filter.mp hx).2.1).symm.trans
      ((congrArg (r * ·) h).trans (Nat.mul_div_cancel' (mem_filter.mp hy).2.1))
  have hlt : 0 ≤ log N ^ 6 := by positivity
  calc
    _ ≤ ∑ q ∈ moduli N, (if r ∣ q ∧ q/r ∈ (N-n).divisors then (1:ℝ) else 0) /
        log N ^ 6 := by
      refine sum_le_sum fun q hq => ?_
      have h0 : 0 ≤ (if r ∣ q ∧ q/r ∈ (N-n).divisors then (1:ℝ) else 0) / log N ^ 6 :=
        div_nonneg (by split <;> norm_num) hlt
      by_cases hw : weight N q = 0
      · rwa [hw,zero_mul,abs_zero]
      by_cases hunit : n.Coprime q
      · rwa [unit_zero hle (mem_filter.mp hq).1 hunit,mul_zero,abs_zero]
      obtain ⟨hr,hne,h⟩ := drop_bound hn hle ht hw hunit
      rw [abs_mul]
      refine (mul_le_of_le_one_left (abs_nonneg _) (unit N q)).trans (h.trans_eq ?_)
      have hpos : N-n ≠ 0 := by omega
      simp [test,hr,Nat.mem_divisors,hpos]
    _ ≤ _ := by
      rw [← sum_div,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hc) hlt

theorem side_tag (hn : threshold ≤ N) {s : ℕ} (pr : r.Prime) (ps : s.Prime)
    (hr : 0.087 ≤ size N r) (hs : 1/3 ≤ size N s) : Tagged N (r*s) := by
  refine ⟨r,fun p hp hd => ?_⟩
  have pp := Sift.is_prime N _ p hp
  rcases pp.dvd_mul.mp hd with h|h
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq pp pr).mp h
    exact ⟨rfl,side_large hn pr hr⟩
  have ht : size N p < 0.16666666666666666666 := (mem_filter.mp hp).2.1
  rw [(Nat.prime_dvd_prime_iff_eq pp ps).mp h] at ht
  linarith only [ht,hs]



theorem product_tag (hn : threshold ≤ N) (hs : Admissible S N)
    {x : ℕ × ℕ} (hx : x ∈ region S (third N) N) : Tagged N (x.1*x.2) := by
  obtain ⟨hm,hq⟩ := mem_product.mp (mem_filter.mp hx).1
  obtain ⟨r,hr⟩ := hs.tag x.1 hm
  refine ⟨r,fun p hp hd ↦ hr p hp ?_⟩
  have pp := Sift.is_prime N _ p hp
  rcases pp.dvd_mul.mp hd with h|h
  · exact h
  have e := (Nat.prime_dvd_prime_iff_eq pp (mem_filter.mp hq).2.1).mp h
  have hl := (mem_filter.mp hp).2.1
  rw [e] at hl
  have hN := zero_lt_one.trans (show (1:ℝ) < N by exact_mod_cast (above hn))
  have hq' := log_lt_log (rpow_pos_of_pos hN _) (mem_filter.mp hq).2.2
  rw [log_rpow hN] at hq'
  linarith only [(div_lt_iff₀ (log_pos (show (1:ℝ) < N by exact_mod_cast (above hn)))).mp hl,
    hq',log_natCast_nonneg N]

section Full
variable (S B : Finset ℕ)
def full (N q : ℕ) := ((region S B N).card + ∑ p ∈ atMod (Q N) q, proj S B N p) / (q.totient:ℝ)

theorem atom_eq (N : ℕ) (p : Pair) :
    proj S B N p = ∑ x ∈ region S B N, atom N (x.1*x.2) p := by
  simp only [proj,A88N05.raw,twist,mul_sum,Complex.re_sum,atom]

theorem full_eq (N q : ℕ) :
    full S B N q = ∑ x ∈ region S B N, total N (x.1*x.2) q / (q.totient:ℝ) := by
  simp_rw [full,atom_eq,total]
  rw [sum_comm (s:=atMod (Q N) q),← sum_div,sum_add_distrib,sum_const,nsmul_eq_mul,mul_one]

theorem discrepancy (hn : threshold ≤ N) (hq : q ∈ moduli N) :
    |full S B N q - A88N05.corrected S B N (exceptionSet N) q| ≤
      (q.totient:ℝ)⁻¹ * ∑ p ∈ atMod (Q N) q, Joint.Flex.fee S B N p := by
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
    full, ← sub_div, abs_div,
    abs_of_pos hp, inv_mul_eq_div, add_sub_add_left_eq_sub,← sum_sub_distrib]
  apply div_le_div_of_nonneg_right _ hp.le
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun p _ => ?_)
  have he : |A88N05.proj S B N p| ≤ ‖A88N05.twist S B N p.2‖ := by
    unfold A88N05.proj A88N05.raw
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul,Complex.norm_conj]
    exact mul_le_of_le_one_left (norm_nonneg _) (p.2.norm_le_one _)
  by_cases h : U N < p.1
  · simpa [Joint.Flex.fee,A88N05.ordinary,h] using he
  by_cases ht : p ∈ exceptionSet N
  · simp [Joint.Flex.fee,A88N05.ordinary,h,ht]
  simpa [Joint.Flex.fee,A88N05.ordinary,h,ht] using he

theorem distribution (hn : threshold ≤ N) (hb : PrimeBand B N) (hr : S ⊆ Ioc (w N) N) (he : Even N) :
    ∑ q ∈ moduli N, |weight N q| * |full S B N q - A88N05.corrected S B N (exceptionSet N) q| ≤ H N / 10^241 := by
  have hf : ∀ p, 0 ≤ Joint.Flex.fee S B N p := by
    intro p
    exact add_nonneg (by split <;> positivity) (A88N05.ordinary_nn S B _ _ _)
  have hL := Article169.A86N20.log_large hn
  have hl : 0 < log N := by linarith only [hL]
  refine (sum_le_sum (g:=fun q : ℕ => (q.totient:ℝ)⁻¹ * ∑ p ∈ atMod (Q N) q, Joint.Flex.fee S B N p) ?_).trans
    ((weights hn he _ hf).trans (le_trans ?_ (A86N20.error_H hn)))
  · intro q hq
    by_cases hw : weight N q = 0
    · rw [hw,abs_zero,zero_mul]
      exact mul_nonneg (by positivity) (sum_nonneg fun _ _ => hf _)
    exact (mul_le_of_le_one_left (abs_nonneg _) (unit N q)).trans (discrepancy S B hn hq)
  simp only [Joint.Flex.fee,add_div,sum_add_distrib]
  refine (mul_le_mul_of_nonneg_left (add_le_add (high S B hn hb hr) (ordinary_cost S B hn hb hr he)) hl.le).trans ?_
  unfold U
  field_simp
  linarith only [mul_le_mul_of_nonneg_right hL (Nat.cast_nonneg (α:=ℝ) N),
    Nat.cast_nonneg (α:=ℝ) N]


end Full

theorem unit_loss (hn : threshold ≤ N) (hs : Admissible S N) :
    (∑ q ∈ moduli N, weight N q * ((onAP S (third N) N q).card:ℝ)) -
      (∑ q ∈ moduli N, weight N q * full S (third N) N q) ≤ H N / 10^130 := by
  rw [← sum_sub_distrib]
  simp_rw [Shift89.test_eq,full_eq,mul_sum,← sum_sub_distrib]
  rw [sum_comm]
  refine (sum_le_sum fun x hx ↦ ?_).trans (Shift89.moment_cost (third_band hn) hn hs.range)
  refine le_trans ?_ (single_cost hn (mem_filter.mp hx).2 (product_tag hn hs hx))
  refine sum_le_sum fun q _ ↦ ?_
  rw [← mul_sub,← neg_sub,mul_neg]
  exact neg_le_abs _

theorem price (hn : threshold ≤ N) (he : Even N) (hs : Admissible S N) :
    (∑ x ∈ region S (third N) N, payment N (weight N) x) ≤
      rate N * (region S (third N) N).card + H N / 10^125 := by
  let T := third N
  have h : (∑ q ∈ moduli N, weight N q * full S T N q) -
      (∑ q ∈ moduli N, weight N q * A88N05.corrected S T N (exceptionSet N) q) ≤ H N / 10^241 := by
    rw [← sum_sub_distrib]
    refine le_trans ?_ (distribution S T hn (third_band hn) hs.range he)
    refine sum_le_sum fun q _ ↦ ?_
    rw [← mul_sub,← abs_mul]
    exact le_abs_self _
  rw [collect] at h
  have eq : (∑ x ∈ region S T N, payment N (weight N) x) =
      ∑ q ∈ moduli N, weight N q * ((onAP S T N q).card:ℝ) := by
    unfold payment
    rw [sum_comm]
    refine sum_congr rfl fun q _ ↦ ?_
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
    rfl
  have hrate := rate_le N
  rw [add_mul,add_div] at hrate
  have hu := mul_le_mul_of_nonneg_right hrate (Nat.cast_nonneg (α:=ℝ) (region S T N).card)
  have hm := mul_le_mul_of_nonneg_right (Joint.mass_bound hn he)
    (Nat.cast_nonneg (α:=ℝ) (region S T N).card)
  linarith only [h,eq,hu,hm,unit_loss hn hs,exceptional_cost S T hn he,P13.hpos (above hn)]

def restrict (S : Finset ℕ) (N : ℕ) :=
  (S ∩ Ioc (w N) N).filter fun m => Tagged N m

theorem admissible (S : Finset ℕ) (N : ℕ) : Admissible (restrict S N) N :=
  ⟨fun _ hm => (mem_inter.mp (mem_filter.mp hm).1).2,
   fun _ hm => (mem_filter.mp hm).2⟩

theorem enter (hn : threshold ≤ N) {p r s t : ℕ}
    (hp : p ∈ primes N) (pr : r.Prime) (ps : s.Prime) (pt : t.Prime)
    (hr : 0.087 ≤ size N r) (hs : 1/3 ≤ size N s) (hst : s < t)
    (eq : r*s*t = N-p) (hS : r*s ∈ S) :
    p ∈ outputs (restrict S N) (third N) N := by
  have hl : 0 < log N := by linarith only [Grid80.tall hn]
  have hpN := mem_range.mp (mem_filter.mp hp).1
  have hN : 0 < (N:ℝ) := Nat.cast_pos.mpr ((Nat.zero_le _).trans_lt hpN)
  have hle := eq.trans_le (Nat.sub_le N p)
  have hst' : (N:ℝ)^(1/3:ℝ) < t := by
    have hx := log_lt_log (Nat.cast_pos.mpr ps.pos) (Nat.cast_lt.mpr hst)
    rw [← log_lt_log_iff (rpow_pos_of_pos hN _) (Nat.cast_pos.mpr pt.pos),log_rpow hN]
    exact lt_of_le_of_lt ((le_div_iff₀ hl).mp hs) hx
  have htN := (Nat.le_mul_of_pos_left t (Nat.mul_pos pr.pos ps.pos)).trans hle
  have ht : t ∈ third N := mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le htN),pt,hst'⟩
  have hw : w N < r := by
    by_contra! h
    have h1 := log_le_log (Nat.cast_pos.mpr pr.pos) (Nat.cast_le.mpr h)
    linarith only [h1,hl,(le_div_iff₀ hl).mp hr,Product85.w_upper hn]
  have hm : r*s ∈ restrict S N :=
    mem_filter.mpr ⟨mem_inter.mpr ⟨hS,mem_Ioc.mpr ⟨hw.trans_le (Nat.le_mul_of_pos_right _ ps.pos),
      (Nat.le_mul_of_pos_right _ pt.pos).trans hle⟩⟩,side_tag hn pr ps hr hs⟩
  refine mem_filter.mpr ⟨mem_image.mpr ⟨(r*s,t),
    mem_filter.mpr ⟨mem_product.mpr ⟨hm,ht⟩,hle⟩,?_⟩,(mem_filter.mp hp).2⟩
  change N-r*s*t = p
  rw [eq,Nat.sub_sub_self hpN.le]

theorem embedded (hn : threshold ≤ N) :
    C89N03.T N ⊆ A88N05.outputs (restrict (C89N04.S N) N) (third N) N := by
  intro p hp
  obtain ⟨r,s,t,eq,_,hst,hr,hs,ht,ha,hb,hc,_⟩ := C89N03.T_factors hn hp
  have pr := (mem_filter.mp hr).2
  have ps := (mem_filter.mp hs).2
  have pt := (mem_filter.mp ht).2
  have hle := eq.trans_le (Nat.sub_le N p)
  have hp' : p ∈ primes N :=
    (mem_filter.mp (mem_filter.mp (mem_inter.mp (mem_filter.mp hp).1).1).1).1
  exact enter hn hp' pr ps pt (by linarith only [ha]) hc hst eq
    (C89N04.cover hr hs ha hb hc (Shift89.below hn pr ps hst hle)
      ((Nat.le_mul_of_pos_right _ pt.pos).trans hle))


theorem triple_bound (hn : threshold ≤ N) (he : Even N) :
    ((C89N03.T N).card:ℝ) ≤ (8.000000000000000016 * 0.574109394762 + 1/10^98) * H N := by
  let S := restrict (C89N04.S N) N
  let T := third N
  have hs : Admissible S N := admissible _ _
  have hsub : region S T N ⊆ region (C89N04.S N) T N :=
    filter_subset_filter _ (product_subset_product
      (Subset.trans (filter_subset _ _) inter_subset_left) (Subset.refl _))
  have hcard : (C89N03.T N).card ≤ (survivors S T N).card := by
    refine le_trans (card_le_card (t:= (survivors S T N).image (rem N)) ?_) card_image_le
    intro p hp
    obtain ⟨hp,hpr⟩ := mem_filter.mp (embedded hn hp)
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
    exact mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,hpr⟩,rfl⟩
  have h : ((survivors S T N).card:ℝ) ≤
      ((survivors S T N).filter (fun x ↦ rem N x ≤ z N)).card +
        ∑ x ∈ survivors S T N, payment N (weight N) x := by
    rw [← sum_boole,← sum_add_distrib,← mul_one ((survivors S T N).card:ℝ),
      ← nsmul_eq_mul,← sum_const]
    refine sum_le_sum fun x hx ↦ ?_
    split
    · exact le_add_of_nonneg_right (pay_nn hn (mem_filter.mp hx).1)
    · rename_i hz
      rw [zero_add,Joint.Flex.prime_eq S T hn hx (lt_of_not_ge hz)]
  have hp : (∑ x ∈ survivors S T N, payment N (weight N) x) ≤
      rate N * (region S T N).card + H N / 10^125 :=
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      fun _ hx _ ↦ pay_nn hn hx).trans (price hn he hs)
  have hv : rate N * (region S T N).card ≤ 8.000000000000000016 * 0.574109394762 * H N := by
    refine (mul_le_mul_of_nonneg_left ((Nat.cast_le.mpr (card_le_card hsub)).trans
      (D89N04.region_count_grid hn)) (rate_nn N)).trans_eq ?_
    unfold rate H
    ring
  linarith only [h,hp,hv,Joint.Flex.small_pairs S T hn hs.range (third_band hn),
    Nat.cast_le (α:=ℝ) |>.mpr hcard,P13.hpos (above hn)]

#print axioms single_cost
#print axioms price
#print axioms triple_bound
end Lift

theorem chen (hn : threshold ≤ N) (he : Even N) :
    0.7144507821463658454 * H N < (D12 N:ℝ) := by
  have hm := D89N01.joint_lower hn he
  change 6.0217767223887317 * H N <
    2 * ((V20.survivors N).card:ℝ) - C89N03.M N at hm
  linarith only [Lift.triple_bound hn he,hm,C89N03.chen hn he,P13.hpos (above hn)]

#print axioms chen

theorem log_cut :
    log ((1-0.477688347533303371)/0.477688347533303371) ≤ 0.08930591786104569 := by
  have h := Real.sum_range_sub_log_div_le (x := 1-2*0.477688347533303371) (by norm_num) 9
  norm_num [sum_range_succ] at h ⊢
  linarith only [(abs_le.mp h).2]

theorem count (hn : threshold ≤ N) (he : Even N) :
    0.0000034392580003 * H N + refund N 0.477688347533303371 / 2 <
      (D 0.914565748777281 N:ℝ) := by
  have h := chen hn he
  rw [P01.split 0.914565748777281, Nat.cast_add] at h
  have h' := bad_with_refund hn he (b:=0.914565748777281) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) log_cut
  linarith only [h,h',P13.hpos (above hn)]

theorem explicit_count (N : ℕ) (he : Even N) (hn : GoldbachBelowTwo.E 7 14000 ≤ N) :
    (3439258:ℝ)/10^12 * GoldbachBelowTwo.H N <
      (GoldbachBelowTwo.D 0.914565748777281 N:ℝ) := by
  rw [← Nero.e] at hn
  rw [← Nero.d,← Nero.h]
  linarith only [count hn he,refund_nn hn 0.477688347533303371,P13.hpos (above hn)]

theorem one_plus_1p914565748777281 (N : ℕ) (he : Even N)
    (hn : GoldbachBelowTwo.E 7 14000 ≤ N) : GoldbachBelowTwo.LiLiu 0.914565748777281 N := by
  rw [← Nero.e] at hn
  apply Chen89.standard (c:=0.000003439258) hn (by norm_num)
  linarith only [count hn he,refund_nn hn 0.477688347533303371,P13.hpos (above hn)]

theorem obstruction (hn : threshold ≤ N) (he : Even N)
    (hd : (D b170 N:ℝ) ≤ (3439258:ℝ)/10^12 * H N) :
    0.7144473428883658454 * H N < (B b170 N:ℝ) ∧
    refund N edge / 2 < 2.1389750657970034586 * H N := by
  have hc := chen hn he
  rw [P01.split b170,Nat.cast_add] at hc
  constructor <;> linarith only [hc,hd,bad_bound hn he]

#print axioms count
#print axioms explicit_count
#print axioms one_plus_1p914565748777281
#print axioms obstruction

/- Complementary presieve. The first coordinate is t, the second is m and
p = N - t*m. We retain both signs on the common rough t-sequence. -/
namespace Coupled
open Article169.A90N09.Joint (cutPrimes)
open Shift89 (third third_band)

def preT (N : ℕ) := (range (N+1)).filter fun (t : ℕ) ↦
  (N:ℝ)^edge < (t:ℝ) ∧ ∀ r ∈ t.primeFactorsList, (N:ℝ)^(0.2:ℝ) ≤ (r:ℝ)

abbrev band (N : ℕ) := abovePrimes N edge

def phase (k n : ℕ) : ℝ :=
  if n.primeFactorsList.length % k = 1 then (k:ℝ)-1 else -1

def wave (N k p : ℕ) := siftInd (cutPrimes N) p * phase k p

def pairWave (N k : ℕ) :=
  ∑ x ∈ region (preT N) (band N) N,
    ((1 + phase 2 x.1)/2) * wave N k (rem N x)

def triples (N : ℕ) := Lift.restrict (C89N04.S N) N

def tripleWave (N k : ℕ) :=
  ∑ x ∈ region (triples N) (third N) N, wave N k (rem N x)

theorem pre_sub (hn : threshold ≤ N) : band N ⊆ preT N := by
  intro t ht
  obtain ⟨hu,hp,ht⟩ := mem_filter.mp ht
  refine mem_filter.mpr ⟨hu,ht,?_⟩
  intro r hr
  rw [Nat.primeFactorsList_prime hp,List.mem_singleton] at hr
  subst r
  exact (rpow_le_rpow_of_exponent_le
    (show (1:ℝ) ≤ N by exact_mod_cast (show 1 ≤ N by have := above hn; omega))
    (by norm_num [edge])).trans ht.le

theorem at_most_two (hn : threshold ≤ N) {t m : ℕ}
    (hx : (t,m) ∈ region (preT N) (band N) N) : t.primeFactorsList.length ≤ 2 := by
  obtain ⟨hx,hle⟩ := mem_filter.mp hx
  obtain ⟨ht,hm⟩ := mem_product.mp hx
  obtain ⟨_,htl,hrough⟩ := mem_filter.mp ht
  have hml := (mem_filter.mp hm).2.2
  have hN := show (1:ℝ) < N by exact_mod_cast (above hn)
  have hp := zero_lt_one.trans hN
  have ht0 : 0 < t := Nat.cast_pos.mp ((rpow_pos_of_pos hp _).trans htl)
  have hprod := Nat.prod_primeFactorsList ht0.ne'
  change t*m ≤ N at hle
  generalize t.primeFactorsList = u at hrough hprod ⊢
  match u with
  | [] | [_] | [_,_] => simp
  | r::s::v::w =>
    have hr := hrough r (by simp)
    have hs := hrough s (by simp)
    have hv := hrough v (by simp)
    simp only [List.prod_cons] at hprod
    have hw : 1 ≤ w.prod := by
      by_contra! h
      have he : w.prod = 0 := by omega
      simp [he] at hprod
      omega
    have hab : r * (s * v) ≤ t := by
      rw [← hprod]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ hw))
    have hu : (r:ℝ) * (s * (v:ℝ)) * m ≤ N := by
      exact_mod_cast ((Nat.mul_le_mul_right m hab).trans hle)
    have hl := (mul_le_mul (mul_le_mul hr (mul_le_mul hs hv (by positivity) (by positivity))
      (by positivity) (by positivity)) hml.le (by positivity) (by positivity)).trans hu
    rw [← rpow_add hp,← rpow_add hp,← rpow_add hp] at hl
    exact False.elim ((not_le_of_gt ((rpow_one (N:ℝ)).symm.trans_lt
      (rpow_lt_rpow_of_exponent_lt hN (by norm_num [edge])))) hl)

/-- On the complementary presieve the odd Liouville projector is exact.
The product condition and the band on m exclude three factors of t. -/
theorem project (hn : threshold ≤ N) (f : ℕ × ℕ → ℝ) :
    (∑ x ∈ region (preT N) (band N) N, ((1+phase 2 x.1)/2) * f x) =
      ∑ x ∈ region (band N) (band N) N, f x := by
  have sub : region (band N) (band N) N ⊆ region (preT N) (band N) N :=
    filter_subset_filter _ (product_subset_product (pre_sub hn) (Subset.refl _))
  have eq : region (band N) (band N) N =
      (region (preT N) (band N) N).filter fun x ↦ x.1.Prime := by
    ext x
    constructor
    · intro h
      exact mem_filter.mpr ⟨sub h,(mem_filter.mp (mem_product.mp (mem_filter.mp h).1).1).2.1⟩
    intro h
    obtain ⟨h,hpr⟩ := mem_filter.mp h
    obtain ⟨h,hle⟩ := mem_filter.mp h
    obtain ⟨ht,hm⟩ := mem_product.mp h
    obtain ⟨hu,hlo,_⟩ := mem_filter.mp ht
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_filter.mpr ⟨hu,hpr,hlo⟩,hm⟩,hle⟩
  rw [eq,sum_filter]
  refine sum_congr rfl ?_
  rintro ⟨t,m⟩ hx
  change (1+phase 2 t)/2 * f (t,m) = if t.Prime then f (t,m) else 0
  by_cases h : t.Prime
  · norm_num [phase,Nat.primeFactorsList_prime h,h]
  have hl := at_most_two hn hx
  have hN := zero_lt_one.trans (show (1:ℝ) < N by exact_mod_cast (above hn))
  have ht := (mem_filter.mp (mem_product.mp (mem_filter.mp hx).1).1).2.1
  have ht0 : 0 < t := Nat.cast_pos.mp ((rpow_pos_of_pos hN _).trans ht)
  have hne : t.primeFactorsList.length % 2 ≠ 1 := by
    intro he
    have hl' : t.primeFactorsList.length = 1 := by omega
    obtain ⟨r,hr⟩ := List.length_eq_one_iff.mp hl'
    have hp := Nat.prod_primeFactorsList ht0.ne'
    have hpr := Nat.prime_of_mem_primeFactorsList (show r ∈ t.primeFactorsList by simp [hr])
    rw [hr,List.prod_singleton] at hp
    exact h (hp ▸ hpr)
  simp [phase,h,hne]

variable {k : ℕ}

theorem wave_nn (hn : threshold ≤ N) {S T : Finset ℕ} {x : ℕ × ℕ}
    (hx : x ∈ region S T N) :
    0 ≤ payment N (weight N) x + wave N k (rem N x) := by
  have h : siftInd (cutPrimes N) (rem N x) ≤ payment N (weight N) x :=
    Joint.Flex.dominates S T hn hx
  have hp : 0 ≤ siftInd (cutPrimes N) (rem N x) := by unfold siftInd; split <;> norm_num
  have ht : -1 ≤ phase k (rem N x) := by
    unfold phase
    split
    · linarith only [Nat.cast_nonneg (α:=ℝ) k]
    exact le_rfl
  unfold wave
  linarith only [h,mul_le_mul_of_nonneg_left ht hp]

theorem weighted (hn : threshold ≤ N) (hk : 2 ≤ k) (S T : Finset ℕ) :
    (k:ℝ) * (survivors S T N).card ≤
      k * (((survivors S T N).filter fun x ↦ rem N x ≤ z N).card:ℝ) +
      (∑ x ∈ region S T N, payment N (weight N) x) +
      ∑ x ∈ region S T N, wave N k (rem N x) := by
  rw [add_assoc,← sum_add_distrib]
  refine le_trans ?_ (add_le_add le_rfl (sum_le_sum_of_subset_of_nonneg
    (show survivors S T N ⊆ region S T N from filter_subset _ _) fun _ hx _ ↦ wave_nn hn hx))
  rw [← sum_boole,mul_sum,← sum_add_distrib,mul_comm (k:ℝ) _,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun x hx ↦ ?_
  split
  · rw [mul_one]
    exact le_add_of_nonneg_right (wave_nn hn (mem_filter.mp hx).1)
  · rename_i hz
    have hpr : (rem N x).Prime := (mem_filter.mp hx).2
    have h1 : siftInd (cutPrimes N) (rem N x) = 1 := by
      unfold siftInd
      refine ite_eq_left fun p hp hd ↦ hz ?_
      rw [← (Nat.prime_dvd_prime_iff_eq (Sift.is_prime N _ p hp) hpr).mp hd]
      exact Nat.le_floor (S10.small_lt_z hn hp).le
    rw [mul_zero,zero_add,Joint.Flex.prime_eq S T hn hx (lt_of_not_ge hz),
      wave,h1,phase,Nat.primeFactorsList_prime hpr,List.length_singleton,
      Nat.mod_eq_of_lt (show 1 < k from hk),ite_eq_left rfl]
    linarith only


theorem pair_estimate (hn : threshold ≤ N) (he : Even N) (hk : 2 ≤ k) (hu : k ≤ 4) :
    2 * k * (B b170 N:ℝ) ≤ 5.706844817370738608 * H N + pairWave N k := by
  let S := band N
  have ha : 0.41175 ≤ edge := by norm_num [edge]
  have hb := A88N05.band_above hn (show 0.166633 ≤ edge by norm_num [edge])
  have hr := (A88N05.band_ready _ hn hb).range
  have hc : Joint.Flex.Compatible S S N :=
    fun _ h ↦ ⟨fun _ hm ↦ units hn ha hm h,fun _ ht ↦ units hn ha ht h⟩
  have ht := mul_le_mul_of_nonneg_left
    (C89N05.region_card hn ha (by norm_num [edge])) (rate_nn N)
  rw [show rate N * ((2 * log ((1-edge)/edge) + 90 / log N) * ((N:ℝ) / log N)) =
      8.000000000000000016 * (2 * log ((1-edge)/edge) + 90 / log N) * H N by
    unfold rate H; ring] at ht
  have hv : 90 / log N ≤ 90 / 10^40 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (Grid80.tall hn)
  have hp := P13.hpos (above hn)
  have hbridge := D89N06.bridge_finer hn (b:=b170) (a:=edge)
    (by norm_num [b170]) (by norm_num [b170,edge])
  have hku : (k:ℝ) ≤ 4 := by exact_mod_cast hu
  have hv' := mul_le_mul_of_nonneg_right hku hp.le
  unfold pairWave
  rw [project hn (fun x ↦ wave N k (rem N x))]
  linarith! only [mul_le_mul_of_nonneg_left hbridge (Nat.cast_nonneg (α:=ℝ) k),
    weighted hn hk S S, mul_le_mul_of_nonneg_left (Joint.Flex.small_pairs S S hn hr hb)
      (Nat.cast_nonneg (α:=ℝ) k),hv',Joint.Flex.switched S S hn he hb hr hc,
    mul_le_mul_of_nonneg_right (rate_le N) (Nat.cast_nonneg (α:=ℝ) (region S S N).card),
    ht,hp,mul_le_mul_of_nonneg_right hv hp.le,mul_le_mul_of_nonneg_right edge_log hp.le]

theorem triple_estimate (hn : threshold ≤ N) (he : Even N) :
    2 * ((C89N03.T N).card:ℝ) ≤ 4.592875158096000010 * H N + tripleWave N 2 := by
  let S := triples N
  let T := third N
  have hs : Lift.Admissible S N := Lift.admissible _ _
  have hsub : region S T N ⊆ region (C89N04.S N) T N :=
    filter_subset_filter _ (product_subset_product
      (Subset.trans (filter_subset _ _) inter_subset_left) (Subset.refl _))
  have hcard : (C89N03.T N).card ≤ (survivors S T N).card := by
    refine le_trans (card_le_card (t:= (survivors S T N).image (rem N)) ?_) card_image_le
    intro p hp
    obtain ⟨hp,hpr⟩ := mem_filter.mp (Lift.embedded hn hp)
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
    exact mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,hpr⟩,rfl⟩
  have hv : rate N * (region S T N).card ≤ 8.000000000000000016 * 0.574109394762 * H N := by
    refine (mul_le_mul_of_nonneg_left ((Nat.cast_le.mpr (card_le_card hsub)).trans
      (D89N04.region_count_grid hn)) (rate_nn N)).trans_eq ?_
    unfold rate H
    ring
  have hw := weighted hn (k:=2) (by decide) S T
  norm_num only [Nat.cast_ofNat] at hw
  unfold tripleWave
  linarith only [hw,Lift.price hn he hs,hv,Joint.Flex.small_pairs S T hn hs.range (third_band hn),
    Nat.cast_le (α:=ℝ) |>.mpr hcard,P13.hpos (above hn)]

/-- No hypothesis on the sign or magnitude of the correlation. -/
theorem off_four (hn : threshold ≤ N) (he : Even N) :
    (OffDiagonal.count N:ℝ) ≤ 0.713355602171342326 * H N + pairWave N 4 / 8 := by
  have h := pair_estimate hn he (k:=4) (by decide) (by decide)
  norm_num only [Nat.cast_ofNat] at h
  linarith only [h,Nat.cast_le (α:=ℝ) |>.mpr (off_le_bad N)]

def jointWave (N : ℕ) := pairWave N 2 + tripleWave N 2

theorem signed_bound (hn : threshold ≤ N) (he : Even N) :
    1.743833469310724781 * H N < 4 * (D b170 N:ℝ) + jointWave N := by
  have hm := D89N01.joint_lower hn he
  change 6.0217767223887317 * H N <
    2 * ((V20.survivors N).card:ℝ) - C89N03.M N at hm
  have h := pair_estimate hn he (k:=2) (by decide) (by decide)
  norm_num only [Nat.cast_ofNat] at h
  have hc := C89N03.chen hn he
  rw [P01.split b170,Nat.cast_add] at hc
  unfold jointWave
  linarith only [hm,h,hc,triple_estimate hn he,P13.hpos (above hn)]

/-- Two alternatives for the outstanding signed sums. -/
theorem failure (hn : threshold ≤ N) (he : Even N)
    (hd : (D b170 N:ℝ) ≤ (3439258:ℝ)/10^12 * H N) :
    1.743819712278724781 * H N < jointWave N ∧
    0.0087339257361881552 * H N < pairWave N 4 := by
  have h := pair_estimate hn he (k:=4) (by decide) (by decide)
  norm_num only [Nat.cast_ofNat] at h
  exact ⟨by linarith only [hd,signed_bound hn he],
    by linarith only [h,(obstruction hn he hd).1]⟩

theorem sufficient (hn : threshold ≤ N) (he : Even N)
    (h : jointWave N ≤ 1.743819712278724781 * H N ∨
      pairWave N 4 ≤ 0.0087339257361881552 * H N) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  by_contra! hd
  obtain ⟨h1,h2⟩ := failure hn he hd
  exact h.elim h1.not_ge h2.not_ge

#print axioms project
#print axioms pair_estimate
#print axioms triple_estimate
#print axioms off_four
#print axioms signed_bound
#print axioms failure
#print axioms sufficient
end Coupled

/-- The three bounds concern the same off-diagonal count. Only their
maximum saving is available in the row budget. -/
def saved (N : ℕ) := max (refund N edge / 2)
  (max (((B89N05.composites N).card:ℝ)/2 - 0.000474702314630696 * H N)
    (2.140066806514026978 * H N - Coupled.pairWave N 4 / 8))

theorem saved_nn (hn : threshold ≤ N) : 0 ≤ saved N :=
  (div_nonneg (refund_nn hn edge) (by norm_num)).trans (le_max_left _ _)

theorem reserve (hn : threshold ≤ N) (he : Even N) :
    0.000631584133307981888 * H N + 0.178 * saved N + 0.356 * A78N17.plus00 N ≤
      Bill88.reserve N := by
  have h : 0.001039887131561696 * H N + saved N ≤ Balance87.productSlack N := by
    unfold saved
    rw [add_max,add_max,max_le_iff,max_le_iff]
    exact ⟨slack hn he,by linarith only [B89N05.slack hn he,B89N05.paid_composites hn],
      by unfold Balance87.productSlack; linarith only [Coupled.off_four hn he]⟩
  have h' := A88N14.credit hn
  unfold A88N14.reserve at h'
  linarith only [Bill88.floor hn he,h,h',A88N14.saved_nn hn he,A79N13.anchorErr_nonneg N,
    div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N),
    Nat.cast_nonneg (α:=ℝ) (Band59.short N).card]

def due (N : ℕ) := 500 * Tight89.extra N / 89 + saved N + 2 * A78N17.plus00 N

theorem density (hn : threshold ≤ N) (he : Even N) :
    0.516841408551717785 * H N + due N <
      ((Reduce88.survivor N).card:ℝ) + Close86.gap N ∧
    0.951048536555662819 * H N + due N <
      ((A88N04.three N).card:ℝ) + Close86.gap N := by
  have hs : A88N04.three N ⊆ Panel87.remaining N := filter_subset _ _
  have ht : Reduce88.survivor N ⊆ Panel87.remaining N := Subset.trans sdiff_subset hs
  have h := Tight89.triples hn he
  have h' := Tight89.survivor hn he
  unfold Bill88.net at h h'
  unfold due
  constructor
  · linarith only [h',reserve hn he,Reduce88.subset_price hn ht,P13.hpos (above hn)]
  · linarith only [h,reserve hn he,Reduce88.subset_price hn hs,P13.hpos (above hn)]

/-- This disjunction is an outstanding estimate, not an assumption used
in any of the unconditional counts above. -/
def Remaining (N : ℕ) : Prop :=
  Coupled.jointWave N ≤ 1.743819712278724781 * H N ∨
  Coupled.pairWave N 4 ≤ 0.0087339257361881552 * H N ∨
  ((Reduce88.survivor N).card:ℝ) ≤ 0.516841408551717785 * H N + due N ∨
  ((A88N04.three N).card:ℝ) ≤ 0.951048536555662819 * H N + due N

theorem point (hn : threshold ≤ N) (he : Even N) (h : Remaining N) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  obtain ⟨hs,ht⟩ := density hn he
  rcases h with h|h|h|h
  · exact Coupled.sufficient hn he (Or.inl h)
  · exact Coupled.sufficient hn he (Or.inr h)
  · exact sub_pos.mp (show 0 < Close86.gap N by linarith only [hs,h])
  exact sub_pos.mp (show 0 < Close86.gap N by linarith only [ht,h])

open Charge55 in
theorem printed (h : ∀ N : ℕ, Even N → threshold ≤ N → Remaining N) : Statement312 :=
  fun N he hn ↦ point hn he (h N he hn)

theorem public_point (N : ℕ) (he : Even N) (hn : GoldbachBelowTwo.E 7 14000 ≤ N)
    (h : Remaining N) : GoldbachBelowTwo.LiLiu GoldbachBelowTwo.b170 N := by
  rw [← Nero.e] at hn
  exact Chen89.standard hn (by norm_num) (point hn he h)

#print axioms reserve
#print axioms density
#print axioms point
#print axioms printed
#print axioms public_point
end Article169.A90N09
