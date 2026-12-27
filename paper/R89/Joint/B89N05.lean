import Close88
import A88N05
import Response86

/-!
Enlarge the modulus range of the pair switch without changing the
integer being represented.  For the totient costs only we compare with
the old ambient slice at N^2.  All twists, conductor cutoffs, ordinary
bounds and the Page exception are still at N.  At level N^0.499999 the
presieve leaves N^0.499998 for the s = 3 Rosser weights.
-/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 6000000
open scoped Classical
namespace Article169.B89N05
open Finset Real Wider51 LeanLab.PNTPort BV
open A80N05 (Pair active low packet atMod in_packet)
open Product85 (U w mask region twist onAP proj smooth survivors)
open Product86 (exceptionSet)
variable {N q d : ℕ}

def Q (N : ℕ) := ⌊(N:ℝ)^(0.499999:ℝ)⌋₊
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
  have h : log (U N) ≤ 0.0000009 * log N := by
    have hx := log_le_sub_one_of_pos (show 0 < log N / 10^10 by positivity)
    rw [log_div hl.ne' (by positivity),log_pow] at hx
    unfold U
    rw [log_mul (by positivity) (by positivity),log_pow,log_pow]
    norm_num only [Nat.cast_ofNat] at hx ⊢
    linarith only [hx,hL,log_le_sub_one_of_pos (show (0:ℝ)<10 by norm_num)]
  have hq : 2 * U N ≤ (N:ℝ)^(0.4999:ℝ) := by
    rw [← log_le_log_iff (by positivity) (by positivity),log_mul (by norm_num) hu0.ne',log_rpow hn0]
    linarith only [h,hL,log_two_lt_d9]
  refine ⟨?_,Nat.floor_mono (rpow_le_rpow_of_exponent_le hN.le (by norm_num)),?_,?_⟩
  · unfold capN
    linarith only [hq,hu,Nat.lt_floor_add_one ((N:ℝ)^(0.4999:ℝ))]
  · apply Nat.floor_mono
    rw [Nat.cast_pow,← rpow_natCast_mul hn0.le]
    exact rpow_le_rpow_of_exponent_le hN.le (by norm_num)
  refine (Nat.floor_le (by positivity : 0 ≤ (N:ℝ)^(0.499999:ℝ))).trans ?_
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

theorem high (hn : threshold ≤ N) :
    ∑ p ∈ conductors N, (if U N < p.1 then ‖twist N p.2‖ else 0) / (p.1.totient:ℝ) ≤
      50000 * log N ^ 2 * ((N:ℝ)/U N) := by
  have hm : ∀ r, ‖mask N r‖ ≤ 1 := by intro r; unfold mask; split <;> simp
  have hN : (2:ℝ) ≤ N := by exact_mod_cast above hn
  have hw : log N * U N ≤ √(w N) :=
    (le_sqrt (mul_nonneg (log_natCast_nonneg N) (zero_le_one.trans (Product85.sizeU hn)))
      (by positivity)).mpr (Nat.le_ceil _)
  refine le_trans ?_ (Product85.large _ _ hm hm hN (by linarith only [Sector.at_tower hn])
    (Product85.sizeU hn) hw (limits hn).2.2.2)
  have hs : conductors N ⊆ primSigma (Q N) := (filter_subset _ _).trans (filter_subset _ _)
  refine (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by split <;> positivity)).trans_eq ?_
  rw [Product85.tail,sum_filter]
  refine sum_congr rfl fun p _ => ?_
  rw [Product85.exact_twist hn]
  split <;> simp

#print axioms limits
#print axioms high

open A86N20 (ordinary row corrected)
open private Article169.A86N20.log_large from A86N20

theorem ordinary_cost (hn : threshold ≤ N) (he : Even N) :
    ∑ p ∈ conductors N, ordinary N (exceptionSet N) p / p.1.totient ≤
      (10^8 * (N:ℝ) / log N ^ 12) * (U N / 2) := by
  have sub : low N N ⊆ conductors N := by rw [← low_eq hn]; exact filter_subset _ _
  rw [← sum_subset sub (f:=fun p : Pair => ordinary N (exceptionSet N) p / p.1.totient)
    (fun p hp hnot => by
      rw [← low_eq hn] at hnot
      have hhi : U N < p.1 := lt_of_not_ge fun hc => hnot (mem_filter.mpr ⟨hp,hc⟩)
      simp [ordinary,hhi])]
  refine le_trans ?_ (A86N20.primitive (T:=exceptionSet N) he
    (fun _ hp h => Product86.character hn hp h))
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun p _ _ =>
    div_nonneg (A86N20.ordinary_nn _ _ _) (by positivity))

theorem projection (hq : q ∈ moduli N) :
    ((onAP N q).card:ℝ) * q.totient =
    (region N).card + ∑ p ∈ atMod (Q N) q, proj N p := by
  obtain ⟨hq,hs⟩ := mem_filter.mp hq
  obtain ⟨hq,ha⟩ := mem_filter.mp hq
  obtain ⟨hq1,hq2⟩ := mem_Icc.mp hq
  have : NeZero q := ⟨by omega⟩
  have h := congrArg Complex.re (Product85.orth ha.symm)
  rw [← sum_erase_add _ _ (mem_univ (1 : DirichletCharacter ℂ q)), add_comm,
    Product85.principal ha.symm hs, Complex.add_re,Complex.re_sum] at h
  rw [← A80N05.reindex hq2 (proj N)]
  simp only [Complex.mul_re,Complex.natCast_re,Complex.natCast_im,zero_mul,sub_zero] at h
  refine h.trans ?_
  exact congrArg (_ + ·) (sum_congr rfl fun χ _ =>
    congrArg Complex.re (Product85.lift ha.symm hs χ))

def fee (N : ℕ) (p : Pair) : ℝ :=
  (if U N < p.1 then ‖twist N p.2‖ else 0) + ordinary N (exceptionSet N) p

theorem discrepancy (hn : threshold ≤ N) (hq : q ∈ moduli N) :
    |((onAP N q).card:ℝ) - corrected N (exceptionSet N) q| ≤
      (q.totient:ℝ)⁻¹ * ∑ p ∈ atMod (Q N) q, fee N p := by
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
  rw [corrected,row,← sum_filter,hs,sum_filter,
    ← mul_div_cancel_right₀ ((onAP N q).card:ℝ) hp.ne', ← sub_div, abs_div,
    abs_of_pos hp, inv_mul_eq_div, projection hq,add_sub_add_left_eq_sub,← sum_sub_distrib]
  apply div_le_div_of_nonneg_right _ hp.le
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun p _ => ?_)
  have he : |proj N p| ≤ ‖twist N p.2‖ := by
    unfold proj Product85.raw
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul,Complex.norm_conj]
    exact mul_le_of_le_one_left (norm_nonneg _) (p.2.norm_le_one _)
  by_cases h : U N < p.1
  · simpa [fee,ordinary,h] using he
  by_cases ht : p ∈ exceptionSet N
  · simp [fee,ordinary,h,ht]
  simpa [fee,ordinary,h,ht] using he

theorem distribution (hn : threshold ≤ N) (he : Even N) :
    ∑ q ∈ moduli N, |((onAP N q).card:ℝ) - corrected N (exceptionSet N) q| ≤ H N / 10^241 := by
  have hf : ∀ p, 0 ≤ fee N p := by
    intro p
    exact add_nonneg (by split <;> positivity) (A86N20.ordinary_nn _ _ _)
  have hL := Article169.A86N20.log_large hn
  have hl : 0 < log N := by linarith only [hL]
  refine (sum_le_sum (fun q hq => discrepancy hn hq)).trans
    ((weights hn he _ hf).trans (le_trans ?_ (A86N20.error_H hn)))
  simp only [fee,add_div,sum_add_distrib]
  refine (mul_le_mul_of_nonneg_left (add_le_add (high hn) (ordinary_cost hn he)) hl.le).trans ?_
  unfold U
  field_simp
  linarith only [mul_le_mul_of_nonneg_right hL (Nat.cast_nonneg (α:=ℝ) N),
    Nat.cast_nonneg (α:=ℝ) N]

#print axioms distribution

/- The switch above has a new modulus support. Recheck the level, mass
and signed Page response here. The untilted probability calculation is
adapted from A86N09 and the tilted calculation from B86N09, Response86.
The Euler factors and every sum over moduli use the enlarged cut. -/
section Rosser
open GoldbachBelowTwo.Sieve GoldbachBelowTwo.Sieve.Linear
  GoldbachBelowTwo.Lower170 GoldbachBelowTwo.Lower170.Wire
attribute [local irreducible] Mertens52.start Mertens52.eps

open Product85 (smooth_of_factors)
variable {x : ℕ × ℕ}

def payment (N : ℕ) (a : ℕ → ℝ) (p : ℕ × ℕ) :=
  ∑ q ∈ moduli N, if (N : ZMod q) = ((p.1*p.2:ℕ):ZMod q) then a q else 0
def cutPrimes (N : ℕ) := Sift.small N 0.166666
def z (N : ℕ) := ⌊Core53.z N 0.166666⌋₊
def radius (N : ℕ) : ℝ := (N:ℝ) ^ (0.499998:ℝ)
def weight (N : ℕ) := Kernel53.coeff true N 0.166666 (radius N)
def factors (N : ℕ) := (Sift.modulus (cutPrimes N)).divisors

private theorem large (hn : threshold ≤ N) : (1:ℝ) < N := by
  exact_mod_cast (show 1 < N from above hn)

theorem level_eq (hn : threshold ≤ N) :
    Kernel53.level N 0.166666 (radius N) = radius N :=
  max_eq_right (rpow_le_rpow_of_exponent_le (large hn).le
    (by norm_num : (0.166666:ℝ) ≤ 0.499998))

theorem unit (N q : ℕ) : |weight N q| ≤ 1 := T05.coeff_abs _ _ _ _ _

theorem support (hn : threshold ≤ N) (hw : weight N q ≠ 0) :
    q ∈ moduli N ∧ Squarefree q ∧ q.primeFactors ⊆ cutPrimes N ∧
      (q:ℝ) < (N:ℝ)^(0.499999:ℝ) := by
  have hp := zero_lt_one.trans (large hn)
  have hl := log_pos (large hn)
  obtain ⟨hm,hs,hq,hc⟩ := T05.coeff_support hw
  have hd := Nat.mem_divisors.mp hm
  have hsub : q.primeFactors ⊆ cutPrimes N := by
    have ht := Nat.primeFactors_mono hd.1 hd.2
    rw [show (Sift.modulus (Sift.small N 0.166666)).primeFactors = Sift.small N 0.166666 from
      Nat.primeFactors_prod (Sift.is_prime N 0.166666)] at ht
    exact ht
  have hlim : (q:ℝ) < (N:ℝ)^(0.499999:ℝ) := by
    have hw' := T05.coeff_level hn (by norm_num : (0:ℝ) < 0.166666) hw
    change (q:ℝ) < T17.pre N 0.166666 * Kernel53.level N 0.166666 (radius N) at hw'
    rw [level_eq hn,radius] at hw'
    refine hw'.trans_le ((mul_le_mul_of_nonneg_right
      (T17.pre_le hn 0.166666) (by positivity)).trans_eq ?_)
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

theorem payment_eq (hn : threshold ≤ N) (hx : x ∈ region N) :
    payment N (weight N) x = wSum (cutPrimes N) (weight N) (N - x.1*x.2) := by
  unfold payment
  rw [transfer hn _ (fun q h ↦ by simp [h]),wSum,sum_filter]
  refine sum_congr rfl fun q _ ↦ ?_
  have he : (N : ZMod q) = (↑(x.1*x.2:ℕ) : ZMod q) ↔ q ∣ N - x.1*x.2 := by
    rw [ZMod.natCast_eq_natCast_iff,Q10.dvd_sub_iff_modEq (mem_filter.mp hx).2]
    exact ⟨fun h ↦ h.symm,fun h ↦ h.symm⟩
  simp only [he]

theorem dominates (hn : threshold ≤ N) (hx : x ∈ region N) :
    siftInd (cutPrimes N) (N - x.1*x.2) ≤ payment N (weight N) x := by
  rw [payment_eq hn hx]
  have hD : 1 < Kernel53.level N 0.166666 (radius N) :=
    ((S10.z_gt_one_iff hn).mpr (by norm_num : (0:ℝ) < 0.166666)).trans_le (le_max_left _ _)
  exact (upperWeights_riLam_split (primeSplit_filter (Sift.is_prime N 0.166666) Mertens52.start)
    (filter_union_split Mertens52.start) hD).upper _

theorem prime_eq (hn : threshold ≤ N) (hx : x ∈ survivors N)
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
    Kernel53.factor true N 0.166666 (radius N) ≤ 3.562145200001 / 3 := by
  have hp := zero_lt_one.trans (large hn)
  have hl := log_pos (large hn)
  have hs : log (Kernel53.level N 0.166666 (radius N)) / log (Core53.z N 0.166666) = 3 := by
    rw [level_eq hn, radius, Core53.z, log_rpow hp, log_rpow hp, mul_div_mul_right _ _ hl.ne']
    norm_num
  simp only [Kernel53.factor,ite_true,hs]
  rw [buchstabF_on_zero_three _ (by norm_num) (by norm_num), S12.preGen_error]
  have heps := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 10^14)
    (pow_le_pow_right₀ (by norm_num) (by decide : 14 ≤ 9995))
  exact (add_le_add (div_le_div_of_nonneg_right BP15.constant_upper (by norm_num)) heps).trans
    (by norm_num)

theorem mass_bound (hn : threshold ≤ N) (he : Even N) :
    mass N ≤ 8.000033195 * CN N / log N := by
  rw [mass_eq hn]
  have hl := log_pos (large hn)
  have hd := (le_div_iff₀ hl).mpr (BD10.density_upper hn he
    (by norm_num : (0.01:ℝ) ≤ 0.166666) (by norm_num))
  refine (BL05.upper_density hn he (by norm_num : (0:ℝ) < 0.166666) (radius N)).2.trans ?_
  refine (mul_le_mul_of_nonneg_left (factor_le hn) (Sift.positive_density he _).le).trans
    ((mul_le_mul_of_nonneg_right hd (by norm_num : (0:ℝ) ≤ 3.562145200001 / 3)).trans ?_)
  rw [div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ hl.le
  linarith only [Sector.cn N]

theorem mass_pos (hn : threshold ≤ N) (he : Even N) : 0 < mass N := by
  rw [mass_eq hn]
  exact (Sift.positive_density he 0.166666).trans_le
    (BL05.upper_density hn he (by norm_num : (0:ℝ) < 0.166666) (radius N)).1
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
  have hD : 1 < Kernel53.level N 0.166666 (radius N) :=
    ((S10.z_gt_one_iff hn).mpr (by norm_num : (0:ℝ) < 0.166666)).trans_le (le_max_left _ _)
  exact le_trans (by unfold siftInd; split <;> norm_num)
    ((upperWeights_riLam_split (primeSplit_filter (Sift.is_prime N 0.166666) Mertens52.start)
      (filter_union_split Mertens52.start) hD).upper (modulus U))

theorem mass_avg (hn : threshold ≤ N) :
    mass N = ∑ U ∈ (cutPrimes N).powerset, prob N ∅ U * payoff N U := by
  have h1 : 1 ∈ factors N := Nat.mem_divisors.mpr ⟨one_dvd _,
    Bridge.prodP_ne_zero (Sift.is_prime N _)⟩
  simpa [response,mass] using response_avg hn h1

theorem payoff_empty (N : ℕ) : payoff N ∅ = 1 := by
  have hp : ∀ p ∈ cutPrimes N, p.Prime := Sift.is_prime N 0.166666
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
    (DPlus (Kernel53.level N 0.166666 (radius N))) q) = _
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
  have hz := (S10.z_gt_one_iff hn).mpr (by norm_num : (0:ℝ) < 0.166666)
  have hd : Core53.z N 0.166666 ≤ Kernel53.level N 0.166666 (radius N) := le_max_left _ _
  have hg : ∀ p ∈ cutPrimes N, 0 ≤ raised k p ∧ raised k p ≤ 1 := by
    intro p h
    obtain ⟨h0,hh,hu⟩ := raised_bounds he hk h
    exact ⟨h0.trans hh,hu.trans (by norm_num)⟩
  refine (wDensity_upper_split (primeSplit_filter hP Mertens52.start)
    (filter_union_split Mertens52.start) (raised k) hz hd (by norm_num : (0:ℝ) < 1/1000)
    le_rfl (fun p h ↦ S10.small_lt_z hn (mem_filter.mp h).1) hg (mertens he hk)).trans ?_
  have hs : log (Kernel53.level N 0.166666 (radius N)) / log (Core53.z N 0.166666) = 3 := by
    rw [level_eq hn,radius,Core53.z,log_rpow (zero_lt_one.trans hp),
      log_rpow (zero_lt_one.trans hp),mul_div_mul_right _ _ hl.ne']
    norm_num
  rw [hs,buchstabF_on_zero_three _ (by norm_num) (by norm_num)]
  have hu : cBuchstab / 3 + 25000 * (1/1000) ≤ 26.19 := by linarith only [BP15.constant_upper]
  have hv := euler_compare he hk (Subset.refl (cutPrimes N))
  have hb := (le_div_iff₀ hl).mpr (BD10.density_upper hn he
    (by norm_num : (0.01:ℝ) ≤ 0.166666) (by norm_num))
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
    (hc : 177 / 10^100 ≤ 8.000033195 * c)
    (hr : d ∈ factors N → |ratio d.primeFactors| ≤ c) :
    |response N d| ≤ 8.000033195 * c * (CN N / log N) := by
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
    |response N d| ≤ (8.000033195 * (1/10^40)) * CN N / log N := by
  rw [mul_div_assoc]
  exact response_of_ratio hn he (by norm_num) (fun hd => tiny_ratio he hd hh)
theorem cutoff_small (hn : threshold ≤ N) : (z N:ℝ) + 1 ≤ 2 * (H N / 10^100) := by
  have hN : 1 ≤ N := le_trans (by norm_num) (above hn)
  have hr : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hs : (1:ℝ) ≤ Nat.sqrt N := by exact_mod_cast Nat.le_sqrt.mpr (by simpa using hN)
  have hq : (N:ℝ)^(1/4:ℝ) ≤ H N / 10^100 :=
    (le_mul_of_one_le_left (by positivity) hs).trans (X06.sqrt_mul_quarter hn)
  have hz : (z N:ℝ) ≤ (N:ℝ)^(1/4:ℝ) :=
    (Nat.floor_le (show 0 ≤ (N:ℝ)^(0.166666:ℝ) by positivity)).trans
      (rpow_le_rpow_of_exponent_le hr (by norm_num))
  linarith only [hz,hq,one_le_rpow hr (show (0:ℝ) ≤ 1/4 by norm_num)]

#print axioms support
#print axioms mass_bound
#print axioms exceptional_mass
end Rosser

def retained (N : ℕ) :=
  ∑ p ∈ low N N ∩ exceptionSet N, response N p.1 * proj N p

theorem collect (N : ℕ) :
    (∑ q ∈ moduli N, weight N q * corrected N (exceptionSet N) q) =
      mass N * (region N).card + retained N := by
  unfold retained response mass
  simp only [sum_mul]
  rw [sum_comm (s := low N N ∩ exceptionSet N),← sum_add_distrib]
  refine sum_congr rfl fun q _ => ?_
  rw [corrected,row,mul_div_assoc',mul_comm (weight N q) _,mul_div_assoc,
    add_mul,sum_mul]
  congr 1
  · ring
  exact sum_congr rfl fun p _ => by split <;> ring

theorem exceptional_cost (hn : threshold ≤ N) (he : Even N) :
    retained N ≤ (8.000033195 * (1/10^40) * CN N / log N) * (region N).card := by
  have hc : 0 ≤ CN N := by linarith only [Sector.cn N]
  have hl := log_natCast_nonneg N
  rcases (exceptionSet N).eq_empty_or_nonempty with h|⟨p,h⟩
  · simp only [retained,h,inter_empty,sum_empty]; positivity
  obtain ⟨hp,t,ht⟩ := mem_filter.mp h
  rw [retained,Product86.single hn ht,inter_eq_right.mpr (singleton_subset_iff.mpr hp),sum_singleton]
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_mul (exceptional_mass hn he (Page81.large hn ht)) (A86N16.proj_le N p)
    (abs_nonneg _) (by positivity)

theorem switched (hn : threshold ≤ N) (he : Even N) :
    (∑ p ∈ region N, payment N (weight N) p) ≤
      ((8.000033195 + 8.000033195 * (1/10^40)) * CN N / log N) * (region N).card +
      H N / 10^241 := by
  have h : (∑ p ∈ region N, payment N (weight N) p) ≤
      (∑ q ∈ moduli N, weight N q * corrected N (exceptionSet N) q) + H N / 10^241 := by
    unfold payment
    rw [sum_comm]
    refine le_trans ?_ (add_le_add le_rfl (distribution hn he))
    rw [← sum_add_distrib]
    refine sum_le_sum fun q hq => ?_
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    change ((onAP N q).card:ℝ) * weight N q ≤ _
    have hc := mul_le_of_le_one_left (abs_nonneg (((onAP N q).card:ℝ) -
      corrected N (exceptionSet N) q)) (unit N q)
    rw [← abs_mul] at hc
    linarith only [(le_abs_self _).trans hc]
  rw [collect] at h
  refine h.trans (add_le_add ?_ le_rfl)
  rw [add_mul,add_div,add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_right (mass_bound hn he) (Nat.cast_nonneg _))
    (exceptional_cost hn he)

open GoldbachBelowTwo.Sieve GoldbachBelowTwo.Sieve.Linear GoldbachBelowTwo.Lower170 GoldbachBelowTwo.Lower170.Wire
/-- The Rosser payment on non-prime remainders is refundable. Both
orders are counted, with the same factor 1/2 as for the prime rows. -/
def waste (N : ℕ) := ∑ x ∈ region N \ survivors N, payment N (weight N) x
def composites (N : ℕ) := (region N \ survivors N).filter fun x =>
  1 < N - x.1*x.2 ∧ ∀ p ∈ cutPrimes N, ¬ p ∣ N - x.1*x.2

theorem waste_nn (hn : threshold ≤ N) : 0 ≤ waste N :=
  sum_nonneg fun _ hx =>
    le_trans (by unfold siftInd; split <;> norm_num)
      (dominates hn (mem_sdiff.mp hx).1)

theorem paid_composites (hn : threshold ≤ N) :
    ((composites N).card:ℝ) ≤ waste N := by
  rw [← mul_one ((composites N).card:ℝ),← nsmul_eq_mul,← sum_const]
  refine (sum_le_sum (g:=payment N (weight N)) ?_).trans
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun x hx _ =>
      le_trans (by unfold siftInd; split <;> norm_num) (dominates hn (mem_sdiff.mp hx).1))
  intro x hx
  obtain ⟨hx,_,hd⟩ := mem_filter.mp hx
  refine le_trans ?_ (dominates hn (mem_sdiff.mp hx).1)
  unfold siftInd
  split
  · exact le_rfl
  · rename_i h; exact False.elim (h hd)

theorem off_with_refund (hn : threshold ≤ N) (he : Even N) :
    (OffDiagonal.count N:ℝ) + waste N / 2 ≤ 2.853897111 * H N := by
  have h : ((survivors N).card:ℝ) ≤ (Product85.tiny N (z N)).card +
      ∑ p ∈ survivors N, payment N (weight N) p := by
    have sub : (survivors N).filter (fun x => N - x.1*x.2 ≤ z N) ⊆ Product85.tiny N (z N) :=
      fun x hx => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hx).1).1,(mem_filter.mp hx).2⟩
    refine le_trans ?_ (add_le_add (Nat.cast_le.mpr (card_le_card sub)) le_rfl)
    rw [← sum_boole,← sum_add_distrib,← mul_one ((survivors N).card:ℝ),
      ← nsmul_eq_mul,← sum_const]
    refine sum_le_sum fun x hx => ?_
    split
    · exact le_add_of_nonneg_right (le_trans (by unfold siftInd; split <;> norm_num)
        (dominates hn (mem_filter.mp hx).1))
    · rename_i hz
      rw [zero_add,prime_eq hn hx (lt_of_not_ge hz)]
  have hpay := sum_sdiff (f:=payment N (weight N))
    (show survivors N ⊆ region N from filter_subset _ _)
  have ht : ((Product85.tiny N (z N)).card:ℝ) ≤ 2 * ((z N:ℝ)+1) := by
    exact_mod_cast Product85.tiny_le N (z N)
  have hd : 2 * (OffDiagonal.count N:ℝ) ≤ (survivors N).card := by
    exact_mod_cast Product85.twice N
  have hc : 0 ≤ CN N := by linarith only [Sector.cn N]
  have hl := log_natCast_nonneg N
  have hm : ((8.000033195 + 8.000033195 * (1/10^40)) * CN N / log N) *
      (region N).card ≤ (8.000033195 + 8.000033195 * (1/10^40)) *
        0.713471317099444319910899332010271343575 * H N := by
    refine (mul_le_mul_of_nonneg_left (A86N05.region_card hn) (by positivity)).trans_eq ?_
    unfold H; ring
  unfold waste
  linarith only [h,hpay,ht,hd,hm,switched hn he,cutoff_small hn,P13.hpos (above hn)]

theorem off_diagonal (hn : threshold ≤ N) (he : Even N) :
    (OffDiagonal.count N:ℝ) ≤ 2.853897111 * H N := by
  linarith only [off_with_refund hn he,waste_nn hn]

#print axioms switched
#print axioms paid_composites
#print axioms off_with_refund
#print axioms off_diagonal

/- Apply the improvement once, inside the existing product slack. -/
theorem slack (hn : threshold ≤ N) (he : Even N) :
    0.000565184816931 * H N + waste N / 2 ≤ Balance87.productSlack N := by
  unfold Balance87.productSlack
  linarith only [off_with_refund hn he]

theorem credit_floor (hn : threshold ≤ N) (he : Even N) :
    0.000239587121303718 * H N + 0.089 * waste N ≤ Balance87.credit N := by
  have h := A88N14.credit hn
  unfold A88N14.reserve at h
  linarith only [h,slack hn he,A88N14.saved_nn hn he,A79N13.anchorErr_nonneg N,
    div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N),
    Nat.cast_nonneg (α:=ℝ) (Band59.short N).card]

theorem reserve_floor (hn : threshold ≤ N) (he : Even N) :
    0.000547087121303718 * H N + 0.089 * waste N + 0.356 * A78N17.plus00 N ≤
      Bill88.reserve N := by
  linarith only [Bill88.floor hn he,credit_floor hn he]

open private Article169.C86N02.rate_nn from C86N02
open A81N07 (stage)
theorem saving (hn : threshold ≤ N) (he : Even N) :
    0.000239587121303718 * H N + 0.089 * waste N ≤ A88N11.signedSaving N := by
  have hk : ∀ p, 0 ≤ A88N11.keep N p := by
    intro p
    unfold A88N11.keep
    split
    · exact le_max_right _ _
    exact sum_nonneg fun _ _ => BG01.pay_nonneg _ _
  have hd : 0 ≤ ∑ p ∈ stage N \ Unified77.free N, C86N02.debit N p :=
    sum_nonneg fun _ _ => sum_nonneg fun _ h => Article169.C86N02.rate_nn hn (mem_filter.mp h).1
  have ht : 0 ≤ Fine66.cube N 2 := sum_nonneg fun _ _ => Nat.cast_nonneg _
  unfold A88N11.signedSaving
  linarith only [credit_floor hn he,A78N17.plus_nonneg N,ht,hd,
    sum_nonneg (s:=Unified77.free N) (fun p _ => hk p)]

theorem absolute (hn : threshold ≤ N) (he : Even N) :
    Close87.net N + 0.089 * waste N ≤ 0.807139612878696282 * H N ∧
    Close87.left N + 0.089 * waste N ≤ 0.872152310678696282 * H N ∧
    Balance87.thinNet N + 0.089 * waste N ≤ 0.954440580678696282 * H N := by
  have h := Bill88.absolute hn he
  unfold Bill88.saved at h
  have hs := saving hn he
  exact ⟨by linarith only [h,hs,A88N11.removed_nn N],
    by linarith only [A88N11.left_price hn he,hs],
    by linarith only [A88N11.whole_price hn he,hs]⟩

theorem residual (hn : threshold ≤ N) (he : Even N) :
    0.091838335107406843 * H N + 0.089 * waste N + 0.356 * A78N17.plus00 N <
      Cut87.bill N (Reduce88.survivor N) + 0.178 * Close86.gap N := by
  have h := Bill88.residual hn he
  unfold Bill88.net at h
  linarith only [h,reserve_floor hn he]

theorem density (hn : threshold ≤ N) (he : Even N) :
    0.515945702850600241 * H N + ((composites N).card:ℝ) / 2 + 2 * A78N17.plus00 N <
      ((Reduce88.survivor N).card:ℝ) + Close86.gap N := by
  have hs : A88N04.three N ⊆ Panel87.remaining N := filter_subset _ _
  have ht : Reduce88.survivor N ⊆ Panel87.remaining N := Subset.trans sdiff_subset hs
  linarith only [residual hn he,paid_composites hn,Reduce88.subset_price hn ht,P13.hpos (above hn)]

#print axioms slack
#print axioms reserve_floor
#print axioms absolute
#print axioms residual
#print axioms density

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
    retained S B N ≤ (8.000033195 * (1/10^40) * CN N / log N) * (A88N05.region S B N).card := by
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
      ((8.000033195 + 8.000033195 * (1/10^40)) * CN N / log N) * (A88N05.region S B N).card +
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
  have hD : 1 < Kernel53.level N 0.166666 (radius N) :=
    ((S10.z_gt_one_iff hn).mpr (by norm_num : (0:ℝ) < 0.166666)).trans_le (le_max_left _ _)
  exact (upperWeights_riLam_split (primeSplit_filter (Sift.is_prime N 0.166666) Mertens52.start)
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

private lemma small_pairs (hn : threshold ≤ N) (hr : S ⊆ Ioc (w N) N) (hb : PrimeBand B N) :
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
    (Nat.floor_le (show 0 ≤ (N:ℝ)^(0.166666:ℝ) by positivity)).trans
      (rpow_le_rpow_of_exponent_le hN (by norm_num))
  have h1 := one_le_rpow hN (show (0:ℝ) ≤ 1/4 by norm_num)
  change (F.card:ℝ) ≤ _
  linarith only [h,X06.sqrt_mul_quarter hn,
    mul_le_mul_of_nonneg_left (add_le_add hz h1) (Nat.cast_nonneg (α:=ℝ) (Nat.sqrt N))]

theorem switch_pairs (hn : threshold ≤ N) (he : Even N) (hb : PrimeBand B N)
    (hr : S ⊆ Ioc (w N) N) (hc : Compatible S B N) :
    ((A88N05.survivors S B N).card:ℝ) ≤
      (8.000033196 * CN N / log N) * (A88N05.region S B N).card + H N / 10^99 := by
  let good := (A88N05.survivors S B N).filter fun x => ¬ rem N x ≤ z N
  have hg : (good.card:ℝ) ≤ ∑ x ∈ A88N05.region S B N, payment N (weight N) x := by
    rw [← mul_one (good.card:ℝ),← nsmul_eq_mul,← sum_const]
    refine (sum_le_sum (g:=payment N (weight N)) ?_).trans
      (sum_le_sum_of_subset_of_nonneg (Subset.trans (filter_subset _ _) (filter_subset _ _))
        fun _ hx _ => le_trans (by unfold siftInd; split <;> norm_num) (dominates S B hn hx))
    intro x hx
    obtain ⟨hx,hz⟩ := mem_filter.mp hx
    exact (prime_eq S B hn hx (lt_of_not_ge hz)).ge
  have eq := card_filter_add_card_filter_not (s := A88N05.survivors S B N) (fun x => rem N x ≤ z N)
  rw [← eq,Nat.cast_add]
  change _ + (good.card:ℝ) ≤ _
  have hn0 : 0 ≤ CN N := by linarith only [Sector.cn N]
  have hl := log_natCast_nonneg N
  have hu : (8.000033195 + 8.000033195 * (1/10^40)) * CN N / log N ≤
      8.000033196 * CN N / log N :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) hn0) hl
  have ht := mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg (α:=ℝ) (A88N05.region S B N).card)
  linarith only [small_pairs S B hn hr hb,hg,switched S B hn he hb hr hc,P13.hpos (above hn),ht]

#print axioms switch_pairs
lemma eligible (hn : threshold ≤ N) {r : ℕ} (hr : r.Prime)
    (hl : 0.166666 * log N ≤ log r) :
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


def Rough (N : ℕ) : Prop :=
  ∀ m ∈ S, 1 < m ∧ ∀ p ∈ m.primeFactors, (N:ℝ) ^ (0.166666:ℝ) ≤ (p:ℝ)
structure Ready (N : ℕ) : Prop where
  range : S ⊆ Ioc (w N) N
  units : ∀ m ∈ S, ∀ q, weight N q ≠ 0 → m.Coprime q
lemma rough_ready (hn : threshold ≤ N) (hs : Rough S N) :
    Ready (S.filter fun m => m ≤ N) N := by
  have hN : 0 < (N:ℝ) := zero_lt_one.trans (show (1:ℝ) < N by exact_mod_cast (above hn))
  have elig {m : ℕ} (hm : m ∈ S) {p : ℕ} (hp : p ∈ m.primeFactors) :
      w N < p ∧ ∀ q, weight N q ≠ 0 → p.Coprime q := by
    have h := log_le_log (rpow_pos_of_pos hN _) ((hs m hm).2 p hp)
    rw [log_rpow hN] at h
    exact eligible hn (Nat.mem_primeFactors.mp hp).1 h
  constructor
  · intro m hm
    obtain ⟨hm,hu⟩ := mem_filter.mp hm
    have h1 := (hs m hm).1
    have hp := Nat.minFac_prime h1.ne'
    have hmem := Nat.mem_primeFactors.mpr ⟨hp,Nat.minFac_dvd m,by omega⟩
    exact mem_Ioc.mpr ⟨(elig hm hmem).1.trans_le
      (Nat.le_of_dvd (by omega) (Nat.minFac_dvd m)),hu⟩
  intro m hm d hd
  have h := (mem_filter.mp hm).1
  have h1 := (hs m h).1
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hne
  have hp := Nat.minFac_prime hne
  have hdiv := Nat.minFac_dvd (m.gcd d)
  have hmem := Nat.mem_primeFactors.mpr ⟨hp,dvd_trans hdiv (Nat.gcd_dvd_left m d),by omega⟩
  exact (hp.coprime_iff_not_dvd.mp ((elig h hmem).2 d hd))
    (dvd_trans hdiv (Nat.gcd_dvd_right m d))


theorem switch_pairs_rough (hn : threshold ≤ N) (he : Even N) (hb : PrimeBand B N)
    (hs : Rough S N) (hl : ∀ t ∈ B, 0.166666 * log N ≤ log t) :
    ((A88N05.survivors S B N).card:ℝ) ≤
      (8.000033196 * CN N / log N) * (A88N05.region S B N).card + H N / 10^99 := by
  have hr := rough_ready S hn hs
  have hc : Compatible (S.filter fun m => m ≤ N) B N := fun q hq =>
    ⟨fun m hm => hr.units m hm q hq,fun t ht => (eligible hn (hb.point t ht).1 (hl t ht)).2 q hq⟩
  simpa only [A88N05.survivors,A88N05.clip S B hb] using switch_pairs _ B hn he hb hr.range hc

#print axioms switch_pairs_rough
end Flex

/- Reprice both R88 triangular products.  Use the old geometric and volume
lemmas; the positive discrepancy is paid just once for each whole box. -/
namespace Triangle
open V04 (size)
open C86N10 (partners largeSurvivors big leftSet)
open C86N05 (W strip)
open A88N10 (box actual events data foot bounds Idx injective out target cover
  box_nn W_nn per_row volume volume_bound ys ker c)
open private Article169.C86N01.good from C86N01
open private Article169.A85N10.pos_interval from A85N10
variable {a b : ℝ}

def Good (N : ℕ) (S : Finset ℕ) :=
  ∀ m ∈ S, w N < m ∧ m ≤ N ∧ ∀ q, weight N q ≠ 0 → m.Coprime q

lemma big_band (N : ℕ) : A88N05.PrimeBand (big N) N := by
  constructor
  · intro t ht
    obtain ⟨h,hl⟩ := mem_filter.mp ht
    obtain ⟨hu,hp⟩ := mem_filter.mp h
    exact ⟨hp,(mem_range.mp hu).le,by linarith only [hl,log_natCast_nonneg N]⟩
  intro r hr s hs t pt hrt hts
  obtain ⟨h,hl⟩ := mem_filter.mp hr
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (hts.trans_lt
    (mem_range.mp (mem_filter.mp (mem_filter.mp hs).1).1)),pt⟩,
    hl.trans_le (log_le_log (Nat.cast_pos.mpr (mem_filter.mp h).2.pos) (Nat.cast_le.mpr hrt))⟩
def baseline (N m : ℕ) := 8.000033196 * CN N / log N * (partners N m).card
lemma ready (hn : threshold ≤ N) : Good N ((box N).image A88N10.prod) := by
  intro m hm
  obtain ⟨⟨r,s⟩,hi,rfl⟩ := mem_image.mp hm
  obtain ⟨pr,ps,_,hN,hl,_,hs,_⟩ := data hi
  change 0.16935 ≤ size N r at hl
  change foot (size N r) ≤ size N s at hs
  have hL : 0 < log N := by linarith only [Grid80.tall hn]
  have hr := Flex.eligible hn pr ((le_div_iff₀ hL).mp
    (show 0.166666 ≤ size N r by linarith only [hl]))
  have hs' := Flex.eligible hn ps ((le_div_iff₀ hL).mp
    (show 0.166666 ≤ size N s from le_trans (by linarith only [hl] : 0.166666 ≤ size N r)
      ((le_max_left _ _).trans hs)))
  exact ⟨hr.1.trans_le (Nat.le_mul_of_pos_right _ ps.pos),hN,
    fun q hw => (hr.2 q hw).mul_left (hs'.2 q hw)⟩
lemma excess (hn : threshold ≤ N) (he : Even N) {S : Finset ℕ} (hs : Good N S) :
    ∑ m ∈ S, (actual N m - baseline N m) ≤ H N / 10^99 := by
  have eq : ((C86N10.region N S).card:ℝ) = ∑ m ∈ S, ((partners N m).card:ℝ) := by
    rw [C86N10.region,← sum_boole,sum_product]
    exact sum_congr rfl fun r _ => by rw [sum_boole]; rfl
  have eq' : ((largeSurvivors N S).card:ℝ) = ∑ m ∈ S, actual N m := by
    simp only [largeSurvivors,C86N10.survivors,C86N10.region,filter_filter]
    rw [← sum_boole,sum_product]
    refine sum_congr rfl fun m _ => ?_
    rw [sum_boole,A88N10.actual,events,partners,filter_filter]
    simp only [and_assoc]
  have h : ((largeSurvivors N S).card:ℝ) ≤ 8.000033196 * CN N / log N * (C86N10.region N S).card +
      H N / 10^99 := by

    have hc : Flex.Compatible S (big N) N := by
      intro q hq
      refine ⟨fun m hm => (hs m hm).2.2 q hq,?_⟩
      intro t ht
      obtain ⟨h,hl⟩ := mem_filter.mp ht
      exact (Flex.eligible hn (mem_filter.mp h).2 (by linarith only [hl,log_natCast_nonneg N])).2 q hq
    have hr : S ⊆ Ioc (w N) N := fun m hm => mem_Ioc.mpr ⟨(hs m hm).1,(hs m hm).2.1⟩
    have hsub : largeSurvivors N S ⊆ A88N05.survivors S (big N) N :=
      fun _ hx => (mem_filter.mp hx).1
    exact (Nat.cast_le.mpr (card_le_card hsub)).trans
      (Flex.switch_pairs S _ hn he (big_band N) hr hc)
  unfold baseline
  rw [sum_sub_distrib,←eq',sub_le_iff_le_add',← mul_sum,←eq]
  exact h

theorem weighted (hn : threshold ≤ N) (he : Even N) :
    (∑ i ∈ box N, A88N10.price N i * actual N (A88N10.prod i)) ≤
      (∑ i ∈ box N, A88N10.price N i * baseline N (A88N10.prod i)) + H N / 10^99 := by
  let d (i : Idx) := actual N (A88N10.prod i) - baseline N (A88N10.prod i)
  let S := (box N).filter fun i => 0 < d i
  have hs : S ⊆ box N := filter_subset _ _
  have h := excess hn he (S:=S.image A88N10.prod)
    (fun m hm => ready hn m (image_mono A88N10.prod hs hm))
  rw [sum_image ((injective N).mono (show (↑S : Set Idx) ⊆ ↑(box N) from hs))] at h
  apply sub_le_iff_le_add'.mp
  rw [← sum_sub_distrib]
  refine le_trans ?_ h
  unfold S
  rw [sum_filter]
  refine sum_le_sum fun i hi => ?_
  obtain ⟨_,_,_,_,h1,h2,h3,h4⟩ := data hi
  obtain ⟨h0,hp,_⟩ := bounds h1 h2 h3 h4
  rw [← mul_sub]
  change A88N10.price N i * d i ≤ if 0 < d i then d i else 0
  split
  · exact mul_le_of_le_one_left (by assumption : 0 < d i).le hp
  · exact mul_nonpos_of_nonneg_of_nonpos h0 (le_of_not_gt (by assumption))
theorem charge (hn : threshold ≤ N) (he : Even N) :
    Cut87.bill N (target N) ≤ (A86N09.z N:ℝ)+1 +
      ((∑ i ∈ box N, A88N10.price N i * baseline N (A88N10.prod i)) + H N / 10^99) := by
  let f (i : Idx) (p : ℕ) := if p ∈ out N i then A88N10.price N i else 0
  have hfn : ∀ i ∈ box N, ∀ p, 0 ≤ f i p :=
    fun _ hi _ => ite_nonneg (box_nn hi) le_rfl
  have h : Cut87.bill N (target N) ≤
      ∑ p ∈ target N, ((if p ∈ range (A86N09.z N+1) then (1:ℝ) else 0) +
        ∑ i ∈ box N, f i p) := by
    refine sum_le_sum fun p hp => ?_
    by_cases hz : A86N09.z N < p
    · obtain ⟨i,hi,hp',q,hq,eq⟩ := cover hn hp hz
      refine le_add_of_nonneg_of_le (by split <;> norm_num) (le_trans ?_
        (single_le_sum (f:=fun i => f i p) (fun i hi => hfn i hi p) hi))
      simpa only [f,ite_eq_left (show p ∈ out N i from mem_image.mpr ⟨q,hq,eq⟩)] using hp'
    rw [ite_eq_left (mem_range.mpr (by omega : p < A86N09.z N+1))]
    refine le_add_of_le_of_nonneg ?_ (sum_nonneg (fun i hi => hfn i hi p))
    obtain ⟨hm,hb⟩ := mem_filter.mp hp
    obtain ⟨hl,hu,_⟩ := Panel87.shape hn hm
    have hh : p ∈ C86N01.blank N := mem_filter.mpr ⟨mem_filter.mpr ⟨hl,by omega⟩,hb,hu⟩
    have h0 := (Article169.C86N01.good hn hh).2.2.1
    have hn' : 0 ≤ Base57.cost N p := sum_nonneg fun _ _ => le_max_left _ _
    unfold Base57.score at h0
    linarith only [h0,hn']
  refine h.trans ?_
  rw [sum_add_distrib,sum_boole,sum_comm]
  apply add_le_add
  · have h' := card_le_card (show ((target N).filter fun p => p ∈ range (A86N09.z N+1)) ⊆
        range (A86N09.z N+1) from fun _ hp => (mem_filter.mp hp).2)
    rw [card_range] at h'; exact_mod_cast h'
  refine le_trans ?_ (weighted hn he)
  refine sum_le_sum fun i hi => ?_
  unfold f
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ((card_le_card
    (show ((target N).filter fun p => p ∈ out N i) ⊆ out N i from
      fun _ hp => (mem_filter.mp hp).2)).trans card_image_le)) (box_nn hi)
lemma pointwise (hn : threshold ≤ N) {i : Idx} (hi : i ∈ box N) :
    A88N10.price N i * baseline N (A88N10.prod i) ≤
      (8.000033196 * 1.00002) * H N * (W N i.1 * (W N i.2 * ker (size N i.1) (size N i.2))) := by
  obtain ⟨pr,ps,_,_,h1,h2,h3,h4⟩ := data hi
  obtain ⟨_,_,h0,hx,hy⟩ := bounds h1 h2 h3 h4
  have hz : 0 < 1-size N i.1-size N i.2 := by linarith only [h0]
  have hc : 0 ≤ CN N := by linarith only [Sector.cn N]
  have hL : 0 < log N := by linarith only [Grid80.tall hn]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (per_row hn pr ps hz)
    (show 0 ≤ 8.000033196 * CN N / log N by positivity)) (box_nn hi)).trans_eq ?_
  rw [A88N10.price,ker,H,W,W,Nat.cast_mul]
  have hr : 0 < (i.1:ℝ) := Nat.cast_pos.mpr pr.pos
  have hs : 0 < (i.2:ℝ) := Nat.cast_pos.mpr ps.pos
  field_simp
theorem reduction (hn : threshold ≤ N) (he : Even N) :
    Cut87.bill N (target N) ≤ (8.000033196 * 1.00002) * H N * volume N + H N / 10^98 := by
  have hp := P13.hpos (above hn)
  have h := sum_le_sum (s:=box N) (fun _ h => pointwise hn h)
  rw [← mul_sum] at h
  conv_rhs at h => rw [A88N10.box,sum_sigma]
  have hi : (∑ r ∈ strip N 0.16935 0.2945, ∑ s ∈ ys N r,
      W N r * (W N s * ker (size N r) (size N s))) ≤ volume N := by
    refine sum_le_sum fun r hr => ?_
    rw [← mul_sum]
    apply mul_le_mul_of_nonneg_left _ (W_nn _ _)
    refine sum_le_sum_of_subset_of_nonneg (filter_subset _ _) ?_
    intro s hs _
    obtain ⟨_,ha,hb⟩ := mem_filter.mp hr
    obtain ⟨_,hl,hu⟩ := mem_filter.mp hs
    obtain ⟨hf,_,hz,hx,hy⟩ := bounds ha hb hl hu
    exact mul_nonneg (W_nn _ _) (div_nonneg hf (mul_nonneg (mul_pos hx hy).le (by linarith)))
  have hm := h.trans (mul_le_mul_of_nonneg_left hi (by positivity))
  linarith only [hp,hm,charge hn he,Product86.cutoff_small hn]
theorem zero_bill (hn : threshold ≤ N) (he : Even N) :
    Cut87.bill N (target N) ≤ 0.397422462 * H N := by
  have hp := P13.hpos (above hn)
  refine (reduction hn he).trans ?_
  linarith only [hp,mul_le_mul_of_nonneg_left (volume_bound hn) hp.le]

#print axioms zero_bill

lemma good_left (hn : threshold ≤ N) (ha : 0.166666 ≤ a) : Good N (leftSet N a b) := by
  intro m hm
  obtain ⟨hm,hN⟩ := mem_filter.mp hm
  obtain ⟨r,hr,hm⟩ := mem_biUnion.mp hm
  obtain ⟨s,hs,rfl⟩ := mem_image.mp hm
  obtain ⟨pr,hl,_⟩ := Article169.A85N10.pos_interval hn hr
  obtain ⟨ps,hl',_⟩ := Article169.A85N10.pos_interval hn hs
  have hL : 0 < log N := by linarith only [Grid80.tall hn]
  obtain ⟨hw,hc⟩ := Flex.eligible hn pr ((le_div_iff₀ hL).mp (ha.trans hl))
  have hu := (Flex.eligible hn ps ((le_div_iff₀ hL).mp ((ha.trans hl).trans hl'))).2
  exact ⟨hw.trans_le (Nat.le_mul_of_pos_right _ ps.pos),hN,
    fun q hq => (hc q hq).mul_left (hu q hq)⟩

lemma central_mass (hn : threshold ≤ N) :
    ∑ m ∈ leftSet N c (1/3), baseline N m ≤
      (8.000033196 * 1.00002) * H N * 0.03086902 := by
  have h := mul_le_mul_of_nonneg_left (A88N10.central_mass hn)
    (by norm_num : (0:ℝ) ≤ 8.000033196/8.001618)
  rw [mul_sum] at h
  refine le_trans ?_ (h.trans_eq (by ring))
  exact sum_le_sum fun m _ => by unfold baseline A88N10.baseline; exact le_of_eq (by ring)
theorem central (hn : threshold ≤ N) (he : Even N) :
    Cut87.bill N (C86N10.core N 0.2945) ≤ 0.043958547 * H N := by
  let S := leftSet N c (1/3)
  have h0 : C86N10.core N (1/3) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro i hi
    obtain ⟨_,_,_,_,_,_,hr,hrs,hsq,_,hu,_⟩ := C86N10.triple hn hi
    linarith only [hr,hrs,hsq,hu]
  have hs : Good N S := good_left hn (by norm_num [c])
  have hc := C86N10.cover hn c (1/3)
  rw [h0,sdiff_empty] at hc
  have hcard := Nat.cast_le (α:=ℝ) |>.mpr ((card_le_card hc).trans
    ((card_union_le _ _).trans (Nat.add_le_add (card_range _).le card_image_le)))
  push_cast at hcard
  have eq : ((largeSurvivors N S).card:ℝ) = ∑ m ∈ S, actual N m := by
    simp only [largeSurvivors,C86N10.survivors,C86N10.region,filter_filter]
    rw [← sum_boole,sum_product]
    refine sum_congr rfl fun m _ => ?_
    rw [sum_boole,A88N10.actual,events,partners,filter_filter]
    simp only [and_assoc]
  change ((C86N10.core N c).card:ℝ) ≤ (A86N09.z N:ℝ) + 1 + (largeSurvivors N S).card at hcard
  rw [eq] at hcard
  have hx := excess hn he hs
  rw [sum_sub_distrib] at hx
  have hmain : ∑ m ∈ S, baseline N m ≤ (8.000033196 * 1.00002) * H N * 0.03086902 :=
    central_mass hn
  have hw : Cut87.bill N (C86N10.core N c) ≤ ((C86N10.core N c).card:ℝ) * 0.178 := by
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun p hp => (C86N10.facts hn hp).2.2.2.2.2
  change Cut87.bill N (C86N10.core N c) ≤ _
  linarith only [hw,hcard,hx,hmain,Product86.cutoff_small hn,P13.hpos (above hn)]

#print axioms central
end Triangle

open Cut87 (bill)
open Bill88 (net reserve)
open Reduce88 (survivor)
open Close86 (gap)
open A88N04 (three)
theorem paid (hn : threshold ≤ N) (he : Even N) :
    Close87.left N ≤ Close87.net N + 0.0766839828864 * H N := by
  have hs : C86N01.first N 0.16675 0.16935 ⊆ B86N11.thin N :=
    Subset.trans (filter_subset _ _) (filter_subset _ _)
  have h1 : bill N (C86N01.first N 0.16675 0.16935) ≤ 0.010242614 * H N :=
    C86N01.first_paid hn he
  have hx : bill N (Cut87.tailRows N 39000) ≤ bill N (Panel87.middle N) +
      bill N (C86N01.first N 0.16675 0.16935) := Cut87.cut N _ _ hs
  have hi : bill N (Panel87.middle N) ≤ bill N (Panel87.remaining N) +
      bill N (C86N10.core N 0.2945) := Cut87.cut N _ _ (filter_subset _ _)
  have hp : bill N (C86N04.peak N) ≤ 0.00994 * H N := C86N04.peak_bound hn he
  have hr : C86N02.rest N ≤ bill N (Cut87.strip N 39000) + C86N05.total N 0.45 := by
    have ht := Cut87.cut N (Cut87.plain N) (C86N05.part N (C86N05.node 39000)) (filter_subset _ _)
    change C86N02.rest N ≤ bill N (Cut87.strip N 39000) + C86N05.total N (C86N05.node 39000) at ht
    rwa [show C86N05.node 39000 = 0.45 by norm_num [C86N05.node]] at ht
  have h := C86N05.sweep hn he 39000 (k:=600) (by decide) (Or.inr ⟨rfl,le_rfl⟩)
  norm_num [C86N05.node,C86N05.billRate] at h
  have h2 : C86N05.total N 0.45 ≤ 0.0125428218864 * H N := by norm_num; exact h
  have hp' : bill N (Cut87.strip N 39000) ≤ bill N (Cut87.tailRows N 39000) +
      bill N (C86N04.peak N) := Cut87.cut N _ _
        (Subset.trans (filter_subset _ _) (filter_subset _ _))
  unfold Close87.left Close87.net
  linarith only [h1,h2,hx,hi,hp,hr,hp',Triangle.central hn he]

theorem panel (hn : threshold ≤ N) (he : Even N) :
    0.232840324770805341 * H N + A88N14.unusedError N < Close87.net N + 0.178 * gap N := by
  linarith only [Bill88.left hn he,paid hn he]

theorem triples (hn : threshold ≤ N) (he : Even N) :
    0.168588829770805341 * H N < Bill88.net N (A88N04.three N) + 0.178 * gap N := by
  unfold Bill88.net Bill88.reserve
  linarith only [Bill88.left hn he,Reduce88.separate hn he,Triangle.central hn he,A88N04.quartic hn he]

theorem survivor_net (hn : threshold ≤ N) (he : Even N) :
    0.091299960986103125 * H N < Bill88.net N (survivor N) + 0.178 * gap N := by
  unfold Bill88.net
  have h := triples hn he
  unfold Bill88.net at h
  linarith only [h,Reduce88.remove_prefix hn he]

theorem panel_price (hn : threshold ≤ N) (he : Even N) :
    Close87.net N + Bill88.saved N ≤ 0.807300462 * H N := by
  have h : A88N11.inner N ⊆ A88N10.target N := by
    intro p hp
    obtain ⟨hr,hb⟩ := mem_inter.mp hp
    exact mem_filter.mpr ⟨hr,(mem_filter.mp hb).2.1⟩
  have ht : bill N (A88N11.inner N) ≤ bill N (A88N10.target N) :=
    sum_le_sum_of_subset_of_nonneg h fun p hp _ =>
      (mem_filter.mp (Panel87.shape hn (mem_filter.mp hp).1).1).2.le
  unfold Bill88.saved
  linarith only [Triangle.zero_bill hn he,A88N11.marked hn he,A88N11.panel_split N,ht]

theorem panel_absolute (hn : threshold ≤ N) (he : Even N) :
    Close87.net N + 0.089 * waste N ≤ 0.807060874878696282 * H N := by
  have hp := panel_price hn he
  unfold Bill88.saved at hp
  linarith only [hp,saving hn he,A88N11.removed_nn N]

theorem survivor_price (hn : threshold ≤ N) (he : Even N) :
    0.091847048107406843 * H N + 0.089 * waste N + 0.356 * A78N17.plus00 N <
      bill N (survivor N) + 0.178 * gap N := by
  have h := survivor_net hn he
  unfold Bill88.net at h
  linarith only [h,reserve_floor hn he]

#print axioms panel
#print axioms survivor_net
#print axioms panel_absolute
#print axioms survivor_price

/-- Necessary count on failure. The subtracted composites are ordered
pairs, hence they enter this count with the factor one half. -/
theorem survivor_density (hn : threshold ≤ N) (he : Even N) :
    0.515994652288802488 * H N + ((composites N).card:ℝ) / 2 + 2 * A78N17.plus00 N <
      ((Reduce88.survivor N).card:ℝ) + Close86.gap N := by
  have hs : A88N04.three N ⊆ Panel87.remaining N := filter_subset _ _
  have ht : Reduce88.survivor N ⊆ Panel87.remaining N := Subset.trans sdiff_subset hs
  linarith only [survivor_price hn he,paid_composites hn,Reduce88.subset_price hn ht,
    P13.hpos (above hn)]

/-- The residual price exceeds the target by at most this amount.
The explicit Rosser refund is already included in the product slack. -/
theorem deficit (hn : threshold ≤ N) (he : Even N) :
    0.089 * waste N + A88N14.unusedError N <
      0.574220550107890941 * H N + 0.178 * Close86.gap N := by
  linarith only [panel_absolute hn he,panel hn he]

#print axioms survivor_density
#print axioms deficit
end Article169.B89N05
