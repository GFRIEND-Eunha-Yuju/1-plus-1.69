import Route57.Base57
import Route55.L05
import Route56.E06

/-! Switching the high semiprime count to a sieve on the larger prime coordinate. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 5500000
open scoped Classical
namespace Article169.BG06
open Finset Real Filter Sift U15 GoldbachBelowTwo.Sieve
  GoldbachBelowTwo.Sieve.Linear GoldbachBelowTwo.Lower170
  GoldbachBelowTwo.Lower170.Wire
open ArithmeticFunction hiding log id
attribute [local irreducible] Mertens52.start Mertens52.eps
variable {N r q d M : ℕ}

private theorem large (hn : threshold ≤ N) : (1 : ℝ) < N := by
  exact_mod_cast (show 1 < N from above hn)

/-- Sieve the prime value N - r q with a fixed smaller factor r. -/
def sieving (N : ℕ) := small N 0.1249
def radius (N : ℕ) := (N : ℝ) ^ (0.2498 : ℝ)
def lam (N : ℕ) := Kernel53.coeff true N 0.1249 (radius N)
def moduli (N : ℕ) := (modulus (sieving N)).divisors
def residue (N r d : ℕ) : ℕ :=
  if 0 < d ∧ r.Coprime d ∧ N.Coprime d then ((r : ZMod d)⁻¹ * N).val else 1

private theorem solution (hd : 0 < d) (hr : r.Coprime d) (hc : N.Coprime d) :
    r * residue N r d ≡ N [MOD d] := by
  let : NeZero d := ⟨hd.ne'⟩
  rw [residue, ite_eq_left ⟨hd,hr,hc⟩, ← ZMod.natCast_eq_natCast_iff, Nat.cast_mul,
    ZMod.natCast_zmod_val, ← mul_assoc, ZMod.mul_inv_of_unit _ ((ZMod.isUnit_iff_coprime r d).mpr hr),
    one_mul]

theorem reduced (N r d : ℕ) : (residue N r d).Coprime d := by
  by_cases h : 0 < d ∧ r.Coprime d ∧ N.Coprime d
  · have he := solution h.1 h.2.1 h.2.2
    have hg : (r * residue N r d).Coprime d := he.gcd_eq.trans h.2.2
    exact (Nat.coprime_mul_iff_left.mp hg).2
  · rw [residue, ite_eq_right h]
    exact Nat.coprime_one_left _

private theorem row_lower (hr : r ∈ rows N) : 0.41175 * log N < log r :=
  (mem_filter.mp (mem_filter.mp hr).1).2

private theorem separated (hn : threshold ≤ N) (hr : r ∈ rows N) :
    r.Coprime (modulus (sieving N)) := by
  refine Nat.coprime_prod_right_iff.mpr fun p hp => ?_
  have h := (div_lt_iff₀ (log_pos (large hn))).mp (mem_filter.mp hp).2.1
  have hlt : log p < log r := by linarith only [h,row_lower hr,log_pos (large hn)]
  exact (Nat.coprime_primes (row_prime hr) (is_prime N _ _ hp)).mpr
    (fun he => hlt.ne (congrArg (fun x : ℕ => log x) he.symm))

theorem switch_iff (hn : threshold ≤ N) (hr : r ∈ rows N) (hd : d ∈ moduli N)
    (hq : q ≤ N / r) : d ∣ N - r*q ↔ q ≡ residue N r d [MOD d] := by
  have hdiv := (Nat.mem_divisors.mp hd).1
  have hrd := Nat.Coprime.of_dvd_right hdiv (separated hn hr)
  have hNd : N.Coprime (modulus (sieving N)) :=
    Sift.coprime (mem_powerset.mpr (Subset.refl _))
  have he := solution (Nat.pos_of_mem_divisors hd) hrd (Nat.Coprime.of_dvd_right hdiv hNd)
  rw [Q10.dvd_sub_iff_modEq ((Nat.mul_le_mul_left r hq).trans (Nat.mul_div_le N r))]
  exact ⟨fun h => Nat.ModEq.cancel_left_of_coprime hrd.symm (h.trans he.symm),
    fun h => (h.mul_left r).trans he⟩

def switched (N r : ℕ) : ℝ :=
  ∑ q ∈ Icc 1 (N/r), vonMangoldt q * wSum (sieving N) (lam N) (N - r*q)

/-- All divisors use reduced residue classes at the common endpoint N/r. -/
theorem switch_eq (hn : threshold ≤ N) (hr : r ∈ rows N) :
    switched N r = ∑ d ∈ moduli N, lam N d * F20.psiAP ((N/r : ℕ) : ℝ) d (residue N r d) := by
  simp only [switched, wSum, sum_filter, mul_sum, F20.psiAP, Nat.floor_natCast]
  rw [sum_comm]
  refine sum_congr rfl fun d hd => sum_congr rfl fun q hq => ?_
  simp only [switch_iff hn hr hd (mem_Icc.mp hq).2]
  split <;> simp [mul_comm]

private theorem upper (hn : threshold ≤ N) (n : ℕ) :
    siftInd (sieving N) n ≤ wSum (sieving N) (lam N) n := by
  have hp := is_prime N 0.1249
  have hD : 1 < Kernel53.level N 0.1249 (radius N) :=
    ((S10.z_gt_one_iff hn).mpr (by norm_num : (0 : ℝ) < 0.1249)).trans_le (le_max_left _ _)
  exact (upperWeights_riLam_split (primeSplit_filter hp Mertens52.start)
    (filter_union_split Mertens52.start) hD).upper n

/-- The distribution estimate is uniform in the choice of reduced residues. -/
def Uniform (M : ℕ) : Prop := ∀ a : ℕ → ℕ, (∀ d, (a d).Coprime d) → ∀ X : ℕ, X ≤ M →
  (∑ d ∈ Icc 1 (Wider51.capN M), |F20.psiAP X d (a d) - (X:ℝ) / d.totient|) ≤
    (M:ℝ) / (1 + log M)^135

theorem uniform_eventual : ∀ᶠ M : ℕ in atTop, Uniform M := by
  obtain ⟨B,_,K,h⟩ := LeanLab.PNTPort.BVMax.bombieriVinogradovMax 136 (by norm_num)
  filter_upwards [Wider51.level B, Distribution51.absorb K, eventually_ge_atTop (2:ℕ)]
    with M hB hK hM a ha X hX
  refine le_trans ?_ ((h M (by exact_mod_cast hM) a ha (fun _ => (X:ℝ))
    (fun _ => ⟨Nat.cast_nonneg _, Nat.cast_le.mpr hX⟩)).trans hK)
  exact sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl hB) fun _ _ _ => abs_nonneg _

private theorem level_eq (hn : threshold ≤ N) :
    Kernel53.level N 0.1249 (radius N) = radius N :=
  max_eq_right (rpow_le_rpow_of_exponent_le (large hn).le (by norm_num :
    (0.1249 : ℝ) ≤ 0.2498))

private theorem support (hn : threshold ≤ N) (hm : √(N:ℝ) ≤ M)
    (hd : d ∈ moduli N) (hw : lam N d ≠ 0) : d ∈ Icc 1 (Wider51.capN M) := by
  refine mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd, Nat.le_floor ?_⟩
  have h := (T17.coeff_bounds (D:=radius N) hn (by norm_num : (0:ℝ) < 0.1249) true hd).2 hw
  rw [level_eq hn, radius] at h
  refine h.le.trans ((mul_le_mul_of_nonneg_right (T17.pre_le hn _) (by positivity)).trans ?_)
  refine le_trans ?_ (rpow_le_rpow (sqrt_nonneg _) hm (by norm_num : (0:ℝ) ≤ 0.4999))
  rw [← rpow_add (zero_lt_one.trans (large hn)), sqrt_eq_rpow,
    ← rpow_mul (Nat.cast_nonneg _)]
  exact rpow_le_rpow_of_exponent_le (large hn).le (by norm_num)

theorem switched_error (hn : threshold ≤ N) (hr : r ∈ rows N)
    (hm : √(N:ℝ) ≤ M) (hX : N/r ≤ M) (hb : Uniform M) :
    switched N r - ((N/r : ℕ):ℝ) * wDensity (sieving N) Decomp.gShift (lam N) ≤
      (M:ℝ) / (1 + log M)^135 := by
  let x : ℝ := (N/r : ℕ)
  let e (d : ℕ) := F20.psiAP x d (residue N r d) - x / d.totient
  have hsf := Nat.squarefree_prod_primeFactors (modulus (sieving N))
  rw [show (modulus (sieving N)).primeFactors = sieving N from
    Nat.primeFactors_prod (is_prime N 0.1249)] at hsf
  have heq : switched N r - x * wDensity (sieving N) Decomp.gShift (lam N) =
      ∑ d ∈ moduli N, lam N d * e d := by
    rw [switch_eq hn hr, wDensity, moduli, modulus, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun d hd => ?_
    rw [S09.gMul_gShift (hsf.squarefree_of_dvd (Nat.mem_divisors.mp hd).1)]
    unfold e x
    ring
  rw [heq]
  let A := (moduli N).filter fun d => lam N d ≠ 0
  have hsub : A ⊆ Icc 1 (Wider51.capN M) :=
    fun _ h => support hn hm (mem_filter.mp h).1 (mem_filter.mp h).2
  calc
    _ = ∑ d ∈ A, lam N d * e d := (sum_filter_of_ne fun d _ h => left_ne_zero_of_mul h).symm
    _ ≤ ∑ d ∈ A, |e d| := by
      refine sum_le_sum fun d hd => (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (T17.coeff_bounds (D:=radius N) hn
        (by norm_num : (0:ℝ) < 0.1249) true (mem_filter.mp hd).1).1
    _ ≤ _ := (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => abs_nonneg _)).trans
      (hb (residue N r) (reduced N r) _ hX)

theorem density (hn : threshold ≤ N) (he : Even N) :
    wDensity (sieving N) Decomp.gShift (lam N) ≤ 16.02 * CN N / log N := by
  have hp := zero_lt_one.trans (large hn)
  have hl := log_pos (large hn)
  have hs : log (Kernel53.level N 0.1249 (radius N)) / log (Core53.z N 0.1249) = 2 := by
    rw [level_eq hn, radius, Core53.z, log_rpow hp, log_rpow hp, mul_div_mul_right _ _ hl.ne']
    norm_num
  have hf : Kernel53.factor true N 0.1249 (radius N) ≤ 1.781295 := by
    simp only [Kernel53.factor, ite_true, hs]
    rw [buchstabF_on_zero_three _ (by norm_num) (by norm_num), S12.preGen_error]
    have heps := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 10^6)
      (pow_le_pow_right₀ (by norm_num) (by decide : 6 ≤ 9995))
    exact (add_le_add (div_le_div_of_nonneg_right BD07.constant_upper (by norm_num)) heps).trans
      (by norm_num)
  have hd := (le_div_iff₀ hl).mpr (BD10.density_upper hn he
    (by norm_num : (0.01:ℝ) ≤ 0.1249) (by norm_num))
  refine (BL05.upper_density hn he (by norm_num : (0:ℝ) < 0.1249) (radius N)).2.trans ?_
  refine (mul_le_mul_of_nonneg_left hf (positive_density he _).le).trans
    ((mul_le_mul_of_nonneg_right hd (by norm_num : (0:ℝ) ≤ 1.781295)).trans ?_)
  rw [div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ hl.le
  linarith only [Sector.cn N]

/-- Discard the short initial intervals in the two prime coordinates separately. -/
theorem row_compare (hn : threshold ≤ N) (hr : r ∈ rows N) :
    ((Q16.Q N r).card : ℝ) ≤ switched N r / (0.4999 * log N) +
      2 * (N : ℝ) ^ (0.4999 : ℝ) := by
  let y := (N : ℝ) ^ (0.4999 : ℝ)
  let A := (Q16.Q N r).filter fun q : ℕ => y < q ∧ y < (↑(N-r*q : ℕ) : ℝ)
  let B := (Q16.Q N r).filter fun q : ℕ => (q : ℝ) ≤ y
  let C := (Q16.Q N r).filter fun q : ℕ => (↑(N-r*q : ℕ) : ℝ) ≤ y
  have hrp := (row_prime hr).pos
  have hu : Q16.Q N r ⊆ A ∪ (B ∪ C) := by
    intro q hq
    simp only [A,B,C,mem_union,mem_filter,hq,true_and]
    by_cases h : y < q
    · exact (lt_or_ge y (↑(N-r*q : ℕ) : ℝ)).imp (fun hh => ⟨h,hh⟩) Or.inr
    · exact Or.inr (Or.inl (le_of_not_gt h))
  have hcard : (Q16.Q N r).card ≤ A.card + (⌊y⌋₊ + ⌊y⌋₊) := by
    refine (card_le_card hu).trans ((card_union_le _ _).trans (Nat.add_le_add_left
      ((card_union_le _ _).trans (Nat.add_le_add ?_ ?_)) _))
    · have hb : B ⊆ Icc 1 ⌊y⌋₊ := by
        intro q hq
        obtain ⟨h,hle⟩ := mem_filter.mp hq
        exact mem_Icc.mpr ⟨(mem_filter.mp (mem_filter.mp h).1).2.pos,Nat.le_floor hle⟩
      simpa using card_le_card hb
    · have hc : C.card ≤ (Icc 1 ⌊y⌋₊).card := by
        refine card_le_card_of_injOn (fun q => N-r*q) ?_ ?_
        · intro q hq
          obtain ⟨h,hle⟩ := mem_filter.mp (show q ∈ C from hq)
          exact mem_Icc.mpr ⟨(mem_filter.mp h).2.2.2.1.pos,Nat.le_floor hle⟩
        · intro a ha b hb heq
          have h1 := (mem_filter.mp (mem_filter.mp (show a ∈ C from ha)).1).2.2.1
          have h2 := (mem_filter.mp (mem_filter.mp (show b ∈ C from hb)).1).2.2.1
          exact Nat.eq_of_mul_eq_mul_left hrp (by dsimp at heq; omega)
      simpa using hc
  have hsub : A ⊆ Icc 1 (N/r) := by
    intro q hq
    obtain ⟨hp,_,h,_⟩ := mem_filter.mp (mem_filter.mp hq).1
    exact mem_Icc.mpr ⟨(mem_filter.mp hp).2.pos,
      (Nat.le_div_iff_mul_le hrp).mpr ((Nat.mul_comm q r).le.trans h.le)⟩
  have ha : (A.card:ℝ) * (0.4999 * log N) ≤ switched N r := by
    rw [← nsmul_eq_mul, ← sum_const]
    unfold switched
    have hnn (q : ℕ) : 0 ≤ wSum (sieving N) (lam N) (N-r*q) :=
      le_trans (by unfold siftInd; split <;> norm_num) (upper hn _)
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub
      fun q _ _ => mul_nonneg vonMangoldt_nonneg (hnn q))
    refine sum_le_sum fun q hq => ?_
    obtain ⟨hq',hl,hp⟩ := mem_filter.mp hq
    obtain ⟨hpr,_,_,hprime,_⟩ := mem_filter.mp hq'
    have hs : siftInd (sieving N) (N-r*q) = 1 := by
      apply ite_eq_left
      intro p h hdiv
      have hlt : (p:ℝ) < y := (S10.small_lt_z hn h).trans_le
        (rpow_le_rpow_of_exponent_le (large hn).le (by norm_num))
      exact (hlt.trans hp).ne (congrArg Nat.cast
        ((Nat.prime_dvd_prime_iff_eq (is_prime N _ p h) hprime).mp hdiv))
    have hqlog := log_lt_log (rpow_pos_of_pos (zero_lt_one.trans (large hn)) _) hl
    rw [log_rpow (zero_lt_one.trans (large hn))] at hqlog
    rw [vonMangoldt_apply_prime (mem_filter.mp hpr).2]
    exact hqlog.le.trans (le_mul_of_one_le_right (log_natCast_nonneg q) (hs ▸ upper hn _))
  have hl := log_pos (large hn)
  have hreal : ((Q16.Q N r).card:ℝ) ≤ (A.card:ℝ) + (↑⌊y⌋₊ + ↑⌊y⌋₊) := by
    exact_mod_cast hcard
  have hy : 0 ≤ y := by unfold y; positivity
  change _ ≤ _ + 2*y
  linarith only [hreal, Nat.floor_le hy, (le_div_iff₀ (by positivity)).mpr ha]

private theorem scale (hr : r ∈ rows N) :
    √(N:ℝ) ≤ (↑(N/r+1 : ℕ) : ℝ) := by
  have h := (mem_filter.mp hr).2
  have hrp := (row_prime hr).pos
  have hle : r ≤ N / r := (Nat.le_div_iff_mul_le hrp).mpr (by simpa only [sq] using h.le)
  rw [sqrt_le_left (Nat.cast_nonneg _)]
  exact_mod_cast (Nat.lt_mul_div_succ N hrp).le.trans
    ((Nat.mul_le_mul_right _ (hle.trans (Nat.le_succ _))).trans_eq (sq _).symm)

private theorem discrepancy (hn : threshold ≤ N) (hr : r ∈ rows N) :
    (↑(N/r+1 : ℕ) : ℝ) / (1 + log (↑(N/r+1 : ℕ) : ℝ))^135 ≤
    ((N:ℝ) / r) * (0.001 * CN N / log N) := by
  have hl := log_pos (large hn)
  have ht := log_le_log (sqrt_pos.mpr (zero_lt_one.trans (large hn))) (scale hr)
  rw [log_sqrt (Nat.cast_nonneg _)] at ht
  have hu : (↑(N/r+1 : ℕ) : ℝ) ≤ 2 * ((N:ℝ) / r) := by
    have hv : 1 ≤ N/r := (row_prime hr).one_le.trans ((Nat.le_div_iff_mul_le
      (row_prime hr).pos).mpr (by simpa [sq] using (mem_filter.mp hr).2.le))
    have hx : (1:ℝ) ≤ (↑(N/r : ℕ) : ℝ) := by exact_mod_cast hv
    push_cast
    linarith only [hx, show (↑(N/r : ℕ) : ℝ) ≤ (N:ℝ)/r from Nat.cast_div_le]
  generalize (↑(N/r+1 : ℕ) : ℝ) = x at ht hu ⊢
  have hx : 1 ≤ 1 + log x := by linarith
  have h2 : 2*log N ≤ (0.001 * CN N) * (1 + log x)^135 := by
    have hc : 0.00065 ≤ 0.001 * CN N := by linarith only [Sector.cn N]
    have hlog : 10000 ≤ 1 + log x := by linarith only [ht,Sector.at_tower hn]
    refine le_trans ?_ (mul_le_mul hc (pow_le_pow_right₀ hx (by decide : 2 ≤ 135))
      (sq_nonneg _) (by linarith))
    linarith only [mul_le_mul_of_nonneg_right hlog (zero_le_one.trans hx),ht,hl]
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) hl]
  exact (mul_le_mul_of_nonneg_right hu hl.le).trans
    (by linarith only [mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ (N:ℝ)/r)])

theorem row_bound (hn : threshold ≤ N) (he : Even N) (hr : r ∈ rows N)
    (hb : Uniform (N/r+1)) :
    ((Q16.Q N r).card : ℝ) ≤ 32.05 * H N * (1/(r:ℝ)) + 2 * (N:ℝ)^(0.4999:ℝ) := by
  have hl := log_pos (large hn)
  have hc : 0 < CN N := by linarith only [Sector.cn N]
  have ht := (sub_le_iff_le_add.mp
    (switched_error hn hr (scale hr) (Nat.le_succ _) hb)).trans
      (add_le_add (discrepancy hn hr)
        (mul_le_mul_of_nonneg_left (density hn he) (Nat.cast_nonneg _)))
  have hu := mul_le_mul_of_nonneg_right
    (show (↑(N/r : ℕ) : ℝ) ≤ (N:ℝ)/r from Nat.cast_div_le)
    (by positivity : 0 ≤ 16.02 * CN N / log N)
  refine (row_compare hn hr).trans (add_le_add ?_ le_rfl)
  rw [div_le_iff₀ (by positivity)]
  refine ht.trans ((add_le_add le_rfl hu).trans ?_)
  have hp : 0 ≤ ((N:ℝ)/r) * (CN N / log N) := by positivity
  calc
    _ = (0.001 + 16.02) * (((N:ℝ)/r) * (CN N / log N)) := by ring
    _ ≤ (32.05 * 0.4999) * (((N:ℝ)/r) * (CN N / log N)) :=
      mul_le_mul_of_nonneg_right (by norm_num) hp
    _ = _ := by
      have hrp : 0 < (r:ℝ) := Nat.cast_pos.mpr (row_prime hr).pos
      unfold H
      field_simp

/-- The smaller prime runs over a narrow logarithmic interval. -/
theorem reciprocal (hn : threshold ≤ N) :
    ∑ r ∈ rows N, 1 / (r:ℝ) ≤ 0.1942 := by
  have hp := zero_lt_one.trans (large hn)
  have hs : rows N ⊆ primes (Cut.z N 0.5) \ primes (Cut.z N 0.41175) := by
    intro r hr
    have hrp : (0:ℝ) < r := Nat.cast_pos.mpr (row_prime hr).pos
    refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_range.mpr ?_,row_prime hr⟩, ?_⟩
    · rw [Cut.z, Nat.lt_ceil, show (0.5:ℝ) = 1/2 by norm_num, ← sqrt_eq_rpow]
      exact lt_sqrt_of_sq_lt (by exact_mod_cast (mem_filter.mp hr).2)
    · intro h
      have hlt : (r:ℝ) < (N:ℝ) ^ (0.41175:ℝ) :=
        Nat.lt_ceil.mp (mem_range.mp (mem_filter.mp h).1)
      have hv := log_lt_log hrp hlt
      rw [log_rpow hp] at hv
      exact hv.not_ge (row_lower hr).le
  have hlog : log ((0.5 : ℝ)/0.41175) + 1/10^12 ≤ 0.1942 := by
    rw [← le_sub_iff_add_le, log_le_iff_le_exp (by norm_num)]
    refine le_trans ?_ (sum_le_exp_of_nonneg (by norm_num) 6)
    norm_num [sum_range_succ,Nat.factorial]
  refine le_trans ?_ ((BL09.interval_sharp hn (by norm_num) (by norm_num)).trans hlog)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs ?_)
  · refine sum_le_sum fun r hr => one_div_le_one_div_of_le ?_ (sub_le_self _ zero_le_one)
    exact sub_pos.mpr (by exact_mod_cast (row_prime hr).one_lt)
  · intro p h _
    have hpr := (mem_filter.mp (mem_sdiff.mp h).1).2
    exact one_div_nonneg.mpr (sub_nonneg.mpr (by exact_mod_cast hpr.one_le))

private theorem endpoints (hn : threshold ≤ N) :
    (rows N).card * (2 * (N:ℝ)^(0.4999:ℝ)) ≤ 2 * (H N / 10^150) := by
  have hs : rows N ⊆ Icc 1 (Nat.sqrt N) := by
    intro r hr
    exact mem_Icc.mpr ⟨(row_prime hr).pos,
      Nat.le_sqrt.mpr (by simpa only [sq] using (mem_filter.mp hr).2.le)⟩
  have hcard : (rows N).card ≤ Nat.sqrt N := by simpa using card_le_card hs
  have hcs : ((rows N).card:ℝ) ≤ (N:ℝ)^(1/2:ℝ) := by
    rw [← sqrt_eq_rpow]
    refine (Nat.cast_le.mpr hcard).trans (le_sqrt_of_sq_le ?_)
    exact_mod_cast (show (Nat.sqrt N)^2 ≤ N by rw [sq]; exact Nat.sqrt_le N)
  have hp := zero_lt_one.trans (large hn)
  have hl := log_pos (large hn)
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  refine (mul_le_mul_of_nonneg_right hcs (by positivity)).trans
    (le_trans ?_ (Sector.tiny_bound hn))
  rw [← rpow_add hp, Sector.tiny, le_div_iff₀ (by positivity),
    ← log_le_log_iff (by positivity) hp, log_mul (by positivity) (by positivity),
    log_rpow hp, log_pow, Nat.cast_ofNat]
  linarith only [Sector.log_cut (Sector.at_tower hn),hl]

theorem count (hn : threshold ≤ N) (he : Even N)
    (hb : ∀ r ∈ rows N, Uniform (N/r+1)) :
    (OffDiagonal.count N : ℝ) ≤ 6.22412 * H N := by
  rw [count_eq,Nat.cast_sum]
  refine (sum_le_sum fun r hr => row_bound hn he hr (hb r hr)).trans ?_
  rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
  have hp := P13.hpos (above hn)
  linarith only [mul_le_mul_of_nonneg_left (reciprocal hn)
    (by positivity : 0 ≤ 32.05 * H N), endpoints hn, hp]

/-- Adding the diagonal recovers the original high count. -/
theorem highB_upper (hn : threshold ≤ N) (he : Even N)
    (hb : ∀ r ∈ rows N, Uniform (N/r+1)) :
    (Sector.highB N : ℝ) ≤ 6.22413 * H N := by
  have h : (Sector.highB N:ℝ) ≤ (OffDiagonal.count N:ℝ) + (Q06.diagonal N).card := by
    exact_mod_cast OffDiagonal.bound N
  linarith only [h, count hn he hb, Q06.bound hn, P13.hpos (above hn)]

theorem rows_eventual : ∀ᶠ N : ℕ in atTop, ∀ r ∈ rows N, Uniform (N/r+1) := by
  obtain ⟨m, hm⟩ := eventually_atTop.1 uniform_eventual
  filter_upwards [eventually_ge_atTop (m^2)] with N hn r hr
  have h : (m:ℝ) ≤ √(N:ℝ) := le_sqrt_of_sq_le (by exact_mod_cast hn)
  exact hm _ (Nat.cast_le.mp (h.trans (scale hr)))

theorem eventual : ∀ᶠ N : ℕ in atTop, Even N →
    (OffDiagonal.count N : ℝ) ≤ 6.22412 * H N ∧ (Sector.highB N : ℝ) ≤ 6.22413 * H N := by
  filter_upwards [eventually_ge_atTop threshold, rows_eventual] with N hn hb he
  exact ⟨count hn he hb, highB_upper hn he hb⟩

end Article169.BG06
