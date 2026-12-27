import B76N12
import Route52.J15a

/-! An explicit one-residue Selberg upper bound on each progression, followed
by a finite prefix estimate with the actual discrete Abel weights. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 5000000
open scoped Classical
namespace Article169.A77N12
open Charge55 Finset Real Sift Wider51 Abel54 Pool54 F20 Side75A12 B76N12
open private Article169.J15a.harmonic_fiber Article169.J15a.w Article169.J15a.F
  Article169.J15a.log_harmonic from Route52.J15a
variable {N m q D n p : ℕ} {s t : Finset ℕ}

def support (q D : ℕ) := (Y15.family (D+1) D).filter fun s ↦ Disjoint s q.primeFactors
def density (p : ℕ) := (p:ℝ)⁻¹

private theorem primes_of (hs : s ∈ support q D) (hp : p ∈ s) : p.Prime :=
  Y15.all_prime (mem_filter.mp hs).1 hp

private theorem empty (q : ℕ) (hD : 1 ≤ D) : ∅ ∈ support q D :=
  mem_filter.mpr ⟨Y15.empty_mem _ hD,disjoint_empty_left _⟩

private theorem down (q D : ℕ) : ∀ s ∈ support q D, ∀ t ⊆ s, t ∈ support q D := by
  intro s hs t ht
  obtain ⟨ha,hb⟩ := mem_filter.mp hs
  exact mem_filter.mpr ⟨Y15.downward _ _ s ha t ht,Disjoint.mono_left ht hb⟩

private theorem densities (q D : ℕ) :
    ∀ s ∈ support q D, ∀ p ∈ s, 0 < density p ∧ density p < 1 := by
  intro s hs p hp
  have hh : (1:ℝ) < p := by exact_mod_cast (primes_of hs hp).one_lt
  exact ⟨inv_pos.mpr (zero_lt_one.trans hh),inv_lt_one_of_one_lt₀ hh⟩

private theorem size (q D : ℕ) : (support q D).card ≤ D := by
  have hi := V11.modulus_injOn (T := support q D) (fun _ hs _ hp ↦ primes_of hs hp)
  have sub : (support q D).image modulus ⊆ Icc 1 D := by
    intro d hd
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hd
    exact mem_Icc.mpr ⟨Moment.mp (fun _ hp ↦ primes_of hs hp),
      (Y15.mem_family.mp (mem_filter.mp hs).1).2⟩
  have h := card_le_card sub
  rw [card_image_of_injOn hi, Nat.card_Icc] at h
  omega

private theorem key_mem (q : ℕ) (hn : n ∈ Icc 1 D) :
    n.primeFactors \ q.primeFactors ∈ support q D := by
  obtain ⟨hn0,hle⟩ := mem_Icc.mp hn
  have hs : n.primeFactors \ q.primeFactors ⊆ n.primeFactors := sdiff_subset
  refine mem_filter.mpr ⟨Y15.mem_family.mpr ⟨fun p hp ↦ ?_, ?_⟩,disjoint_left.mpr fun _ h ↦ (mem_sdiff.mp h).2⟩
  · have e := (Nat.le_of_dvd hn0 (Nat.dvd_of_mem_primeFactors (hs hp))).trans hle
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le e),Nat.prime_of_mem_primeFactors (hs hp)⟩
  exact (Nat.le_of_dvd hn0 (dvd_trans (prod_dvd_prod_of_subset _ _ (fun p ↦ p) hs)
    (Nat.prod_primeFactors_dvd _))).trans hle

/-- Each harmonic integer is assigned to the support of its prime factors outside q. -/
theorem denominator (hq : 0 < q) (D : ℕ) :
    log ((D:ℝ)+1) * q.totient ≤ Z13.mass density (support q D) * q := by
  have hh : log ((D:ℝ)+1) ≤ Z13.mass density (support q D) * Article169.J15a.F q.primeFactors := by
    refine (Article169.J15a.log_harmonic D).trans ?_
    rw [← sum_fiberwise_of_maps_to (g := fun n : ℕ ↦ n.primeFactors \ q.primeFactors)
      (fun _ hn ↦ key_mem q hn), Z13.mass, sum_mul]
    refine sum_le_sum fun s hs ↦ ?_
    have hpr (p : ℕ) (hp : p ∈ s) := primes_of hs hp
    have heq : Y05.g density s = ∏ p ∈ s, Article169.J15a.w p := by
      simp only [Y05.g,density,Article169.J15a.w,X02.factor,div_eq_mul_inv]
    rw [heq]
    refine Article169.J15a.harmonic_fiber hpr (fun _ hp ↦ Nat.prime_of_mem_primeFactors hp)
      (mem_filter.mp hs).2 ?_
    intro n hn
    obtain ⟨hi,hk⟩ := mem_filter.mp hn
    rw [← hk]
    refine ⟨(mem_Icc.mp hi).1,sdiff_subset,fun p hp ↦ mem_union.mpr ?_⟩
    by_cases h : p ∈ q.primeFactors
    · exact Or.inr h
    · exact Or.inl (mem_sdiff.mpr ⟨hp,h⟩)
  have ht : 0 < (q.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq)
  have hφ : (q.totient:ℝ) = q * ∏ p ∈ q.primeFactors, (1 - (p:ℝ)⁻¹) := by
    have h := congrArg (fun x : ℚ ↦ (x:ℝ)) (Nat.totient_eq_mul_prod_factors q)
    simpa only [Rat.cast_natCast,Rat.cast_mul,Rat.cast_prod,Rat.cast_sub,Rat.cast_one,
      Rat.cast_inv] using h
  have hw : Article169.J15a.F q.primeFactors * (q.totient:ℝ) = q := by
    have ha : (∏ p ∈ q.primeFactors, (1 - (p:ℝ)⁻¹)) ≠ 0 := by
      intro h
      rw [h,mul_zero] at hφ
      exact ht.ne' hφ
    simp only [Article169.J15a.F,X02.factor,prod_inv_distrib,hφ]
    rw [mul_left_comm,inv_mul_cancel₀ ha,mul_one]
  exact (mul_le_mul_of_nonneg_right hh ht.le).trans_eq (by rw [mul_assoc,hw])


def progression (N m q : ℕ) := (Ioc 0 m).filter fun n ↦ n ≡ N [MOD q]

private theorem pair_count (hq : 0 < q) (hs : s ∈ support q D) (ht : t ∈ support q D)
    (N m : ℕ) :
    |(((progression N m q).filter fun n ↦ modulus (s ∪ t) ∣ n).card:ℝ)
      - (m:ℝ) / q * Y05.rho density (s ∪ t)| < 1 := by
  have hp (p : ℕ) (h : p ∈ s ∪ t) : p.Prime :=
    (mem_union.mp h).elim (primes_of hs) (primes_of ht)
  have hd := Moment.mp hp
  have hc : q.Coprime (modulus (s ∪ t)) := by
    refine Nat.coprime_prod_right_iff.mpr fun p h ↦
      ((hp p h).coprime_iff_not_dvd.mpr fun hd' ↦ ?_).symm
    have hf := Nat.mem_primeFactors.mpr ⟨hp p h,hd',hq.ne'⟩
    exact (mem_union.mp h).elim
      (fun ha ↦ disjoint_left.mp (mem_filter.mp hs).2 ha hf)
      (fun ha ↦ disjoint_left.mp (mem_filter.mp ht).2 ha hf)
  obtain ⟨k,hk,hk'⟩ := Nat.chineseRemainder hc N 0
  have heq : ((progression N m q).filter fun n ↦ modulus (s ∪ t) ∣ n) =
      ((Ioc 0 m).filter fun n ↦ n ≡ k [MOD q * modulus (s ∪ t)]) := by
    ext n
    simp only [progression,mem_filter,← Nat.modEq_and_modEq_iff_modEq_mul hc,
      ← Nat.modEq_zero_iff_dvd]
    exact ⟨fun ⟨⟨h1,h2⟩,h3⟩ ↦ ⟨h1,h2.trans hk.symm,h3.trans hk'.symm⟩,
      fun ⟨h1,h2,h3⟩ ↦ ⟨⟨h1,h2.trans hk⟩,h3.trans hk'⟩⟩
  have hr : Y05.rho density (s ∪ t) = ((modulus (s ∪ t):ℝ))⁻¹ := by
    simp only [Y05.rho,density,modulus,Nat.cast_prod,prod_inv_distrib]
  have h := V05.modEq_Ioc_error (Nat.mul_pos hq hd) 0 m k
  rw [Nat.sub_zero,Nat.cast_mul,← div_div,div_eq_mul_inv _ (modulus (s ∪ t):ℝ)] at h
  rwa [heq,hr]

def coeff (q D : ℕ) := Z13.coeff density (support q D)
def test (q D : ℕ) := Z13.test (support q D) (coeff q D)

private theorem pair (hq : 0 < q) (hs : s ∈ support q D) (ht : t ∈ support q D)
    (N m : ℕ) :
    (∑ n ∈ progression N m q, (if ∀ p ∈ s, p ∣ n then coeff q D s else 0) *
      (if ∀ p ∈ t, p ∣ n then coeff q D t else 0)) ≤
      (m:ℝ) / q * (coeff q D s * coeff q D t * Y05.rho density (s ∪ t)) + 1 := by
  have hp (p : ℕ) (h : p ∈ s ∪ t) : p.Prime :=
    (mem_union.mp h).elim (primes_of hs) (primes_of ht)
  have he (n : ℕ) : modulus (s ∪ t) ∣ n ↔
      (∀ p ∈ s, p ∣ n) ∧ (∀ p ∈ t, p ∣ n) := by
    rw [modulus,← Q10.forall_dvd_iff_prod_dvd _ _ hp]
    simp only [mem_union]
    grind
  have hh := pair_count hq hs ht N m
  have hf : |coeff q D s * coeff q D t| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_mul (Z13.coeff_le (down q D) (densities q D) hs)
      (Z13.coeff_le (down q D) (densities q D) ht) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hu := le_abs_self ((coeff q D s * coeff q D t) *
    ((((progression N m q).filter fun n ↦ modulus (s ∪ t) ∣ n).card:ℝ)
      - (m:ℝ) / q * Y05.rho density (s ∪ t)))
  rw [abs_mul] at hu
  have hc := hu.trans ((mul_le_mul hf hh.le (abs_nonneg _) zero_le_one).trans_eq (one_mul _))
  refine le_trans (b := ∑ _ ∈ (progression N m q).filter (fun n ↦ modulus (s ∪ t) ∣ n),
    coeff q D s * coeff q D t) ?_ ?_
  · rw [sum_filter]
    refine le_of_eq (sum_congr rfl fun n _ ↦ ?_)
    simp only [he,mul_ite,ite_mul,mul_zero,zero_mul]
    grind
  · rw [sum_const,nsmul_eq_mul]
    linarith only [hc]

theorem square_bound (hq : 0 < q) (hD : 1 ≤ D) (N m : ℕ) :
    (∑ n ∈ progression N m q, (test q D n)^2) ≤
      (m:ℝ) / q * (1 / Z13.mass density (support q D)) + (D:ℝ)^2 := by
  have h := Z13.exact_main (empty q hD) (down q D) (densities q D)
  have hsize : ((support q D).card:ℝ)^2 ≤ (D:ℝ)^2 := by
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (size q D)) _
  refine le_trans ?_ (add_le_add le_rfl hsize)
  rw [← h]
  have he : ((support q D).card:ℝ)^2 =
      ∑ _ ∈ support q D, ∑ _ ∈ support q D, (1:ℝ) := by simp [sq]
  rw [he]
  simp only [test,Z13.test,sq,sum_mul_sum]
  simp only [mul_sum,← sum_add_distrib]
  rw [sum_comm (s := progression N m q)]
  refine sum_le_sum fun s hs ↦ ?_
  rw [sum_comm (s := progression N m q)]
  exact sum_le_sum fun t ht ↦ pair hq hs ht N m

private theorem test_prime (hD : 1 ≤ D) (hp : p.Prime) (hlt : D < p) (q : ℕ) :
    test q D p = 1 := by
  rw [test,Z13.test,sum_eq_single_of_mem ∅ (empty q hD)]
  · simp [coeff,Z13.coeff_empty (empty q hD) (densities q D)]
  intro s hs hne
  obtain ⟨r,hr⟩ := nonempty_iff_ne_empty.mpr hne
  have hr' := mem_range.mp (mem_filter.mp (Y15.allowed (mem_filter.mp hs).1 hr)).1
  refine ite_eq_right fun hd ↦ ?_
  have he := (Nat.prime_dvd_prime_iff_eq (primes_of hs hr) hp).mp (hd r hr)
  omega

theorem pool_majorant (hq : 0 < q) (hD : 1 ≤ D) (N m : ℕ) :
    poolLog N m q ≤ ((m:ℝ) / q * (1 / Z13.mass density (support q D)) +
        (D:ℝ)^2 + D) * log N := by
  let u := ((pool N).filter (fun p ↦ p ≤ m)).filter (fun p ↦ p ≡ N [MOD q])
  have facts {p : ℕ} (h : p ∈ u) : p.Prime ∧ p < N ∧ p ∈ progression N m q := by
    obtain ⟨ha,hb⟩ := mem_filter.mp h
    obtain ⟨hc,hd⟩ := mem_filter.mp ha
    obtain ⟨he,hf⟩ := mem_filter.mp (mem_filter.mp hc).1
    exact ⟨hf,mem_range.mp he,mem_filter.mpr ⟨mem_Ioc.mpr ⟨hf.pos,hd⟩,hb⟩⟩
  rw [poolLog,← sum_filter]
  refine le_trans (b := ∑ _ ∈ u, log N) (sum_le_sum fun p h ↦ log_le_log
    (Nat.cast_pos.mpr (facts h).1.pos) (Nat.cast_le.mpr (facts h).2.1.le)) ?_
  rw [sum_const,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (log_natCast_nonneg N)
  have hs : u.filter (fun p ↦ ¬ D < p) ⊆ Ioc 0 D := by
    intro p h
    obtain ⟨hu,hp⟩ := mem_filter.mp h
    exact mem_Ioc.mpr ⟨(facts hu).1.pos,le_of_not_gt hp⟩
  have hsm := card_le_card hs
  rw [Nat.card_Ioc,Nat.sub_zero] at hsm
  have hl : u.filter (fun p ↦ D < p) ⊆ progression N m q :=
    fun p h ↦ (facts (mem_filter.mp h).1).2.2
  rw [← card_filter_add_card_filter_not (s := u) (fun p ↦ D < p),Nat.cast_add]
  refine add_le_add ?_ (Nat.cast_le.mpr hsm)
  refine le_trans ?_ ((sum_le_sum_of_subset_of_nonneg (f := fun n ↦ (test q D n)^2)
    hl (fun _ _ _ ↦ sq_nonneg _)).trans (square_bound hq hD N m))
  have he : (∑ n ∈ u.filter (fun p ↦ D < p), (test q D n)^2) =
      ∑ _ ∈ u.filter (fun p ↦ D < p), (1:ℝ) := by
    refine sum_congr rfl fun p h ↦ ?_
    obtain ⟨ha,hb⟩ := mem_filter.mp h
    rw [test_prime hD (facts ha).1 hb,one_pow]
  rw [he,sum_const,nsmul_eq_mul,mul_one]

def level (N : ℕ) := ⌊(N:ℝ) ^ (0.25:ℝ)⌋₊

private theorem level_pos (hn : threshold ≤ N) : 1 ≤ level N := by
  have hN : 1 ≤ (N:ℝ) := by exact_mod_cast (show 1 < N from above hn).le
  apply Nat.le_floor
  rw [Nat.cast_one]
  exact Real.one_le_rpow hN (by norm_num)

private theorem main_term (hn : threshold ≤ N) (hq : 0 < q) (m : ℕ) :
    (m:ℝ) / q * (1 / Z13.mass density (support q (level N))) * log N ≤
      4 * ((m:ℝ) / q.totient) := by
  have hN : 0 < (N:ℝ) := by exact_mod_cast zero_lt_one.trans (above hn)
  have hp : 0 < (q:ℝ) := Nat.cast_pos.mpr hq
  have ht : 0 < (q.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq)
  have hm := Z13.mass_pos (empty q (level_pos hn)) (densities q (level N))
  have hl := log_le_log (by positivity : 0 < (N:ℝ) ^ (0.25:ℝ))
    (Nat.lt_floor_add_one ((N:ℝ) ^ (0.25:ℝ))).le
  rw [log_rpow hN] at hl
  have h : log N * (q.totient:ℝ) ≤ 4 * (Z13.mass density (support q (level N)) * q) := by
    change 0.25 * log N ≤ log ((level N:ℝ)+1) at hl
    linarith only [mul_le_mul_of_nonneg_right hl ht.le,denominator hq (level N)]
  field_simp
  linarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg m)]


/-- The square and the small-prime exceptional set together cost two square roots. -/
private theorem level_error (hn : threshold ≤ N) :
    (level N:ℝ)^2 + level N ≤ 2 * √(N:ℝ) := by
  have h : (1:ℝ) ≤ level N := by exact_mod_cast level_pos hn
  have hh : (level N:ℝ)^2 ≤ √(N:ℝ) := by
    refine (pow_le_pow_left₀ (Nat.cast_nonneg _)
      (Nat.floor_le (by positivity : 0 ≤ (N:ℝ) ^ (0.25:ℝ))) 2).trans_eq ?_
    rw [← Real.rpow_mul_natCast (by positivity),sqrt_eq_rpow]
    norm_num
  linarith only [hh,le_self_pow₀ h (by decide : 2 ≠ 0)]

open Chebyshev
/-- For all inclusive prefixes, with the center subtracted before taking moduli. -/
theorem progression_bound (hn : threshold ≤ N) (hm : m ≤ N-2) (hq : 0 < q) :
    Prefix54.err N m q ≤ 3 * ((m:ℝ) / q.totient) + 6 * √(N:ℝ) * log N := by
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have hl := log_pos hN
  have hs : 1 ≤ √(N:ℝ) := le_sqrt_of_sq_le (by simpa using hN.le)
  have hu := powers_le (show (m:ℝ) ≤ N by exact_mod_cast hm.trans (Nat.sub_le N 2)) q N
  obtain ⟨_,hhi⟩ := thetaAP_sub_logAP hm (above hn) q
  have hpool := pool_majorant hq (level_pos hn) N m
  have hψ : 0 ≤ psiAP m q N := sum_nonneg fun _ _ ↦ ArithmeticFunction.vonMangoldt_nonneg
  have hm0 : 0 ≤ (m:ℝ) / q.totient := by positivity
  rw [Prefix54.err,abs_le]
  constructor
  · linarith only [hm0,hψ,show 0 ≤ √(N:ℝ) * log N by positivity]
  · linarith only [hu,le_abs_self (psiAP m q N - thetaAP m q N),hhi,hpool,
      main_term hn hq m,mul_le_mul_of_nonneg_right (level_error hn) hl.le,
      psi_sub_theta_le hN.le,mul_le_mul_of_nonneg_right hs hl.le,hl]

/-- Euler correction for summing the reciprocals of the totients of odd moduli. -/
private def factor (p : ℕ) : ℝ := 1 / ((p:ℝ)-1)
private def localFactor (p : ℕ) := 1 + factor p * (p:ℝ)⁻¹
private def initial : Finset ℕ := {3,5,7,11,13,17,19}

private theorem product_bound (s : Finset ℕ) (hp : ∀ p ∈ s, p.Prime ∧ 2 < p) :
    (∏ p ∈ s, localFactor p) ≤ 1.29634 := by
  let u := s ∪ initial
  have hu (p : ℕ) (h : p ∈ u) : p.Prime ∧ 2 < p := by
    rcases mem_union.mp h with h|h
    · exact hp p h
    · exact (show ∀ p ∈ initial, Nat.Prime p ∧ 2 < p by decide) p h
  have hl (p : ℕ) (h : p ∈ u) : 1 ≤ localFactor p := by
    have ht : 2 < (p:ℝ) := by exact_mod_cast (hu p h).2
    exact le_add_of_nonneg_right (mul_nonneg (div_nonneg zero_le_one (by linarith))
      (by positivity))
  have hc (p : ℕ) (h : p ∈ u) : 0 ≤ cFactor p := by
    have ht : 2 < (p:ℝ) := by exact_mod_cast (hu p h).2
    rw [cFactor,sub_nonneg,div_le_one (pow_pos (by linarith : 0 < (p:ℝ)-1) _)]
    exact one_le_pow₀ (by linarith)
  have he (p : ℕ) (h : p ∈ u) : localFactor p * cFactor p ≤ 1 := by
    have ht : 2 < (p:ℝ) := by exact_mod_cast (hu p h).2
    have ht' : 0 < (p:ℝ) - 1 := by linarith
    have ht0 : 0 < (p:ℝ) := by linarith
    unfold localFactor factor cFactor
    field_simp
    linarith
  have hx : (∏ p ∈ u, localFactor p) * 0.66004 ≤ 0.855636 := by
    refine (mul_le_mul_of_nonneg_left
      (G13.c2_lower.trans (Moment.finite_ge_c2 u hu))
      (prod_nonneg fun p h ↦ zero_le_one.trans (hl p h))).trans ?_
    rw [← prod_mul_distrib]
    refine (prod_le_prod_of_subset_of_le_one₀ (show initial ⊆ u from subset_union_right)
      (fun p h ↦ mul_nonneg (zero_le_one.trans (hl p h)) (hc p h))
      (fun p h _ ↦ he p h)).trans ?_
    norm_num [initial,localFactor,factor,cFactor]
  have hsub : (∏ p ∈ s, localFactor p) ≤ ∏ p ∈ u, localFactor p :=
    prod_le_prod_of_subset_of_one_le₀ subset_union_left
      (fun p h ↦ zero_le_one.trans (hl p (mem_union_left _ h))) (fun p h _ ↦ hl p h)
  linarith only [hx,hsub]


private def base (N : ℕ) := (slice N).biUnion Nat.primeFactors
private def weight (s : Finset ℕ) := ∏ p ∈ s, factor p

private theorem base_spec (he : Even N) (p : ℕ) (h : p ∈ base N) : p.Prime ∧ 2 < p := by
  obtain ⟨q,hq,hp⟩ := mem_biUnion.mp h
  obtain ⟨pr,hd,_⟩ := Nat.mem_primeFactors.mp hp
  have hne : p ≠ 2 := by
    intro hh
    subst p
    exact Nat.prime_two.coprime_iff_not_dvd.mp
      (Nat.Coprime.of_dvd_left hd (mem_filter.mp hq).2) (even_iff_two_dvd.mp he)
  exact ⟨pr,lt_of_le_of_ne pr.two_le (Ne.symm hne)⟩

private theorem weight_pos (he : Even N) (hs : s ∈ (base N).powerset) : 0 ≤ weight s := by
  refine prod_nonneg fun p hp ↦ div_nonneg zero_le_one (sub_nonneg.mpr ?_)
  exact_mod_cast (base_spec he p (mem_powerset.mp hs hp)).1.one_le

private theorem expand (he : Even N) (hq : q ∈ slice N) :
    (q.totient:ℝ)⁻¹ ≤ ∑ s ∈ (base N).powerset,
      weight s * (if modulus s ∣ q then (q:ℝ)⁻¹ else 0) := by
  have hφ : (q.totient:ℝ) = q * ∏ p ∈ q.primeFactors, (1 - (p:ℝ)⁻¹) := by
    have h := congrArg (fun x : ℚ ↦ (x:ℝ)) (Nat.totient_eq_mul_prod_factors q)
    simpa only [Rat.cast_natCast,Rat.cast_mul,Rat.cast_prod,Rat.cast_sub,Rat.cast_one,
      Rat.cast_inv] using h
  have sub : q.primeFactors ⊆ base N := fun _ hp ↦ mem_biUnion.mpr ⟨q,hq,hp⟩
  have hf : (∏ p ∈ q.primeFactors, (1 - (p:ℝ)⁻¹))⁻¹ =
      ∏ p ∈ q.primeFactors, (1 + factor p) := by
    rw [← prod_inv_distrib]
    refine prod_congr rfl fun p hp ↦ ?_
    have hp1 : (1:ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
    have hp0 := zero_lt_one.trans hp1
    have hp2 : 0 < (p:ℝ)-1 := by linarith
    rw [show 1 - (p:ℝ)⁻¹ = ((p:ℝ)-1)/p by field_simp,factor]
    field_simp
    ring
  rw [hφ,mul_inv_rev,hf,prod_one_add,sum_mul]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (powerset_mono.mpr sub)
    (fun s hs _ ↦ mul_nonneg (weight_pos he hs) (ite_nonneg (by positivity) le_rfl)))
  refine sum_le_sum fun s hs ↦ ?_
  have hd : modulus s ∣ q :=
    dvd_trans (prod_dvd_prod_of_subset _ _ (fun p ↦ p) (mem_powerset.mp hs))
      (Nat.prod_primeFactors_dvd q)
  rw [ite_eq_left hd]
  exact le_rfl

/-- No asymptotic constant. The Euler correction is bounded with a finite prime product. -/
theorem phi_sum (hn : threshold ≤ N) (he : Even N) :
    ∑ q ∈ slice N, (q.totient:ℝ)⁻¹ ≤ 0.324021 * log N := by
  have hl := log_natCast_nonneg N
  refine (sum_le_sum fun q hq ↦ expand he hq).trans ?_
  rw [sum_comm]
  refine le_trans (b := 0.249950002 * log N * ∏ p ∈ base N, localFactor p) ?_ ?_
  · simp only [localFactor,prod_one_add,mul_sum]
    refine sum_le_sum fun s hs ↦ ?_
    rw [← mul_sum,← sum_filter]
    refine (mul_le_mul_of_nonneg_left (A76N12.reciprocal hn he (modulus s))
      (weight_pos he hs)).trans_eq ?_
    simp only [weight,modulus,Nat.cast_prod,prod_mul_distrib,prod_inv_distrib]
    ring
  · linarith only [mul_le_mul_of_nonneg_left (product_bound _ (base_spec he)) hl,hl]

/-- A logarithm saved over B76N12.precise for the same complete, finite slice. -/
theorem all_prefixes (hn : threshold ≤ N) (he : Even N) (hm : m ≤ N-2) :
    discrepancy N m ≤ 0.972063 * m * log N + (N:ℝ) / (1+log N)^136 := by
  have hl := log_natCast_nonneg N
  have hc : (slice N).card ≤ capN N := by
    refine (card_le_card (show slice N ⊆ Icc 1 (capN N) from filter_subset _ _)).trans ?_
    rw [Nat.card_Icc]; omega
  unfold discrepancy
  refine (sum_le_sum fun q hq ↦ progression_bound hn hm
    (show 0 < q from (mem_Icc.mp (mem_filter.mp hq).1).1)).trans ?_
  rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul]
  apply add_le_add
  · simp only [div_eq_mul_inv,← mul_sum]
    change 3 * ((m:ℝ) * ∑ q ∈ slice N, (q.totient:ℝ)⁻¹) ≤ _
    linarith only [mul_le_mul_of_nonneg_left (phi_sum hn he) (Nat.cast_nonneg m)]
  · exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (by positivity)).trans
      (B76N12.power_cost hn)


private theorem cn (N : ℕ) : 0.66004 ≤ CN N := by
  apply le_trans G13.c2_lower
  have hp : 0 ≤ C2 := le_trans (by norm_num) G13.c2_lower
  unfold CN
  apply le_mul_of_one_le_right hp
  suffices hx : ∀ s : Finset ℕ, (∀ p ∈ s, 2 < p) →
      (1:ℝ) ≤ ∏ p ∈ s, ((p:ℝ)-1)/((p:ℝ)-2) from
    hx _ (fun _ h ↦ (Finset.mem_filter.mp h).2)
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hm ih =>
    intro hv
    rw [Finset.prod_insert hm]
    have h : (2:ℝ) < p := by exact_mod_cast hv p (Finset.mem_insert_self _ _)
    exact one_le_mul_of_one_le_of_one_le ((one_le_div (by linarith)).mpr (by linarith))
      (ih fun r hr ↦ hv r (Finset.mem_insert_of_mem hr))

/-- The first block is the one already verified by B76N12.prefix135. -/
def first (N : ℕ) : ℝ := 10.287 * N / (1+log N)^137

private theorem log_floor (hn : threshold ≤ N) (hy : first N ≤ m) :
    0.99999999 * log N ≤ log m := by
  have hN : 0 < (N:ℝ) := by exact_mod_cast zero_lt_one.trans (above hn)
  have hl : 0 < log N := by linarith only [K15.huge hn]
  have ha : 0 < 1+log N := by positivity
  have hb := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr ha)
  rw [Real.log_sqrt ha.le] at hb
  have hd : √(1+log N) < log N / 10^12 := by
    rw [Real.sqrt_lt (by positivity) (by positivity)]
    have ht : (10:ℝ)^30 ≤ log N := by linarith only [K15.huge hn]
    nlinarith only [ht,mul_nonneg (sub_nonneg.mpr ht) hl.le]
  have hm : (N:ℝ) / (1+log N)^137 ≤ m :=
    le_trans (div_le_div_of_nonneg_right (by linarith only [hN]) (by positivity)) hy
  have hh := log_le_log (by positivity) hm
  rw [log_div hN.ne' (by positivity),log_pow,Nat.cast_ofNat] at hh
  linarith only [hh,hb,hd,hl]

private theorem tiny135 (hn : threshold ≤ N) :
    (N:ℝ) / (1+log N)^135 ≤ H N / 10^150 := by
  have hl := log_natCast_nonneg N
  exact (div_le_div_of_nonneg_left (Nat.cast_nonneg N)
    (by positivity : 0 < (1+log N)^12)
    (pow_le_pow_right₀ (by linarith : 1 ≤ 1+log N) (by decide : 12 ≤ 135))).trans
      (Sector.tiny_bound hn)

/-! A varying sieve level. The integral of the varying coefficient is
charged over disjoint intervals in the logarithms of odd multiples. -/
def slope (L x : ℝ) := 2 * L / (0.9999 * L - x) - 1
private def primitive (L x : ℝ) :=
  2 * L * (log (0.9998 * L) - log (0.9998 * L - x)) - x

private theorem step {L x y : ℝ} (hl : 10^16 ≤ L) (_hx : 0 ≤ x) (hxy : x ≤ y)
    (hy : y ≤ 0.4999 * L) :
    (2 * L / (0.9998 * L - x) - 1) * (y-x) ≤ primitive L y - primitive L x := by
  have ha : 0 < 0.9998 * L - x := by linarith
  have hb : 0 < 0.9998 * L - y := by linarith
  have h := log_le_sub_one_of_pos (div_pos hb ha)
  rw [log_div hb.ne' ha.ne'] at h
  have h' : (y-x)/(0.9998 * L - x) ≤
      log (0.9998 * L - x) - log (0.9998 * L - y) := by
    rw [le_sub_iff_add_le,← add_sub_cancel_right (log (0.9998 * L - x)) (0:ℝ)]
    have he : (y-x)/(0.9998 * L - x) = 1 - (0.9998 * L - y)/(0.9998 * L - x) := by
      field_simp
      ring
    linarith only [he,h]
  unfold primitive
  rw [sub_mul,div_mul_eq_mul_div, mul_div_assoc]
  linarith only [mul_le_mul_of_nonneg_left h' (by linarith : 0 ≤ 2 * L)]

private theorem mono {L x y : ℝ} (hl : 10^16 ≤ L) (hx : 0 ≤ x) (hxy : x ≤ y)
    (hy : y ≤ 0.4999 * L) : primitive L x ≤ primitive L y := by
  have h : 1 ≤ 2 * L / (0.9998 * L - x) :=
    (one_le_div (by linarith)).mpr (by linarith)
  exact sub_nonneg.mp ((mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hxy)).trans
    (step hl hx hxy hy))

private theorem local_step {L x y δ : ℝ} (hl : 10^16 ≤ L) (hx : 0 ≤ x)
    (hd : 0 ≤ δ) (hd' : δ ≤ 2) (hxy : δ ≤ y-x) (hy : y ≤ 0.4999 * L) :
    slope L y * δ ≤ primitive L y - primitive L x := by
  have h0 : x ≤ y-δ := by linarith
  have h1 : y-δ ≤ y := by linarith
  have h := step hl (hx.trans h0) h1 hy
  rw [sub_sub_cancel] at h
  refine le_trans ?_ (h.trans (sub_le_sub_left (mono hl hx h0 (h1.trans hy)) _))
  exact mul_le_mul_of_nonneg_right (sub_le_sub_right
    (div_le_div_of_nonneg_left (by linarith) (by linarith) (by linarith)) _) hd

private theorem slope_facts {L x : ℝ} (hl : 10^16 ≤ L) (hx : 0 ≤ x)
    (hy : x ≤ 0.4999 * L) : 1 ≤ slope L x ∧ slope L x ≤ 3 := by
  unfold slope
  have h0 : 0 < 0.9999 * L - x := by linarith
  rw [le_sub_iff_add_le,sub_le_iff_le_add,le_div_iff₀ h0,div_le_iff₀ h0]
  constructor <;> linarith

private theorem log_limit (hn : threshold ≤ N) (hq : q ∈ slice N) :
    log q ≤ 0.4999 * log N := by
  obtain ⟨h1,h2⟩ := mem_Icc.mp (mem_filter.mp hq).1
  have hN : 0 < (N:ℝ) := by exact_mod_cast zero_lt_one.trans (above hn)
  have hu := (Nat.cast_le.mpr h2 : (q:ℝ) ≤ capN N).trans
    (Nat.floor_le (by positivity : 0 ≤ (N:ℝ)^(0.4999:ℝ)))
  exact (log_le_log (Nat.cast_pos.mpr h1) hu).trans_eq (log_rpow hN _)

private theorem gap {d r : ℕ} (he : Even N) (hr : r ∈ A76N12.multiples N d)
    (hq : q ∈ A76N12.multiples N d) (hlt : r < q) :
    (2:ℝ) * d / q ≤ log q - log r := by
  obtain ⟨hs,hd⟩ := mem_filter.mp hr
  obtain ⟨ht,hf⟩ := mem_filter.mp hq
  have h1 : 0 < r := (mem_Icc.mp (mem_filter.mp hs).1).1
  have h2 : 0 < q := h1.trans hlt
  have ho {a : ℕ} (h : a ∈ slice N) : Odd a :=
    Nat.coprime_two_right.mp (Nat.Coprime.of_dvd_right
      (even_iff_two_dvd.mp he) (mem_filter.mp h).2)
  have ha := ho (A76N12.down hs (Nat.div_dvd_of_dvd hd))
  have hb := ho (A76N12.down ht (Nat.div_dvd_of_dvd hf))
  have hh : r / d < q / d := by
    by_contra! h
    have hu := Nat.mul_le_mul_right d h
    rw [Nat.div_mul_cancel hd,Nat.div_mul_cancel hf] at hu
    omega
  rw [Nat.odd_iff] at ha hb
  have hu := Nat.mul_le_mul_right d (show r/d+2 ≤ q/d by omega)
  rw [Nat.add_mul,Nat.div_mul_cancel hd,Nat.div_mul_cancel hf] at hu
  have hp : 0 < (r:ℝ) := Nat.cast_pos.mpr h1
  have hp' : 0 < (q:ℝ) := Nat.cast_pos.mpr h2
  have h := log_le_sub_one_of_pos (div_pos hp hp')
  rw [log_div hp.ne' hp'.ne',le_sub_iff_add_le,le_div_iff₀ hp'] at h
  rw [div_le_iff₀ hp']
  linarith only [h,show (r:ℝ)+2*d ≤ q by exact_mod_cast hu]

private theorem integrated (hn : threshold ≤ N) (he : Even N) {d : ℕ} (hd : 0 < d)
    (s : Finset ℕ) (hs : s ⊆ A76N12.multiples N d) {b : ℝ}
    (hb : 0 ≤ b) (hb' : b ≤ 0.4999 * log N) (hu : ∀ q ∈ s, log q ≤ b) :
    (∑ q ∈ s, slope (log N) (log q) * (2 * d / (q:ℝ))) ≤ 6 + primitive (log N) b := by
  have hl := Sector.at_tower hn
  have hp {x : ℝ} (h : 0 ≤ x) (hh : x ≤ 0.4999 * log N) : 0 ≤ primitive (log N) x := by
    simpa [primitive] using mono hl le_rfl h hh
  induction s using Finset.induction_on_max generalizing b with
  | empty => rw [sum_empty]; exact add_nonneg (by norm_num) (hp hb hb')
  | insert q s hmax ih =>
    have hq := hs (mem_insert_self q s)
    have hq' := (mem_filter.mp hq).1
    have hq0 : 0 < q := (mem_Icc.mp (mem_filter.mp hq').1).1
    have hqr : 0 < (q:ℝ) := Nat.cast_pos.mpr hq0
    have ha := log_natCast_nonneg q
    have hc := hu q (mem_insert_self _ _)
    have hh : 2 * (d:ℝ) / q ≤ 2 := by
      rw [div_le_iff₀ hqr]
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.le_of_dvd hq0
        (mem_filter.mp hq).2)) (by norm_num)
    rw [sum_insert (fun h ↦ (hmax q h).false)]
    refine le_trans ?_ (add_le_add (le_refl (6:ℝ)) (mono hl ha hc hb'))
    rcases s.eq_empty_or_nonempty with rfl | hne
    · rw [sum_empty,add_zero]
      exact (mul_le_mul (slope_facts hl ha (hc.trans hb')).2 hh (by positivity)
        (by norm_num)).trans (by linarith only [hp ha (hc.trans hb')])
    · let r := s.max' hne
      have hr : r ∈ s := max'_mem _ _
      have sub : s ⊆ A76N12.multiples N d := fun _ h ↦ hs (mem_insert_of_mem h)
      have hr' := (mem_filter.mp (sub hr)).1
      have hdif := local_step hl (log_natCast_nonneg r) (by positivity) hh
        (gap he (sub hr) hq (hmax r hr)) (hc.trans hb')
      have hi := ih sub (log_natCast_nonneg r) (log_limit hn hr') (fun p h ↦
        log_le_log (Nat.cast_pos.mpr (mem_Icc.mp
          (mem_filter.mp (mem_filter.mp (sub h)).1).1).1) (Nat.cast_le.mpr (le_max' _ p h)))
      linarith only [hi,hdif]

private theorem harmonic (hn : threshold ≤ N) (he : Even N) {d : ℕ} (hd : 0 < d) :
    ∑ q ∈ A76N12.multiples N d, slope (log N) (log q) * (q:ℝ)⁻¹ ≤
      0.443199 * log N * (d:ℝ)⁻¹ := by
  have hl := Sector.at_tower hn
  have hp : 0 < log N := by linarith only [hl]
  have hr : 0 < (d:ℝ) := Nat.cast_pos.mpr hd
  have h := integrated hn he hd (A76N12.multiples N d) (Subset.refl _)
    (by positivity : 0 ≤ 0.4999 * log N) le_rfl
    (fun _ h ↦ log_limit hn (mem_filter.mp h).1)
  have heq : log (0.9998 * log N) - log (0.9998 * log N - 0.4999 * log N) =
      log 2 := by
    rw [← log_div (by positivity) (by linarith : 0.9998 * log N - 0.4999 * log N ≠ 0)]
    congr 1
    rw [div_eq_iff (by linarith : 0.9998 * log N - 0.4999 * log N ≠ 0)]
    ring
  rw [primitive,heq] at h
  rw [← div_eq_mul_inv,le_div_iff₀ hr,sum_mul]
  have h' : 2 * ∑ q ∈ A76N12.multiples N d,
        slope (log N) (log q) * (q:ℝ)⁻¹ * d ≤
      6 + (2 * log N * log 2 - 0.4999 * log N) := by
    rw [mul_sum]
    refine le_trans (le_of_eq (sum_congr rfl fun q _ ↦ ?_)) h
    ring
  linarith only [h',mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le hp.le,hl]

theorem weighted_phi (hn : threshold ≤ N) (he : Even N) :
    ∑ q ∈ slice N, slope (log N) (log q) * (q.totient:ℝ)⁻¹ ≤ 0.574537 * log N := by
  have hl := log_natCast_nonneg N
  refine (sum_le_sum fun q hq ↦ mul_le_mul_of_nonneg_left (expand he hq)
    (zero_le_one.trans (slope_facts (Sector.at_tower hn) (log_natCast_nonneg q)
      (log_limit hn hq)).1)).trans ?_
  simp only [mul_sum]
  rw [sum_comm]
  refine le_trans (b := 0.443199 * log N * ∏ p ∈ base N, localFactor p) ?_ ?_
  · simp only [localFactor,prod_one_add,mul_sum]
    refine sum_le_sum fun s hs ↦ ?_
    have hd := Moment.mp (t := s) (fun p h ↦ (base_spec he p (mem_powerset.mp hs h)).1)
    have h := mul_le_mul_of_nonneg_left (harmonic hn he hd) (weight_pos he hs)
    rw [A76N12.multiples,sum_filter,mul_sum] at h
    refine le_trans ?_ (h.trans_eq ?_)
    · refine le_of_eq (sum_congr rfl fun q _ ↦ ?_)
      simp only [mul_ite,mul_zero]
      split <;> ring
    · simp only [weight,modulus,Nat.cast_prod,prod_mul_distrib,prod_inv_distrib]
      ring
  · linarith only [mul_le_mul_of_nonneg_left (product_bound _ (base_spec he)) hl,hl]

def radius (N q : ℕ) := 0.9999 * log N - log q
def wide (N q : ℕ) := ⌊exp (radius N q / 2)⌋₊

private theorem radius_pos (hn : threshold ≤ N) (hq : q ∈ slice N) : 0 < radius N q := by
  unfold radius
  linarith only [log_limit hn hq,Sector.at_tower hn]

private theorem wide_pos (hn : threshold ≤ N) (hq : q ∈ slice N) : 1 ≤ wide N q := by
  apply Nat.le_floor
  rw [Nat.cast_one]
  exact Real.one_le_exp_iff.mpr (by linarith only [radius_pos hn hq])

private theorem wide_error (hn : threshold ≤ N) (hq : q ∈ slice N) :
    (wide N q:ℝ)^2 + wide N q ≤ 2 * (N:ℝ)^(0.9999:ℝ) * (q:ℝ)⁻¹ := by
  have hN : 0 < (N:ℝ) := by exact_mod_cast zero_lt_one.trans (above hn)
  have hp : 0 < (q:ℝ) := Nat.cast_pos.mpr (mem_Icc.mp (mem_filter.mp hq).1).1
  have h : (1:ℝ) ≤ wide N q := by exact_mod_cast wide_pos hn hq
  have hh : (wide N q:ℝ)^2 ≤ (N:ℝ)^(0.9999:ℝ) * (q:ℝ)⁻¹ := by
    refine (pow_le_pow_left₀ (Nat.cast_nonneg _)
      (Nat.floor_le (exp_pos (radius N q / 2)).le) 2).trans_eq ?_
    rw [sq,← exp_add,add_halves,radius,exp_sub,exp_log hp,
      Real.rpow_def_of_pos hN,mul_comm (log N),div_eq_mul_inv]
  linarith only [hh,le_self_pow₀ h (by decide : 2 ≠ 0)]


private theorem wide_main (hn : threshold ≤ N) (hq : q ∈ slice N) (m : ℕ) :
    (m:ℝ) / q * (1 / Z13.mass density (support q (wide N q))) * log N ≤
      (slope (log N) (log q) + 1) * ((m:ℝ) / q.totient) := by
  have hq' : 0 < q := (mem_Icc.mp (mem_filter.mp hq).1).1
  have hp : 0 < (q:ℝ) := Nat.cast_pos.mpr hq'
  have ht : 0 < (q.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq')
  have hm := Z13.mass_pos (empty q (wide_pos hn hq)) (densities q (wide N q))
  have hl := log_le_log (exp_pos (radius N q / 2))
    (Nat.lt_floor_add_one (exp (radius N q / 2))).le
  rw [log_exp] at hl
  change radius N q / 2 ≤ log ((wide N q:ℝ)+1) at hl
  have h : radius N q * (q.totient:ℝ) ≤
      2 * (Z13.mass density (support q (wide N q)) * q) := by
    linarith only [mul_le_mul_of_nonneg_right hl ht.le,denominator hq' (wide N q)]
  have hr := radius_pos hn hq
  rw [slope,sub_add_cancel]
  change _ ≤ 2 * log N / radius N q * ((m:ℝ) / q.totient)
  field_simp
  linarith only [mul_le_mul_of_nonneg_left h
    (mul_nonneg (Nat.cast_nonneg m) (log_natCast_nonneg N))]

theorem varying_progression (hn : threshold ≤ N) (hm : m ≤ N-2) (hq : q ∈ slice N) :
    Prefix54.err N m q ≤
      (m:ℝ) * (slope (log N) (log q) * (q.totient:ℝ)⁻¹) +
      2 * (N:ℝ)^(0.9999:ℝ) * log N * (q:ℝ)⁻¹ + 6 * √(N:ℝ) * log N := by
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have hl := log_pos hN
  have hs : 1 ≤ √(N:ℝ) := le_sqrt_of_sq_le (by simpa using hN.le)
  have hu := powers_le (show (m:ℝ) ≤ N by exact_mod_cast hm.trans (Nat.sub_le N 2)) q N
  obtain ⟨_,hhi⟩ := thetaAP_sub_logAP hm (above hn) q
  have hpool := pool_majorant (show 0 < q from (mem_Icc.mp (mem_filter.mp hq).1).1)
    (wide_pos hn hq) N m
  have hψ : 0 ≤ psiAP m q N := sum_nonneg fun _ _ ↦ ArithmeticFunction.vonMangoldt_nonneg
  have hm0 : 0 ≤ (m:ℝ) / q.totient := by positivity
  have hsl := (slope_facts (Sector.at_tower hn) (log_natCast_nonneg q) (log_limit hn hq)).1
  have heq : (m:ℝ) * (slope (log N) (log q) * (q.totient:ℝ)⁻¹) =
      slope (log N) (log q) * ((m:ℝ) / q.totient) := by ring
  rw [heq,Prefix54.err,abs_le]
  constructor
  · linarith only [hψ,mul_le_mul_of_nonneg_right hsl hm0,
      show 0 ≤ 2 * (N:ℝ)^(0.9999:ℝ) * log N * (q:ℝ)⁻¹ by positivity,
      show 0 ≤ √(N:ℝ) * log N by positivity]
  · linarith only [hu,le_abs_self (psiAP m q N - thetaAP m q N),hhi,hpool,
      wide_main hn hq m,mul_le_mul_of_nonneg_right (wide_error hn hq) hl.le,
      psi_sub_theta_le hN.le,mul_le_mul_of_nonneg_right hs hl.le,hl]

private theorem varying_cost (hn : threshold ≤ N) :
    2 * (N:ℝ)^(0.9999:ℝ) * log N * (0.249950002 * log N) ≤
      (N:ℝ) / (1 + log N)^136 := by
  have hN : 0 < (N:ℝ) := by exact_mod_cast zero_lt_one.trans (above hn)
  have hl : 0 < log N := by linarith only [K15.huge hn]
  have ha : 0 < 1+log N := by positivity
  have hb := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr ha)
  rw [Real.log_sqrt ha.le] at hb
  have hd : √(1+log N) < log N / 10000000 := by
    rw [Real.sqrt_lt (by positivity) (by positivity)]
    have ht := Sector.at_tower hn
    nlinarith only [ht,mul_nonneg (sub_nonneg.mpr ht) hl.le]
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) hl.ne',
    log_mul (by norm_num) (by positivity),log_rpow hN,log_mul (by norm_num) hl.ne',
    log_div hN.ne' (by positivity),log_pow,Nat.cast_ofNat]
  linarith only [hd,hb,Sector.at_tower hn,Real.log_two_lt_d9,
    log_le_sub_one_of_pos (by norm_num : (0:ℝ)<0.249950002),
    log_le_log hl (show log N ≤ 1+log N by linarith)]

theorem varying_all (hn : threshold ≤ N) (he : Even N) (hm : m ≤ N-2) :
    discrepancy N m ≤ 0.574537 * m * log N + 2 * ((N:ℝ) / (1+log N)^136) := by
  have hl := log_natCast_nonneg N
  have hc : (slice N).card ≤ capN N := by
    refine (card_le_card (show slice N ⊆ Icc 1 (capN N) from filter_subset _ _)).trans ?_
    rw [Nat.card_Icc]; omega
  unfold discrepancy
  refine (sum_le_sum fun q hq ↦ varying_progression hn hm hq).trans ?_
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,sum_const,nsmul_eq_mul,
    two_mul ((N:ℝ) / (1+log N)^136),← add_assoc]
  refine add_le_add (add_le_add ?_ ?_) ?_
  · exact (mul_le_mul_of_nonneg_left (weighted_phi hn he) (Nat.cast_nonneg m)).trans_eq (by ring)
  · exact (mul_le_mul_of_nonneg_left (Next75A12.full_odd_cost hn he) (by positivity)).trans
      (varying_cost hn)
  · exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (by positivity)).trans
      (B76N12.power_cost hn)

#print axioms weighted_phi
#print axioms varying_all

theorem allowance135 (hn : threshold ≤ N) (he : Even N) (hm : m ≤ N-2)
    (hy : (m:ℝ) ≤ 1.74052 * N / (1+log N)^136) :
    discrepancy N m ≤ (N:ℝ) / (1+log N)^135 := by
  have hl : 10^16 ≤ log N := Sector.at_tower hn
  have hp : 0 < log N := by linarith
  refine (varying_all hn he hm).trans ?_
  calc
    _ ≤ 0.574537 * (1.74052 * N / (1+log N)^136) * (1+log N) +
        2 * ((N:ℝ) / (1+log N)^136) := by gcongr; linarith
    _ = (N:ℝ) / (1+log N)^136 * (0.574537 * 1.74052 * (1+log N) + 2) := by ring
    _ ≤ (N:ℝ) / (1+log N)^136 * (1+log N) :=
      mul_le_mul_of_nonneg_left (by linarith only [hl]) (by positivity)
    _ = _ := by rw [show 136 = 135+1 from rfl,pow_succ]; field_simp

theorem contribution (hn : threshold ≤ N) (he : Even N) (hm : m ∈ cuts N)
    (ht : m < N-2) :
    diff N m * discrepancy N m ≤ 0.574538 / log N + diff N m * (H N / 10^150) := by
  have hd := Abel54.pos hm
  have hl : 0 < log N := by linarith only [Sector.at_tower hn]
  rcases le_total (m:ℝ) (first N) with h|h
  · have hb : discrepancy N m ≤ H N / 10^150 :=
      (B76N12.prefix135 hn he ht.le h).trans (tiny135 hn)
    exact (mul_le_mul_of_nonneg_left hb hd).trans (le_add_of_nonneg_left (by positivity))
  have hm' := log_floor hn h
  have hh' : 2 * ((N:ℝ) / (1+log N)^136) ≤ H N / 10^150 := by
    have h1 : 2 * ((N:ℝ) / (1+log N)^136) ≤ (N:ℝ) / (1+log N)^135 := by
      rw [show 136 = 135+1 from rfl,pow_succ,← div_div,← mul_div_assoc,div_le_iff₀ (by positivity)]
      exact (mul_comm _ _).le.trans (mul_le_mul_of_nonneg_left
        (by linarith only [Sector.at_tower hn]) (by positivity))
    exact h1.trans (tiny135 hn)
  refine (mul_le_mul_of_nonneg_left (varying_all hn he ht.le) hd).trans ?_
  rw [mul_add]
  refine add_le_add ?_ (mul_le_mul_of_nonneg_left hh' hd)
  calc
    _ = 0.574537 * log N * (diff N m * m) := by ring
    _ ≤ 0.574537 * log N * (1 / log m ^ 2) :=
      mul_le_mul_of_nonneg_left (B76N12.interior hm ht) (by positivity)
    _ ≤ 0.574537 * log N * (1 / (0.99999999 * log N) ^ 2) := by gcongr
    _ ≤ 0.574538 / log N := by field_simp; norm_num


/-- Any nonterminal collection can be charged by its cardinality. -/
theorem block (hn : threshold ≤ N) (he : Even N) {s : Finset ℕ} (hs : s ⊆ cuts N)
    (ht : ∀ m ∈ s, m < N-2) :
    bill N s ≤ 0.574538 / log N * s.card + 2 * (H N / 10^150) := by
  have hp := P13.hpos (above hn)
  have hd := (sum_le_sum_of_subset_of_nonneg (f := diff N) hs
    (fun _ h _ ↦ Abel54.pos h)).trans (small_mass N)
  unfold bill
  refine (sum_le_sum fun m hm ↦ contribution hn he (hs hm) (ht m hm)).trans ?_
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,← sum_mul,mul_comm _ (0.574538 / log N)]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hd (by positivity))

def cutoff (N : ℕ) (a : ℝ) := a * N / log N

theorem front_estimate (hn : threshold ≤ N) (he : Even N) {a : ℝ} (ha : 0 ≤ a) :
    bill N (front N (cutoff N a)) ≤ 0.87046 * a * H N + 2 * (H N / 10^150) := by
  have hl : 0 < log N := by linarith only [Sector.at_tower hn]
  have hx : 0 ≤ cutoff N a := by unfold cutoff; positivity
  have hs : front N (cutoff N a) ⊆ cuts N := filter_subset _ _
  have hsub : front N (cutoff N a) ⊆ Ioc 0 ⌊cutoff N a⌋₊ := by
    intro m hm
    refine mem_Ioc.mpr ⟨?_,Nat.le_floor (mem_filter.mp hm).2.2⟩
    have := (cut_bounds (hs hm)).1
    omega
  have hc := card_le_card hsub
  rw [Nat.card_Ioc,Nat.sub_zero] at hc
  have hcr := (Nat.cast_le.mpr hc : ((front N (cutoff N a)).card:ℝ) ≤
    ↑⌊cutoff N a⌋₊).trans (Nat.floor_le hx)
  refine (block hn he hs (fun m hm ↦ (mem_filter.mp hm).2.1)).trans (add_le_add ?_ le_rfl)
  refine (mul_le_mul_of_nonneg_left hcr (by positivity : 0 ≤ 0.574538 / log N)).trans ?_
  rw [cutoff,H]
  field_simp
  linarith only [mul_le_mul_of_nonneg_right (cn N) (mul_nonneg ha (Nat.cast_nonneg N)),
    mul_nonneg ha (Nat.cast_nonneg N)]

def rest (N : ℕ) (a : ℝ) := bill N (cuts N \ front N (cutoff N a))

theorem total_split (hn : threshold ≤ N) (he : Even N) {a : ℝ} (ha : 0 ≤ a) :
    totalErr N ≤ rest N a + 0.87046 * a * H N + 4 * (H N / 10^150) := by
  have hs : front N (cutoff N a) ⊆ cuts N := filter_subset _ _
  have h := front_estimate hn he ha
  unfold rest
  unfold bill at h ⊢
  rw [sum_sdiff_eq_sub hs]
  linarith only [h,Side75A12.transfer hn]

theorem endpoint (hn : threshold ≤ N) (he : Even N) :
    bill N (front N (cutoff N 0.037228)) + 2 * (H N / 10^150) ≤ 0.032405485 * H N := by
  linarith only [front_estimate hn he (a := 0.037228) (by norm_num),P13.hpos (above hn)]

theorem splits (hn : threshold ≤ N) (he : Even N) :
    totalErr N ≤ rest N 0.01 + 0.008704601 * H N ∧
    totalErr N ≤ rest N 0.02 + 0.017409201 * H N ∧
    totalErr N ≤ rest N 0.03 + 0.026113801 * H N ∧
    totalErr N ≤ rest N 0.037228 + 0.032405485 * H N := by
  refine ⟨?_,?_,?_,?_⟩
  · linarith only [total_split hn he (a := 0.01) (by norm_num),P13.hpos (above hn)]
  · linarith only [total_split hn he (a := 0.02) (by norm_num),P13.hpos (above hn)]
  · linarith only [total_split hn he (a := 0.03) (by norm_num),P13.hpos (above hn)]
  · linarith only [total_split hn he (a := 0.037228) (by norm_num),P13.hpos (above hn)]

#print axioms denominator
#print axioms progression_bound
#print axioms phi_sum
#print axioms all_prefixes
#print axioms allowance135
#print axioms endpoint
#print axioms splits


/-! Separate the terminal atom. The middle segment can be supplied as
a harmonic sum of discrepancies, without an endpoint maximum. -/
def middle (N : ℕ) (a : ℝ) := (cuts N \ front N (cutoff N a)).erase (N-2)
def harmonicError (N : ℕ) (a : ℝ) := ∑ m ∈ middle N a, discrepancy N m / m
def terminal (N : ℕ) := discrepancy N (N-2) / log (N-2:ℕ)

private theorem big (hn : threshold ≤ N) : 4 ≤ N := by
  have hN : 0 < (N:ℝ) := by exact_mod_cast zero_lt_one.trans (above hn)
  exact_mod_cast (show (4:ℝ) ≤ N by
    linarith only [log_le_sub_one_of_pos hN,Sector.at_tower hn])

theorem cutoff_lt (hn : threshold ≤ N) {a : ℝ} (ha : a ≤ 1) :
    cutoff N a < ((N-2:ℕ):ℝ) := by
  have h1 := big hn
  have h2 : (N:ℝ) ≤ ((N-2:ℕ):ℝ) * 2 := by exact_mod_cast (show N ≤ (N-2)*2 by omega)
  have hl : 2 < log N := by linarith only [Sector.at_tower hn]
  have h3 : 0 < ((N-2:ℕ):ℝ) := Nat.cast_pos.mpr (by omega)
  rw [cutoff,div_lt_iff₀ (by linarith : 0 < log N)]
  exact lt_of_le_of_lt ((mul_le_of_le_one_left (Nat.cast_nonneg N) ha).trans h2)
    (mul_lt_mul_of_pos_left hl h3)

private theorem first_le (hn : threshold ≤ N) {a : ℝ} (ha : 0.01 ≤ a) :
    first N ≤ cutoff N a := by
  have hl := Sector.at_tower hn
  have hp : 0 < log N := by linarith
  have hh : 10.287 * log N ≤ a * (1+log N)^137 := by
    have hb : 10.287 * log N ≤ 0.01 * (1+log N)^2 := by
      nlinarith only [hl,mul_nonneg (sub_nonneg.mpr hl) hp.le]
    refine hb.trans (mul_le_mul ha (pow_le_pow_right₀ (by linarith) (by decide))
      (sq_nonneg _) (by linarith))
  rw [first,cutoff,div_le_div_iff₀ (by positivity) hp]
  linarith only [mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg N)]

theorem middle_spec (a : ℝ) :
    m ∈ middle N a ↔ 2 ≤ m ∧ m < N-2 ∧ cutoff N a < m := by
  simp only [middle,mem_erase,mem_sdiff,front,mem_filter,cuts,mem_Ico]
  constructor
  · rintro ⟨hne,⟨hm,hb⟩,hf⟩
    exact ⟨hm,by omega,lt_of_not_ge fun h ↦ hf ⟨⟨hm,hb⟩,by omega,h⟩⟩
  · rintro ⟨hm,ht,hc⟩
    exact ⟨by omega,⟨hm,by omega⟩,fun h ↦ hc.not_ge h.2.2⟩

theorem rest_eq (hn : threshold ≤ N) (a : ℝ) :
    rest N a = bill N (middle N a) + terminal N := by
  have hn' := big hn
  have he : N-2 ∈ cuts N \ front N (cutoff N a) := by
    apply mem_sdiff.mpr
    exact ⟨mem_Ico.mpr ⟨by omega,by omega⟩,fun h ↦ (mem_filter.mp h).2.1.false⟩
  rw [rest,bill,← add_sum_erase _ _ he,add_comm]
  unfold middle bill terminal
  congr 1
  rw [diff,invLog,invLog,ite_eq_left le_rfl,ite_eq_right (by omega),sub_zero]
  ring

private theorem disc_nonneg (N m : ℕ) : 0 ≤ discrepancy N m :=
  sum_nonneg fun _ _ ↦ abs_nonneg _

theorem rest_bound (hn : threshold ≤ N) {a : ℝ} (ha : 0.01 ≤ a) :
    rest N a ≤ 1.0000001 / (log N)^2 * harmonicError N a + terminal N := by
  have hl : 0 < log N := by linarith only [Sector.at_tower hn]
  rw [rest_eq hn,harmonicError,mul_sum,bill]
  apply add_le_add_left
  refine sum_le_sum fun m hm ↦ ?_
  obtain ⟨h1,h2,h3⟩ := (middle_spec a).mp hm
  have h0 : 0 < (m:ℝ) := Nat.cast_pos.mpr (by omega)
  have ht : m ∈ cuts N := mem_Ico.mpr ⟨h1,by omega⟩
  have hlog := log_floor hn ((first_le hn ha).trans h3.le)
  have h4 : diff N m * m ≤ 1.0000001 / log N ^ 2 := by
    refine (B76N12.interior ht h2).trans ?_
    refine le_trans (b := 1 / (0.99999999 * log N)^2) (by gcongr) ?_
    field_simp
    norm_num
  have hh := mul_le_mul_of_nonneg_right h4 (div_nonneg (disc_nonneg N m) h0.le)
  refine le_trans (le_of_eq ?_) hh
  field_simp

theorem three_parts (hn : threshold ≤ N) (he : Even N) {a : ℝ} (ha : 0.01 ≤ a) :
    totalErr N ≤ 0.87046 * a * H N + 4 * (H N / 10^150) +
      1.0000001 / (log N)^2 * harmonicError N a + terminal N := by
  linarith only [total_split hn he (a := a) (by linarith),rest_bound hn ha]

private theorem H_le (hn : threshold ≤ N) : H N ≤ N := by
  have hN : 0 < N := zero_lt_one.trans (above hn)
  have hl := Sector.at_tower hn
  have hp : 0 < log N := by linarith
  have h := K03.cn_split hN (z := 1) le_rfl
  rw [log_one,div_one] at h
  have hh : CN N ≤ log N ^ 2 := by
    nlinarith only [h,hl,mul_nonneg (sub_nonneg.mpr hl) hp.le,
      log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)]
  rw [H,div_le_iff₀ (by positivity),mul_comm (N:ℝ)]
  exact mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg _)

theorem terminal_le (hn : threshold ≤ N) (he : Even N) :
    terminal N ≤ 0.5745371 * N := by
  have hl := Sector.at_tower hn
  have hp : 0 < log N := by linarith
  have ht := log_floor hn ((first_le hn (a := 1) (by norm_num)).trans (cutoff_lt hn le_rfl).le)
  have hm : 1 ≤ log (N-2:ℕ) := by linarith
  have hh : (N:ℝ)/(1+log N)^136 ≤ H N / 10^150 :=
    (div_le_div_of_nonneg_left (Nat.cast_nonneg N) (by positivity : 0 < (1+log N)^135)
      (pow_le_pow_right₀ (by linarith : 1 ≤ 1+log N) (by decide : 135 ≤ 136))).trans (tiny135 hn)
  have hu := varying_all hn he (m := N-2) le_rfl
  rw [terminal,div_le_iff₀ (by linarith : 0 < log (N-2:ℕ))]
  linarith only [hu,hh,H_le hn,mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (Nat.sub_le N 2) : ((N-2:ℕ):ℝ) ≤ N) hp.le,
    mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg N),
    mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg N),Nat.cast_nonneg (α := ℝ) N]

#print axioms three_parts
#print axioms terminal_le

/-- Fully unconditional bound, including the previously isolated atom. -/
theorem total_bound (hn : threshold ≤ N) (he : Even N) :
    totalErr N ≤ 0.574538 * N := by
  have hl := Sector.at_tower hn
  have hp : 0 < log N := by linarith
  have hs : middle N 0 ⊆ cuts N := by
    intro m hm
    exact (mem_sdiff.mp (mem_erase.mp hm).2).1
  have hc : (middle N 0).card ≤ N := by
    have hsub : middle N 0 ⊆ Icc 1 N := by
      intro m hm
      have h := cut_bounds (hs hm)
      exact mem_Icc.mpr ⟨by omega,by omega⟩
    refine (card_le_card hsub).trans ?_
    rw [Nat.card_Icc]; omega
  have hh := block hn he hs (fun m hm ↦ ((middle_spec _).mp hm).2.1)
  have hv := total_split hn he (a := 0) le_rfl
  rw [rest_eq hn] at hv
  have hratio : 0.574538 / log N * ((middle N 0).card:ℝ) ≤ 0.0000001 * N :=
    mul_le_mul ((div_le_iff₀ hp).mpr (by linarith only [hl])) (Nat.cast_le.mpr hc)
      (by positivity) (by norm_num)
  linarith only [hh,hv,hratio,terminal_le hn he,H_le hn,Nat.cast_nonneg (α := ℝ) N]

#print axioms total_bound
end Article169.A77N12
