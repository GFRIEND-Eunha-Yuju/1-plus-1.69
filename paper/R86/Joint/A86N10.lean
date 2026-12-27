import Close85
import A81N15
import A81N11
import Next75A03
import Route59.P15
import R64A08
import Route54.T06
import Route55.L05

/-! Explicit Rosser weights for the product distribution of Major85.
No change of weights at the boundary of Product85.moduli: every nonzero
coefficient lies in the actual family.  The main term is kept separate
from the signed small-conductor projection. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 5500000
open scoped Classical

namespace Article169.A86N10
open Finset Real Sift GoldbachBelowTwo.Sieve GoldbachBelowTwo.Sieve.Linear
  GoldbachBelowTwo.Lower170 GoldbachBelowTwo.Lower170.Wire
open Product85 (moduli region payment survivors Upper mainCost price)
open private Article169.R64A08.paired_mertens Article169.R64A08.paired_euler from R64A08
open private Article169.BD10.cutoff from Route55.D10
open private Article169.T17.start_gap Article169.T17.start_big from Route54.T17
attribute [local irreducible] Mertens52.start Mertens52.eps
variable {N q r : ℕ} {p : ℕ × ℕ} {c t : ℝ}

def weight (N : ℕ) (c t : ℝ) : ℕ → ℝ := Kernel53.coeff true N c ((N:ℝ)^t)
def divisors (N : ℕ) (c : ℝ) := (modulus (small N c)).divisors

private theorem large (hn : threshold ≤ N) : (1:ℝ) < N := by
  exact_mod_cast (show 1 < N from above hn)

private theorem squarefree (N : ℕ) (c : ℝ) : Squarefree (modulus (small N c)) := by
  have h := Nat.squarefree_prod_primeFactors (modulus (small N c))
  rwa [show (modulus (small N c)).primeFactors = small N c from
    Nat.primeFactors_prod (Sift.is_prime N c)] at h

theorem supported (ha : weight N c t q ≠ 0) : q ∈ divisors N c := by
  unfold weight Kernel53.coeff at ha
  simp only [ite_true] at ha
  unfold lamPreUpperGen at ha
  obtain ⟨s,hs,u,hu,rfl⟩ := riLam_support ha
  have h1 : s ⊆ small N c := (mem_powerset.mp hs).trans (filter_subset _ _)
  have h2 : u ⊆ small N c := (mem_powerset.mp (mem_filter.mp hu).1).trans (filter_subset _ _)
  exact Nat.mem_divisors.mpr ⟨prod_dvd_prod_of_subset _ _ (fun p ↦ p) (union_subset h1 h2),
    (squarefree N c).ne_zero⟩

theorem factors (ha : weight N c t q ≠ 0) :
    Squarefree q ∧ q.Coprime N ∧ q.primeFactors ⊆ small N c := by
  obtain ⟨hd,hq⟩ := Nat.mem_divisors.mp (supported ha)
  have hn : (modulus (small N c)).Coprime N :=
    (Sift.coprime (mem_powerset.mpr (Subset.refl _))).symm
  have hf := Nat.primeFactors_mono hd hq
  rw [show (modulus (small N c)).primeFactors = small N c from
    Nat.primeFactors_prod (Sift.is_prime N c)] at hf
  exact ⟨(squarefree N c).squarefree_of_dvd hd,Nat.Coprime.of_dvd_left hd hn,hf⟩

/- The presieve estimate of R64A08.pre is independent of the cutoff. -/
private theorem pre (hn : threshold ≤ N) (c : ℝ) :
    T17.pre N c ≤ (N:ℝ) ^ (0.00000000000000000001:ℝ) := by
  have hn0 := zero_lt_one.trans (large hn)
  have aux (k : ℕ) (hk : 11 ≤ k) : 100000000000 ≤ E 1 k := by
    rw [E_one]
    exact le_trans (by decide : 100000000000 ≤ 10^11) (Nat.pow_le_pow_right (by decide) hk)
  have hs : 100000000000 ≤ Mertens52.start := by
    unfold Mertens52.start
    exact (aux 10000 (by decide)).trans
      ((P20.steps 10000 (by decide)).monotone (by decide : 1 ≤ 2))
  have hlarge : (Mertens52.start:ℝ)^4 ≤ log N := by
    have hth : (1:ℝ) < threshold := by
      exact_mod_cast (lt_of_lt_of_le (by decide : 1 < 4) tower_facts.2.1)
    refine le_trans ?_ (log_le_log (zero_lt_one.trans hth) (Nat.cast_le.mpr hn))
    rw [threshold, E_step 6, Nat.cast_pow, Nat.cast_ofNat, log_pow]
    refine (show (Mertens52.start:ℝ)^4 ≤ E 6 14000 by
      exact_mod_cast Article169.T17.start_gap.le).trans (le_mul_of_one_le_right (by positivity) ?_)
    rw [log_ten_eq]
    linarith only [log_two_gt_d9,log_five_gt_d9]
  have hs' : (100000000000:ℝ) ≤ Mertens52.start := by exact_mod_cast hs
  let P := (small N c).filter (fun p => p < Mertens52.start)
  have hp : ∀ p ∈ P, 0 < (p:ℝ) := fun p h =>
    Nat.cast_pos.mpr (is_prime N c p (mem_filter.mp h).1).pos
  have hc : P.card ≤ Mertens52.start := by
    rw [← card_range Mertens52.start]
    exact card_le_card fun p h => mem_range.mpr (mem_filter.mp h).2
  unfold T17.pre
  apply (log_le_log_iff (prod_pos hp) (by positivity)).mp
  rw [log_prod (fun p h => (hp p h).ne'), log_rpow hn0]
  have hsum := sum_le_card_nsmul P (fun p => log p) (Mertens52.start:ℝ) fun p h =>
    (log_le_self (hp p h).le).trans (Nat.cast_le.mpr (mem_filter.mp h).2.le)
  rw [nsmul_eq_mul] at hsum
  refine hsum.trans ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc)
    (Nat.cast_nonneg _)).trans ?_)
  linarith only [hlarge, sq_nonneg (Mertens52.start:ℝ), mul_le_mul_of_nonneg_right (pow_le_pow_left₀
    (by norm_num) hs' 2) (sq_nonneg (Mertens52.start:ℝ))]

def top : ℝ := 0.49989999999999999999

private theorem level (hn : threshold ≤ N) (hct : c ≤ t) :
    Kernel53.level N c ((N:ℝ)^t) = (N:ℝ)^t :=
  max_eq_right (rpow_le_rpow_of_exponent_le (large hn).le hct)

theorem in_moduli (hn : threshold ≤ N) (hc : 0 < c) (hu : c ≤ 0.41175)
    (hct : c ≤ t) (ht : t ≤ top) (ha : weight N c t q ≠ 0) : q ∈ moduli N := by
  have hq := supported ha
  obtain ⟨_,hcop,hf⟩ := factors ha
  have he := (T17.coeff_bounds (D:=(N:ℝ)^t) hn hc true hq).2 ha
  rw [level hn hct] at he
  have hN := zero_lt_one.trans (large hn)
  have hsize : (q:ℝ) ≤ (N:ℝ)^(0.4999:ℝ) := by
    refine he.le.trans ((mul_le_mul_of_nonneg_right (pre hn c) (by positivity)).trans ?_)
    rw [← rpow_add hN]
    exact rpow_le_rpow_of_exponent_le (large hn).le (by unfold top at ht; linarith)
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hq,
    Nat.le_floor hsize⟩,hcop⟩,Product85.smooth_of_factors ?_⟩
  intro r hr hd
  have h := hf (Nat.mem_primeFactors.mpr ⟨hr,hd,(Nat.pos_of_mem_divisors hq).ne'⟩)
  exact (div_le_iff₀ (log_pos (large hn))).mp ((mem_filter.mp h).2.1.le.trans hu)

theorem unit (hn : threshold ≤ N) (hc : 0 < c) (t : ℝ) (q : ℕ) :
    |weight N c t q| ≤ 1 := by
  by_cases h : weight N c t q = 0
  · simp [h]
  exact (T17.coeff_bounds (D:=(N:ℝ)^t) hn hc true (supported h)).1

theorem transfer (hn : threshold ≤ N) (hc : 0 < c) (hu : c ≤ 0.41175)
    (hct : c ≤ t) (ht : t ≤ top) (f : ℕ → ℝ) :
    ∑ q ∈ moduli N, weight N c t q * f q =
      ∑ q ∈ divisors N c, weight N c t q * f q := by
  let A := (divisors N c).filter fun q ↦ weight N c t q ≠ 0
  have hs : A ⊆ moduli N := fun _ h ↦ in_moduli hn hc hu hct ht (mem_filter.mp h).2
  have h : ∀ q, q ∉ A → weight N c t q * f q = 0 := by
    intro q hq
    by_contra h
    have hw := left_ne_zero_of_mul h
    exact hq (mem_filter.mpr ⟨supported hw,hw⟩)
  exact (sum_subset hs (fun q _ ↦ h q)).symm.trans
    (sum_subset (show A ⊆ divisors N c from filter_subset _ _) (fun q _ ↦ h q))

theorem payment_eq (hn : threshold ≤ N) (hc : 0 < c) (hu : c ≤ 0.41175)
    (hct : c ≤ t) (ht : t ≤ top) (hp : p ∈ region N) :
    payment N (weight N c t) p = wSum (small N c) (weight N c t) (N-p.1*p.2) := by
  have hd (q : ℕ) : (N:ZMod q) = (↑(p.1*p.2:ℕ):ZMod q) ↔ q ∣ N-p.1*p.2 := by
    rw [eq_comm,ZMod.natCast_eq_natCast_iff,Q10.dvd_sub_iff_modEq (mem_filter.mp hp).2]
  have h := transfer hn hc hu hct ht (fun q ↦ if q ∣ N-p.1*p.2 then 1 else 0)
  simpa only [payment,hd,wSum,divisors,modulus,sum_filter,mul_ite,mul_one,mul_zero] using h

private theorem majorizes (hn : threshold ≤ N) (hc : 0 < c) (t : ℝ) (n : ℕ) :
    siftInd (small N c) n ≤ wSum (small N c) (weight N c t) n := by
  have hD : 1 < Kernel53.level N c ((N:ℝ)^t) :=
    ((S10.z_gt_one_iff hn).mpr hc).trans_le (le_max_left _ _)
  exact (upperWeights_riLam_split (primeSplit_filter (Sift.is_prime N c) Mertens52.start)
    (filter_union_split Mertens52.start) hD).upper n

theorem upper (hn : threshold ≤ N) (hc : 0 < c) (hu : c ≤ 0.41175)
    (hct : c ≤ t) (ht : t ≤ top) :
    Upper N (Cut.z N c) (weight N c t) := by
  refine ⟨fun q _ ↦ unit hn hc t q,?_,?_⟩
  · intro p hp
    rw [payment_eq hn hc hu hct ht hp]
    exact le_trans (by unfold siftInd; split <;> norm_num) (majorizes hn hc t _)
  intro p hp hl
  obtain ⟨hp,hpr⟩ := mem_filter.mp hp
  rw [payment_eq hn hc hu hct ht hp]
  have h : siftInd (small N c) (N-p.1*p.2) = 1 := by
    apply ite_eq_left
    intro d hd hdv
    have heq := (Nat.prime_dvd_prime_iff_eq (Sift.is_prime N c d hd) hpr).mp hdv
    have hdlt : d < Cut.z N c := Nat.lt_ceil.mpr (S10.small_lt_z hn hd)
    exact (hdlt.trans hl).ne heq
  exact h ▸ majorizes hn hc t (N-p.1*p.2)

theorem phi_eq (hn : threshold ≤ N) (hc : 0 < c) (hu : c ≤ 0.41175)
    (hct : c ≤ t) (ht : t ≤ top) :
    ∑ q ∈ moduli N, weight N c t q / (q.totient:ℝ) =
      wDensity (small N c) Decomp.gShift (weight N c t) := by
  have h := transfer hn hc hu hct ht (fun q ↦ 1/(q.totient:ℝ))
  simp only [mul_one_div] at h
  refine h.trans (sum_congr rfl fun q hq ↦ ?_)
  rw [S09.gMul_gShift ((squarefree N c).squarefree_of_dvd (Nat.mem_divisors.mp hq).1),mul_one_div]

/-- The paired normalization of R64A08 at a variable cutoff. -/
theorem paired_density (hn : threshold ≤ N) (he : Even N) (hc : 0.01 ≤ c) (hu : c ≤ 1) :
    Q11.density (small N c) * (cBuchstab * c) * log N ≤
      4.000000000000000007 * CN N := by
  have hn' : 0 < N := zero_lt_one.trans (above hn)
  have hN : (0:ℝ) < N := by exact_mod_cast hn'
  let n := Cut.z N c
  have hz : c * log N ≤ log n := by
    rw [← log_rpow hN]
    exact log_le_log (rpow_pos_of_pos hN _) (Nat.le_ceil _)
  have hl : 10^44 ≤ log n := by
    exact (show (10:ℝ)^44 ≤ 0.01 * 10^240 by norm_num).trans
      ((mul_le_mul hc (K15.huge hn) (by positivity) (by linarith)).trans hz)
  have hbig : (1000000000000000001:ℝ) ≤ n := by
    linarith only [hl,log_le_self (Nat.cast_nonneg n)]
  have hq : 1000000000000000001 ≤ n := by exact_mod_cast hbig
  have heul := Article169.R64A08.paired_euler hn' he (q:=n-1) (by omega)
  rw [← Nat.primesBelow_eq_primesLE_sub_one] at heul
  change 0.999999999999999999 * (Q11.density ((primes n).filter fun p => ¬p ∣ N) *
    (∏ p ∈ primes n, X02.factor p)) ≤ 2 * CN N at heul
  have hm := (mul_le_mul_of_nonneg_left hz cBuchstab_pos.le).trans
    (Article169.R64A08.paired_mertens (by omega) hl)
  have h := mul_le_mul_of_nonneg_left hm (positive_density he c).le
  rw [Article169.BD10.cutoff hn hu] at h ⊢
  unfold n at heul h
  linarith only [h,heul,Sector.cn N]

/-- Throughout the reciprocal branch the cost times the level exponent
is bounded uniformly, without separate estimates for exp(γ) and exp(-γ). -/
theorem scaled (hn : threshold ≤ N) (he : Even N) (hc : 0.01 ≤ c) (hu : c ≤ 0.41175)
    (hct : c ≤ t) (ht : t ≤ top) (hs : t ≤ 3*c) :
    (∑ q ∈ moduli N, weight N c t q / (q.totient:ℝ)) * t ≤
      4.000000000000000008 * CN N / log N := by
  have hc0 : 0 < c := by linarith only [hc]
  have ht0 := hc0.trans_le hct
  have hp := zero_lt_one.trans (large hn)
  have hl := log_pos (large hn)
  have heq : log (Kernel53.level N c ((N:ℝ)^t)) / log (Core53.z N c) = t/c := by
    rw [level hn hct,Core53.z,log_rpow hp,log_rpow hp,mul_div_mul_right _ _ hl.ne']
  have hf : Kernel53.factor true N c ((N:ℝ)^t) * t ≤ cBuchstab * c + 1 / 10^22 := by
    have hε := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 10^22)
      (pow_le_pow_right₀ (by norm_num) (by decide : 22 ≤ 9995))
    simp only [Kernel53.factor,ite_true,heq]
    rw [buchstabF_on_zero_three _ (div_pos ht0 hc0) ((div_le_iff₀ hc0).mpr hs),
      S12.preGen_error,add_mul,div_div_eq_mul_div,div_mul_cancel₀ _ ht0.ne']
    exact add_le_add le_rfl ((mul_le_mul hε ht ht0.le (by norm_num)).trans (by norm_num [top]))
  rw [phi_eq hn hc0 hu hct ht]
  refine (mul_le_mul_of_nonneg_right (BL05.upper_density hn he hc0 ((N:ℝ)^t)).2 ht0.le).trans ?_
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left hf (positive_density he _).le).trans ?_
  have hu1 : c ≤ 1 := by linarith only [hu]
  have hd := (BD10.density_upper hn he hc hu1).trans
    (mul_le_mul_of_nonneg_right (show 1.12291902/c ≤ 113 by
      rw [div_le_iff₀ hc0]; linarith only [hc]) (show 0 ≤ CN N by linarith only [Sector.cn N]))
  apply (le_div_iff₀ hl).mpr
  linarith only [paired_density hn he hc hu1,hd,Sector.cn N]

def coeff : ℝ := 8.001600320064012819

theorem phi_le (hn : threshold ≤ N) (he : Even N) (hc : 0.166634 ≤ c) (hu : c ≤ 0.41175) :
    (∑ q ∈ moduli N, weight N c top q / (q.totient:ℝ)) ≤ coeff * CN N / log N := by
  have h := scaled hn he (by linarith only [hc]) hu (by norm_num [top]; linarith only [hu])
    (le_refl top) (by unfold top; linarith only [hc])
  have hz := div_nonneg (show 0 ≤ CN N by linarith only [Sector.cn N]) (log_natCast_nonneg N)
  rw [mul_div_assoc] at h ⊢
  unfold coeff top at *
  linarith only [h,hz]

/-- Concrete weights satisfy both the pointwise and arithmetic requirements.
No density assumption and no appeal to a choice of weights are needed. -/
theorem rosser (hn : threshold ≤ N) (he : Even N) :
    Upper N (Cut.z N 0.2499) (weight N 0.2499 top) ∧
    (∑ q ∈ moduli N, weight N 0.2499 top q / (q.totient:ℝ)) ≤
      8.001600320064012819 * CN N / log N :=
  ⟨upper hn (by norm_num) (by norm_num) (by norm_num [top]) le_rfl,
    phi_le hn he (by norm_num) (by norm_num)⟩

def correction (N : ℕ) (a : ℕ → ℝ) :=
  ∑ q ∈ moduli N, a q * Product85.small N q / (q.totient:ℝ)

theorem exact_main (N : ℕ) (a : ℕ → ℝ) :
    mainCost N a = ((region N).card:ℝ) * (∑ q ∈ moduli N, a q / (q.totient:ℝ)) +
      correction N a := by
  rw [mainCost,correction,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun q _ ↦ ?_
  unfold Product85.model
  ring

theorem main_le (hn : threshold ≤ N) (he : Even N) (hc : 0.166634 ≤ c) (hu : c ≤ 0.41175) :
    mainCost N (weight N c top) ≤
      (region N).card * (coeff * CN N / log N) + correction N (weight N c top) := by
  rw [exact_main]
  exact add_le_add (mul_le_mul_of_nonneg_left (phi_le hn he hc hu) (Nat.cast_nonneg _)) le_rfl

theorem off (hn : threshold ≤ N) (he : Even N) (hc : 0.166634 ≤ c) (hu : c ≤ 0.41175) :
    (OffDiagonal.count N:ℝ) ≤ (Cut.z N c:ℝ) + 1 +
      ((region N).card * (coeff * CN N / log N) + correction N (weight N c top) +
        (N:ℝ)/(10^25 * log N ^ 4)) / 2 := by
  have h := upper hn (by linarith only [hc]) hu (show c ≤ top by unfold top; linarith only [hu]) le_rfl
  refine (Product85.sieve hn he h).trans ?_
  unfold price
  linarith only [main_le hn he hc hu]

/- Each primitive conductor d has the following signed coefficient.
It is an average of a product of local character biases against a
nonnegative measure of total mass equal to the Rosser main term. -/
open Decomp (gShift)
open A80N05 (Pair packet atMod)
open Wider51 (capN)
variable {d : ℕ} {P S : Finset ℕ}

def response (N : ℕ) (a : ℕ → ℝ) (d : ℕ) :=
  ∑ q ∈ moduli N with d ∣ q, a q / (q.totient:ℝ)

def rho (N : ℕ) (c t : ℝ) := ∑ q ∈ moduli N, weight N c t q / (q.totient:ℝ)

def ratio (d r : ℕ) : ℝ := if r ∈ d.primeFactors then -(1/((r:ℝ)-2)) else 1
def bias (P : Finset ℕ) (d : ℕ) (S : Finset ℕ) := ∏ r ∈ P \ S, ratio d r
def prob (P S : Finset ℕ) :=
  (∏ r ∈ S, gShift r) * ∏ r ∈ P \ S, (1 - gShift r)
def law (N : ℕ) (c t : ℝ) (S : Finset ℕ) :=
  prob (small N c) S * wSum (small N c) (weight N c t) (modulus S)

theorem correction_eq (N : ℕ) (a : ℕ → ℝ) :
    correction N a =
      ∑ x ∈ packet (capN N) with (x.1:ℝ) ≤ Product85.U N,
        response N a x.1 * Product85.proj N x := by
  unfold correction Product85.small atMod response
  simp only [sum_filter,mul_sum,sum_div,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun x _ ↦ ?_
  by_cases h : (x.1:ℝ) ≤ Product85.U N
  · simp only [h,not_lt.mpr h,ite_true,ite_false]
    refine sum_congr rfl fun q _ ↦ ?_
    split <;> ring
  simp [h,not_le.mp h]

theorem response_zero (hd : d ∉ divisors N c) (t : ℝ) :
    response N (weight N c t) d = 0 := by
  refine sum_eq_zero fun q hq ↦ ?_
  have h : weight N c t q = 0 := by
    by_contra hw
    obtain ⟨hv,hn⟩ := Nat.mem_divisors.mp (supported hw)
    exact hd (Nat.mem_divisors.mpr ⟨dvd_trans (mem_filter.mp hq).2 hv,hn⟩)
  rw [h,zero_div]

private theorem odd (he : Even N) (hr : r ∈ small N c) : 3 ≤ r :=
  (is_prime N c r hr).two_le.lt_of_ne (fun h => (mem_filter.mp hr).2.2
    (h ▸ even_iff_two_dvd.mp he))

private theorem vanish (he : Even N) (hr : r ∈ small N c) (hd : r ∈ d.primeFactors) :
    gShift r + (1 - gShift r) * ratio d r = 0 := by
  have h : (3:ℝ) ≤ r := by exact_mod_cast odd he hr
  rw [ratio,ite_eq_left hd,gShift]
  have h1 : (r:ℝ)-1 ≠ 0 := by linarith
  have h2 : (r:ℝ)-2 ≠ 0 := by linarith
  field_simp
  ring

private theorem factor_set (hq : q ∈ divisors N c) : q.primeFactors ⊆ small N c := by
  obtain ⟨h,h0⟩ := Nat.mem_divisors.mp hq
  have hf := Nat.primeFactors_mono h h0
  rwa [show (modulus (small N c)).primeFactors = small N c from
    Nat.primeFactors_prod (Sift.is_prime N c)] at hf

/-- Centered version of Ux04.divisibility. The local factor cancels
exactly at every prime of the conductor missing from the modulus. -/
private theorem centered (he : Even N) (hd : d ∈ divisors N c) (hq : q ∈ divisors N c) :
    (if d ∣ q then gMul gShift q else 0) =
      ∑ S ∈ (small N c).powerset, if q ∣ modulus S then
        prob (small N c) S * bias (small N c) d S else 0 := by
  let P := small N c
  have hfd : d.primeFactors ⊆ P := factor_set hd
  have hfq : q.primeFactors ⊆ P := factor_set hq
  have hq' : modulus q.primeFactors = q :=
    Nat.prod_primeFactors_of_squarefree ((squarefree N c).squarefree_of_dvd (Nat.mem_divisors.mp hq).1)
  have hd' : modulus d.primeFactors = d :=
    Nat.prod_primeFactors_of_squarefree ((squarefree N c).squarefree_of_dvd (Nat.mem_divisors.mp hd).1)
  have hx : (if d ∣ q then gMul gShift q else 0) =
      ∏ r ∈ P, (gShift r + if r ∈ q.primeFactors then 0 else (1-gShift r) * ratio d r) := by
    split
    · rename_i hdv
      have hs := Nat.primeFactors_mono hdv (Nat.pos_of_mem_divisors hq).ne'
      have hfil : P.filter (· ∈ q.primeFactors) = q.primeFactors := by
        ext r
        exact mem_filter.trans ⟨And.right,fun h ↦ ⟨hfq h,h⟩⟩
      unfold gMul
      conv_lhs => rw [← hfil,prod_filter]
      refine prod_congr rfl fun r _ ↦ ?_
      by_cases hr : r ∈ q.primeFactors
      · simp [hr]
      have hd0 : r ∉ d.primeFactors := fun h ↦ hr (hs h)
      rw [ite_eq_right hr,ite_eq_right hr,ratio,ite_eq_right hd0]
      ring
    · rename_i hdv
      have hn : ¬d.primeFactors ⊆ q.primeFactors := by
        intro hs
        have ht : modulus d.primeFactors ∣ modulus q.primeFactors :=
          prod_dvd_prod_of_subset _ _ (fun p ↦ p) hs
        exact hdv (hd' ▸ hq' ▸ ht)
      obtain ⟨r,hr,hu⟩ := not_subset.mp hn
      symm
      refine prod_eq_zero (hfd hr) ?_
      rw [ite_eq_right hu,vanish he (hfd hr) hr]
  rw [hx,prod_add]
  refine sum_congr rfl fun S hS ↦ ?_
  have hp : ∀ r ∈ S, Nat.Prime r := fun r h ↦ is_prime N c r (mem_powerset.mp hS h)
  split
  · rename_i hdiv
    have hs := Nat.primeFactors_mono hdiv (Bridge.prodP_ne_zero hp)
    rw [show (modulus S).primeFactors = S from Nat.primeFactors_prod hp] at hs
    rw [prob,bias,mul_assoc,← prod_mul_distrib]
    exact congrArg _ (prod_congr rfl fun r h ↦ ite_eq_right (fun hr ↦ (mem_sdiff.mp h).2 (hs hr)))
  · rename_i hdiv
    have hn : ¬q.primeFactors ⊆ S := by
      intro hs
      exact hdiv (hq' ▸ (show modulus q.primeFactors ∣ modulus S from
        prod_dvd_prod_of_subset _ _ (fun p ↦ p) hs))
    obtain ⟨r,hr,hu⟩ := not_subset.mp hn
    apply mul_eq_zero_of_right
    exact prod_eq_zero (mem_sdiff.mpr ⟨hfq hr,hu⟩) (ite_eq_left hr)

theorem response_eq (hn : threshold ≤ N) (he : Even N) (hc : 0 < c) (hu : c ≤ 0.41175)
    (hct : c ≤ t) (ht : t ≤ top) (hd : d ∈ divisors N c) :
    response N (weight N c t) d =
      ∑ S ∈ (small N c).powerset, law N c t S * bias (small N c) d S := by
  have h := transfer hn hc hu hct ht (fun q ↦ if d ∣ q then 1/(q.totient:ℝ) else 0)
  simp only [mul_ite,mul_one_div,mul_zero,← sum_filter] at h
  rw [response,h,sum_filter]
  simp only [law,wSum,sum_filter,mul_sum,sum_mul]
  rw [sum_comm (s := (small N c).powerset)]
  refine sum_congr rfl fun q hq ↦ ?_
  have hv := centered he hd hq
  rw [S09.gMul_gShift ((squarefree N c).squarefree_of_dvd (Nat.mem_divisors.mp hq).1)] at hv
  have eq := congrArg (fun y ↦ weight N c t q * y) hv
  simp only [mul_sum,mul_ite,mul_one_div,mul_zero] at eq
  refine eq.trans (sum_congr rfl fun S _ ↦ ?_)
  by_cases hdiv : q ∣ modulus S <;> simp [hdiv]
  ring

theorem law_sum (hn : threshold ≤ N) (he : Even N) (hc : 0 < c) (hu : c ≤ 0.41175)
    (hct : c ≤ t) (ht : t ≤ top) :
    ∑ S ∈ (small N c).powerset, law N c t S = rho N c t := by
  have ho : 1 ∈ divisors N c := Nat.mem_divisors.mpr ⟨one_dvd _,(squarefree N c).ne_zero⟩
  simpa [response,rho,bias,ratio] using (response_eq hn he hc hu hct ht ho).symm

theorem law_nn (hn : threshold ≤ N) (he : Even N) (hc : 0 < c) (t : ℝ)
    (hS : S ∈ (small N c).powerset) : 0 ≤ law N c t S := by
  refine mul_nonneg (mul_nonneg (prod_nonneg fun r hr ↦
    (S10.small_gShift he (mem_powerset.mp hS hr)).2.1) (prod_nonneg fun r hr ↦
      sub_nonneg.mpr (S10.small_gShift he (mem_sdiff.mp hr).1).2.2.le)) ?_
  exact le_trans (by unfold siftInd; split <;> norm_num) (majorizes hn hc t _)

private theorem ratio_abs (he : Even N) (hr : r ∈ small N c) (d : ℕ) : |ratio d r| ≤ 1 := by
  have h : (3:ℝ) ≤ r := by exact_mod_cast odd he hr
  unfold ratio
  split
  · rw [abs_neg,abs_of_nonneg (by exact div_nonneg zero_le_one (by linarith))]
    exact (div_le_iff₀ (by linarith : (0:ℝ) < r-2)).mpr (by linarith)
  norm_num

private theorem bias_abs (he : Even N) (d : ℕ) (c : ℝ) (S : Finset ℕ) :
    |bias (small N c) d S| ≤ 1 := by
  rw [bias,abs_prod]
  simpa only [prod_empty] using prod_le_prod_of_subset_of_le_one₀
    (empty_subset (small N c \ S)) (fun r _ ↦ abs_nonneg (ratio d r))
    (fun r hr _ ↦ ratio_abs he (mem_sdiff.mp hr).1 d)

theorem law_empty (N : ℕ) (c t : ℝ) :
    law N c t ∅ = Q11.density (small N c) := by
  have h0 : 1 ∈ divisors N c := Nat.mem_divisors.mpr ⟨one_dvd _,(squarefree N c).ne_zero⟩
  have hx : wSum (small N c) (weight N c t) (modulus ∅) = 1 := by
    rw [wSum,modulus,prod_empty,sum_eq_single 1]
    · exact T06.coeff_upper_one _ _ _
    · intro q hq hn
      exact (hn (Nat.eq_one_of_dvd_one (mem_filter.mp hq).2)).elim
    · exact fun h ↦ (h (mem_filter.mpr ⟨h0,dvd_refl 1⟩)).elim
  rw [law,hx,prob,mul_one,prod_empty,one_mul,sdiff_empty]
  rfl

theorem rho_nn (hn : threshold ≤ N) (he : Even N) (hc : 0 < c) (hu : c ≤ 0.41175)
    (hct : c ≤ t) (ht : t ≤ top) : 0 ≤ rho N c t := by
  rw [← law_sum hn he hc hu hct ht]
  exact sum_nonneg fun _ h ↦ law_nn hn he hc t h

/-- The complete presieve annihilates every nonempty event that contains
one of its primes. -/
theorem law_vanish (hS : S ∈ (small N c).powerset) (hr : r ∈ S)
    (hl : r < Mertens52.start) (t : ℝ) : law N c t S = 0 := by
  have hp : ∀ r ∈ S, Nat.Prime r := fun r h ↦ is_prime N c r (mem_powerset.mp hS h)
  have hn : modulus S ≠ 0 := Bridge.prodP_ne_zero hp
  have he : (modulus S).primeFactors = S := Nat.primeFactors_prod hp
  have hd : modulus S ∣ modulus (small N c) :=
    prod_dvd_prod_of_subset _ _ (fun p ↦ p) (mem_powerset.mp hS)
  have eq : ((modulus (small N c)).divisors.filter fun d ↦ d ∣ modulus S) =
      (modulus S).divisors := by
    ext d
    simp only [mem_filter,Nat.mem_divisors]
    exact ⟨fun h ↦ ⟨h.2,hn⟩,fun h ↦ ⟨⟨dvd_trans h.1 hd,(squarefree N c).ne_zero⟩,h.1⟩⟩
  have hne : (((small N c).filter fun p ↦ p < Mertens52.start) ∩ (modulus S).primeFactors).Nonempty :=
    ⟨r,mem_inter.mpr ⟨mem_filter.mpr ⟨mem_powerset.mp hS hr,hl⟩,he.symm ▸ hr⟩⟩
  have hz : (∑ T ∈ (((small N c).filter fun p ↦ p < Mertens52.start) ∩
      (modulus S).primeFactors).powerset, (-1:ℝ)^T.card) = 0 := by
    exact_mod_cast sum_powerset_neg_one_pow_card_of_nonempty hne
  unfold law
  apply mul_eq_zero_of_right
  change ∑ d ∈ (modulus (small N c)).divisors with d ∣ modulus S, weight N c t d = 0
  rw [eq,weight,Kernel53.coeff,ite_eq_left (rfl : true = true),lamPreUpperGen,
    riLam_divSum (primeSplit_filter (is_prime N c) Mertens52.start) hn,hz,zero_mul]

/-- Exact signed ratio for a conductor fully covered by the presieve. -/
theorem response_pre (hn : threshold ≤ N) (he : Even N) (hc : 0 < c) (hu : c ≤ 0.41175)
    (hct : c ≤ t) (ht : t ≤ top) (hd : d ∈ divisors N c)
    (hs : ∀ r ∈ d.primeFactors, r < Mertens52.start) :
    response N (weight N c t) d = rho N c t * ∏ r ∈ d.primeFactors, -(1/((r:ℝ)-2)) := by
  rw [response_eq hn he hc hu hct ht hd,← law_sum hn he hc hu hct ht,sum_mul]
  refine sum_congr rfl fun S hS ↦ ?_
  by_cases h : ∃ r ∈ d.primeFactors, r ∈ S
  · obtain ⟨r,hr,hr'⟩ := h
    rw [law_vanish hS hr' (hs r hr) t,zero_mul,zero_mul]
  have hf : ((small N c \ S).filter fun r ↦ r ∈ d.primeFactors) = d.primeFactors := by
    ext r
    exact mem_filter.trans ⟨And.right,fun hr ↦
      ⟨mem_sdiff.mpr ⟨factor_set hd hr,fun hr' ↦ h ⟨r,hr,hr'⟩⟩,hr⟩⟩
  congr 1
  unfold bias ratio
  rw [← prod_filter,hf]

theorem response_bound (hn : threshold ≤ N) (he : Even N) (hc : 0 < c) (hu : c ≤ 0.41175)
    (hct : c ≤ t) (ht : t ≤ top) (hd : d ∈ divisors N c) :
    |response N (weight N c t) d| ≤
      rho N c t - Q11.density (small N c) * (1 - |bias (small N c) d ∅|) := by
  have hem := empty_mem_powerset (small N c)
  rw [response_eq hn he hc hu hct ht hd,← law_sum hn he hc hu hct ht]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [← sum_erase_add _ _ hem,← sum_erase_add (small N c).powerset (law N c t) hem,
    abs_mul,law_empty,abs_of_pos (positive_density he c)]
  have hf : (∑ S ∈ (small N c).powerset.erase ∅, |law N c t S * bias (small N c) d S|) ≤
      ∑ S ∈ (small N c).powerset.erase ∅, law N c t S := by
    refine sum_le_sum fun S hS ↦ ?_
    have hx := law_nn hn he hc t (mem_erase.mp hS).2
    rw [abs_mul,abs_of_nonneg hx]
    exact mul_le_of_le_one_right hx (bias_abs he _ _ _)
  linarith only [hf]

theorem response_abs (hn : threshold ≤ N) (he : Even N) (hc : 0 < c) (hu : c ≤ 0.41175)
    (hct : c ≤ t) (ht : t ≤ top) (d : ℕ) :
    |response N (weight N c t) d| ≤ rho N c t := by
  by_cases hd : d ∈ divisors N c
  · exact (response_bound hn he hc hu hct ht hd).trans
      (sub_le_self _ (mul_nonneg (positive_density he _).le (sub_nonneg.mpr (bias_abs he _ _ _))))
  rw [response_zero hd,abs_zero]
  exact rho_nn hn he hc hu hct ht

/-- Choose the smallest convenient cutoff on the reciprocal branch.
The cost of Rosser overcount is then less than 15.8% of the total. -/
def cut : ℝ := 0.166634
def a (N : ℕ) := weight N cut top

private theorem cutpos : 0 < cut := by norm_num [cut]
private theorem cutupper : cut ≤ 0.41175 := by norm_num [cut]
private theorem cuttop : cut ≤ top := by norm_num [cut,top]

theorem valid (hn : threshold ≤ N) : Upper N (Cut.z N cut) (a N) :=
  upper hn cutpos cutupper cuttop le_rfl

theorem mass_le (hn : threshold ≤ N) (he : Even N) :
    rho N cut top ≤ coeff * CN N / log N := phi_le hn he le_rfl cutupper

theorem mass_ratio (hn : threshold ≤ N) (he : Even N) :
    rho N cut top ≤ 1.187387 * Q11.density (small N cut) := by
  have hp := zero_lt_one.trans (large hn)
  have hl := log_pos (large hn)
  have heq : log (Kernel53.level N cut ((N:ℝ)^top)) / log (Core53.z N cut) = top/cut := by
    rw [level hn cuttop,Core53.z,log_rpow hp,log_rpow hp,mul_div_mul_right _ _ hl.ne']
  have hf : Kernel53.factor true N cut ((N:ℝ)^top) ≤ 1.187387 := by
    have hε := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 10^10)
      (pow_le_pow_right₀ (by norm_num) (by decide : 10 ≤ 9995))
    simp only [Kernel53.factor,ite_true,heq]
    rw [buchstabF_on_zero_three _ (by norm_num [top,cut]) (by norm_num [top,cut]),
      S12.preGen_error]
    exact (add_le_add (div_le_div_of_nonneg_right BP15.constant_upper
      (by norm_num [top,cut])) hε).trans (by norm_num [top,cut])
  rw [rho,phi_eq hn cutpos cutupper cuttop le_rfl,mul_comm (1.187387:ℝ)]
  exact (BL05.upper_density hn he cutpos ((N:ℝ)^top)).2.trans
    (mul_le_mul_of_nonneg_left hf (positive_density he _).le)

theorem large_response (hn : threshold ≤ N) (he : Even N) (hr : r ∈ d.primeFactors)
    (hlarge : 10000 ≤ r) : |response N (a N) d| ≤ 0.1579 * rho N cut top := by
  by_cases hd : d ∈ divisors N cut
  · have hm := factor_set hd hr
    have hb : |bias (small N cut) d ∅| ≤ 1/9998 := by
      rw [bias,sdiff_empty,abs_prod]
      have hx : ({r} : Finset ℕ) ⊆ small N cut := singleton_subset_iff.mpr hm
      refine (prod_le_prod_of_subset_of_le_one₀ hx (fun r _ ↦ abs_nonneg (ratio d r))
        (fun r h _ ↦ ratio_abs he h d)).trans ?_
      have h : (10000:ℝ) ≤ r := by exact_mod_cast hlarge
      rw [prod_singleton,ratio,ite_eq_left hr,abs_neg,
        abs_of_nonneg (div_nonneg zero_le_one (by linarith))]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith)
    have hV := positive_density he cut
    unfold a
    linarith only [response_bound hn he cutpos cutupper cuttop (le_refl top) hd,
      mul_le_mul_of_nonneg_left hb hV.le,mass_ratio hn he,hV]
  rw [a,response_zero hd,abs_zero]
  exact mul_nonneg (by norm_num) (rho_nn hn he cutpos cutupper cuttop le_rfl)

/-- A second estimate becomes useful at the upper end of the small
conductor interval. Only squarefree moduli enter. -/
theorem totient_response (hn : threshold ≤ N) (he : Even N) (hd : 0 < d) :
    |response N (a N) d| ≤ 0.26313 * log N * (d.totient:ℝ)⁻¹ := by
  let A := (moduli N).filter fun q ↦ d ∣ q
  let B := A.filter fun q ↦ a N q ≠ 0
  have hs : B ⊆ A81N15.mult N d := by
    intro q hq
    obtain ⟨hq,hw⟩ := mem_filter.mp hq
    obtain ⟨hq,hdq⟩ := mem_filter.mp hq
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp hq).1,
      (factors (c:=cut) (t:=top) hw).1⟩,hdq⟩
  have h : response N (a N) d = ∑ q ∈ B, a N q / (q.totient:ℝ) := by
    symm
    apply sum_filter_of_ne
    intro q _ hw hq
    apply hw
    rw [hq,zero_div]
  rw [h]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g:=fun q : ℕ ↦ (q.totient:ℝ)⁻¹)
    fun q _ ↦ ?_).trans ((sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ ↦ by positivity)).trans
      (A81N15.multiple_phi hn he hd)))
  rw [abs_div,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) q.totient),div_eq_mul_inv]
  exact mul_le_of_le_one_left (by positivity) (unit hn cutpos top q)

def localRatio (d : ℕ) := ∏ r ∈ d.primeFactors, -(1/((r:ℝ)-2))

def charge (N d : ℕ) (y : ℝ) :=
  if d ∈ divisors N cut then
    if ∀ r ∈ d.primeFactors, r < Mertens52.start then rho N cut top * localRatio d * y
    else min (0.1579 * rho N cut top) (0.26313 * log N * (d.totient:ℝ)⁻¹) * |y|
  else 0

theorem charge_le (hn : threshold ≤ N) (he : Even N) (d : ℕ) (y : ℝ) :
    response N (a N) d * y ≤ charge N d y := by
  unfold charge
  split
  · rename_i hd
    split
    · rename_i h
      rw [a,response_pre hn he cutpos cutupper cuttop le_rfl hd h,localRatio]
    rename_i h
    push Not at h
    obtain ⟨r,hr,hg⟩ := h
    have hr0 : 10000 ≤ r := Article169.T17.start_big.trans hg
    have h1 := large_response hn he hr hr0
    have h2 := totient_response hn he (Nat.pos_of_mem_divisors hd)
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (le_min h1 h2) (abs_nonneg _)
  rename_i hd
  rw [a,response_zero hd,zero_mul]

def signed (N : ℕ) :=
  ∑ x ∈ packet (capN N) with (x.1:ℝ) ≤ Product85.U N, charge N x.1 (Product85.proj N x)

theorem corrected (hn : threshold ≤ N) (he : Even N) :
    correction N (a N) ≤ signed N := by
  rw [correction_eq]
  exact sum_le_sum fun _ _ ↦ charge_le hn he _ _

/- Bound the full ordered product region by using the logarithm in
both coordinates. This avoids a factor 1/0.41175 at the lower end. -/
open private Article169.Next75A03.mem_interval from Next75A03
open OffDiagonal (outer)
def band (N : ℕ) := Next75A03.interval N 0.41175 0.58825
private theorem on_band (hn : threshold ≤ N) (hr : r ∈ outer N) (hq : q ∈ outer N)
    (hp : r*q ≤ N) : r ∈ band N := by
  have pr := (mem_filter.mp (mem_filter.mp hr).1).2
  have pq := (mem_filter.mp (mem_filter.mp hq).1).2
  have hpr : 0 < (r:ℝ) := Nat.cast_pos.mpr pr.pos
  have hpq : 0 < (q:ℝ) := Nat.cast_pos.mpr pq.pos
  have hh := log_le_log (mul_pos hpr hpq) (by exact_mod_cast hp : (r:ℝ)*q ≤ N)
  rw [log_mul hpr.ne' hpq.ne'] at hh
  exact Article169.Next75A03.mem_interval hn pr
    ((le_div_iff₀ (log_pos (large hn))).mpr (mem_filter.mp hr).2.le)
    ((div_lt_iff₀ (log_pos (large hn))).mpr (by linarith only [hh,(mem_filter.mp hq).2]))

private theorem band_recip (hn : threshold ≤ N) : ∑ r ∈ band N, 1/(r:ℝ) ≤ 0.356735658551 := by
  have hl : log (0.58825/0.41175) ≤ 0.35673565855 := by
    have h := Real.sum_range_sub_log_div_le (x := 0.1765) (by norm_num) 10
    norm_num [sum_range_succ] at h
    rw [show (0.58825/0.41175:ℝ) = (1+0.1765)/(1-0.1765) by norm_num]
    linarith only [(abs_le.mp h).1,(abs_le.mp h).2]
  have h := BL09.interval_sharp hn (by norm_num : (0.01:ℝ) ≤ 0.41175)
      (by norm_num : (0.41175:ℝ) ≤ 0.58825)
  refine le_trans (sum_le_sum fun r hr ↦ ?_) (le_trans h (by linarith only [hl]))
  have pr := (mem_filter.mp (mem_sdiff.mp hr).1).2
  exact one_div_le_one_div_of_le (sub_pos.mpr (by exact_mod_cast pr.one_lt))
    (sub_le_self _ zero_le_one)

private theorem band_height (hn : threshold ≤ N) (hr : r ∈ band N) :
    2 ≤ (N:ℝ)/r ∧ 10^38 ≤ log ((N:ℝ)/r) := by
  obtain ⟨hu,pr⟩ := mem_filter.mp (mem_sdiff.mp hr).1
  have hp := zero_lt_one.trans (large hn)
  have hpr : 0 < (r:ℝ) := Nat.cast_pos.mpr pr.pos
  have h := log_lt_log hpr (Nat.lt_ceil.mp (mem_range.mp hu) :
    (r:ℝ) < (N:ℝ)^(0.58825:ℝ))
  rw [log_rpow hp] at h
  have he : 10^38 ≤ log ((N:ℝ)/r) := by
    rw [log_div hp.ne' hpr.ne']
    linarith only [K15.huge hn,h]
  exact ⟨by linarith only [he,log_le_self (div_nonneg hp.le hpr.le)],he⟩

private theorem by_rows (hn : threshold ≤ N) (f : ℕ → ℕ → ℝ) (hf : ∀ r q, 0 ≤ f r q)
    {C : ℝ} (h : ∀ r ∈ band N, ∑ q ∈ (outer N).filter (fun q ↦ r*q ≤ N), f r q ≤ C * (1/r)) :
    ∑ p ∈ region N, f p.1 p.2 ≤ C * ∑ r ∈ band N, 1/(r:ℝ) := by
  have hs : region N ⊆ (band N ×ˢ outer N).filter (fun p ↦ p.1*p.2 ≤ N) := by
    intro p hp
    obtain ⟨hp,hle⟩ := mem_filter.mp hp
    obtain ⟨hr,hq⟩ := mem_product.mp hp
    exact mem_filter.mpr ⟨mem_product.mpr ⟨on_band hn hr hq hle,hq⟩,hle⟩
  refine (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ ↦ hf _ _)).trans ?_
  rw [sum_filter,sum_product,mul_sum]
  exact sum_le_sum fun r hr ↦ by rw [← sum_filter]; exact h r hr

private theorem logs (hn : threshold ≤ N) :
    ∑ p ∈ region N, log p.2 ≤ 0.356735658552 * N := by
  have h (r : ℕ) (hr : r ∈ band N) :
      (∑ q ∈ (outer N).filter (fun q ↦ r*q ≤ N), log q) ≤
      (1.0000000000001 * N) * (1/(r:ℝ)) := by
    have hpr := (mem_filter.mp (mem_sdiff.mp hr).1).2
    have h0 : 0 < (r:ℝ) := Nat.cast_pos.mpr hpr.pos
    have hx : 0 ≤ (N:ℝ)/r := by positivity
    have hsub : (outer N).filter (fun q ↦ r*q ≤ N) ⊆ (⌊(N:ℝ)/r⌋₊).primesLE := by
      intro q hq
      obtain ⟨hq,hle⟩ := mem_filter.mp hq
      refine Nat.mem_primesLE.mpr ⟨Nat.le_floor ((le_div_iff₀ h0).mpr ?_),
        (mem_filter.mp (mem_filter.mp hq).1).2⟩
      rw [mul_comm]
      exact_mod_cast hle
    refine (sum_le_sum_of_subset_of_nonneg hsub (fun q _ _ ↦ log_natCast_nonneg q)).trans ?_
    rw [← Chebyshev.theta_eq_sum_primesLE]
    obtain ⟨hx2,hl⟩ := band_height hn hr
    have ht := (abs_le.mp (A81N11.psi_fourteen hx2 hl)).2
    have hh : (10:ℝ)^14 ≤ log ((N:ℝ)/r)^14 :=
      pow_le_pow_left₀ (by norm_num) (by linarith only [hl]) 14
    have he := div_le_div_of_nonneg_left hx (by positivity) hh
    rw [show 1.0000000000001 * (N:ℝ) * (1/r) = 1.0000000000001 * ((N:ℝ)/r) by ring]
    linarith only [Chebyshev.theta_le_psi ((N:ℝ)/r),ht,he,hx]
  refine (by_rows hn (fun _ q ↦ log q) (fun _ q ↦ log_natCast_nonneg q) h).trans ?_
  linarith only [mul_le_mul_of_nonneg_left (band_recip hn) (Nat.cast_nonneg (α:=ℝ) N),
    Nat.cast_nonneg (α:=ℝ) N]

def missed (N r q : ℕ) : ℝ :=
  if log r + log q < 0.999999999999 * log N then log N else 0

private theorem loss (hn : threshold ≤ N) :
    ∑ p ∈ region N, missed N p.1 p.2 ≤ (N:ℝ)/10^15 := by
  have hp := zero_lt_one.trans (large hn)
  have hl := log_pos (large hn)
  let X := (N:ℝ)^(0.999999999999:ℝ)
  have hx : 0 < X := rpow_pos_of_pos hp _
  have h (r : ℕ) (hr : r ∈ band N) :
      (∑ q ∈ (outer N).filter (fun q ↦ r*q ≤ N), missed N r q) ≤
      (X * log N) * (1/(r:ℝ)) := by
    have hpr := (mem_filter.mp (mem_sdiff.mp hr).1).2
    have h0 : 0 < (r:ℝ) := Nat.cast_pos.mpr hpr.pos
    have hs : ((outer N).filter fun q ↦ r*q ≤ N).filter
        (fun q : ℕ ↦ log r + log q < 0.999999999999 * log N) ⊆ Icc (1:ℕ) ⌊X/r⌋₊ := by
      intro q hq
      obtain ⟨hq,hlq⟩ := mem_filter.mp hq
      have pq := (mem_filter.mp (mem_filter.mp (mem_filter.mp hq).1).1).2
      have h1 : 0 < (q:ℝ) := Nat.cast_pos.mpr pq.pos
      refine mem_Icc.mpr ⟨pq.pos,Nat.le_floor ((le_div_iff₀ h0).mpr ?_)⟩
      rw [mul_comm,← log_le_log_iff (mul_pos h0 h1) hx,log_mul h0.ne' h1.ne']
      unfold X
      rw [log_rpow hp]
      exact hlq.le
    have hh := card_le_card hs
    rw [Nat.card_Icc,Nat.add_sub_cancel] at hh
    unfold missed
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr hh).trans
      (Nat.floor_le (by positivity : 0 ≤ X/r))) hl.le).trans_eq (by ring)
  refine (by_rows hn (missed N) (by intros; unfold missed; split <;> positivity) h).trans ?_
  have hh : X * log N ≤ (N:ℝ)/10^15 := by
    let x := log N * (1/10^12)
    have he : 10^15 * log N ≤ exp x := by
      refine le_trans ?_ (pow_div_factorial_le_exp x (by unfold x; positivity) 2)
      norm_num [Nat.factorial,x]
      linarith only [mul_le_mul_of_nonneg_right (K15.huge hn) hl.le,hl]
    rw [show X = (N:ℝ)/exp x by
      unfold X
      rw [rpow_def_of_pos hp,show log N * 0.999999999999 = log N - x by unfold x; ring,
        exp_sub,exp_log hp]]
    field_simp
    linarith only [he]
  exact (mul_le_of_le_one_right (mul_pos hx hl).le ((band_recip hn).trans (by norm_num))).trans hh

theorem region_bound (hn : threshold ≤ N) :
    ((region N).card:ℝ) ≤ 0.713471317106 * N / log N := by
  have hsw : ∑ p ∈ region N, log p.1 = ∑ p ∈ region N, log p.2 := by
    have h (p : ℕ × ℕ) (hp : p ∈ region N) : p.swap ∈ region N := by
      obtain ⟨hp,hle⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨mem_product.mpr (mem_product.mp hp).symm,
        (Nat.mul_comm p.2 p.1).le.trans hle⟩
    exact sum_bij' (fun p _ ↦ p.swap) (fun p _ ↦ p.swap) h h
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  have h : ∑ _p ∈ region N, (0.999999999999 * log N) ≤
      ∑ p ∈ region N, (log p.1 + log p.2 + missed N p.1 p.2) := by
    refine sum_le_sum fun p _ ↦ ?_
    unfold missed
    split
    · linarith only [log_natCast_nonneg p.1,log_natCast_nonneg p.2,log_natCast_nonneg N]
    · rename_i h; linarith only [h]
  rw [sum_const,nsmul_eq_mul,sum_add_distrib,sum_add_distrib,hsw] at h
  rw [le_div_iff₀ (log_pos (large hn))]
  linarith only [h,logs hn,loss hn,Nat.cast_nonneg (α:=ℝ) N]

private theorem negligible (hn : threshold ≤ N) :
    (Cut.z N cut:ℝ) + 1 + (N:ℝ)/(10^25 * log N ^ 4) ≤ H N / 10^20 := by
  have hp := zero_lt_one.trans (large hn)
  have hl := log_pos (large hn)
  have hc : 0 < CN N := by linarith only [Sector.cn N]
  have hs : (N:ℝ)^cut ≤ H N / 10^22 := by
    let x := (1-cut) * log N
    have he : 10^24 * log N^2 ≤ exp x := by
      have hx : 0 ≤ x := mul_nonneg (by norm_num [cut]) hl.le
      refine le_trans ?_ (pow_div_factorial_le_exp x hx 3)
      norm_num [Nat.factorial,x,cut]
      linarith only [mul_le_mul_of_nonneg_right (K15.huge hn) (sq_nonneg (log N)),sq_nonneg (log N)]
    rw [show (N:ℝ)^cut = (N:ℝ)/exp x by
      rw [rpow_def_of_pos hp,show log N * cut = log N - x by unfold x; ring,exp_sub,exp_log hp],H]
    field_simp
    linarith only [mul_le_mul_of_nonneg_left he hc.le,
      mul_le_mul_of_nonneg_right (Sector.cn N).le (sq_nonneg (log N)),sq_nonneg (log N)]
  have hx : (N:ℝ)/(10^25 * log N ^ 4) ≤ H N / 10^22 := by
    have h1 : 1 ≤ log N^2 := one_le_pow₀ (by linarith only [K15.huge hn])
    rw [H]
    field_simp
    linarith only [mul_le_mul_of_nonneg_left h1 hc.le,Sector.cn N]
  have hceil : (Cut.z N cut:ℝ) < (N:ℝ)^cut + 1 := Nat.ceil_lt_add_one (by positivity)
  have h1 : 1 ≤ (N:ℝ)^cut := one_le_rpow (large hn).le cutpos.le
  linarith only [hs,hx,hceil,h1]

theorem principal (hn : threshold ≤ N) (he : Even N) :
    (region N).card * rho N cut top ≤ 5.708912319312 * H N := by
  refine (mul_le_mul (region_bound hn) (mass_le hn he)
    (rho_nn hn he cutpos cutupper cuttop le_rfl) (by positivity)).trans ?_
  rw [show (0.713471317106 * N / log N) * (coeff * CN N / log N) =
    (0.713471317106 * coeff) * H N by unfold H; ring]
  exact mul_le_mul_of_nonneg_right (by norm_num [coeff]) (P13.hpos (above hn)).le

theorem analytic (hn : threshold ≤ N) (he : Even N) :
    mainCost N (a N) ≤ 5.708912319312 * H N + signed N := by
  rw [exact_main]
  exact add_le_add (principal hn he) (corrected hn he)

theorem off_diagonal (hn : threshold ≤ N) (he : Even N) :
    (OffDiagonal.count N:ℝ) ≤ 2.854456159657 * H N + signed N / 2 := by
  have h := Product85.sieve hn he (valid hn)
  unfold price at h
  have hx : (0:ℝ) ≤ (N:ℝ)/(10^25 * log N^4) := by positivity
  linarith only [h,analytic hn he,negligible hn,hx,P13.hpos (above hn)]

theorem bill (hn : threshold ≤ N) (he : Even N) :
    Close83.rowBill N ≤ A85N05.other N + 51.380210873826 * H N + 9 * signed N := by
  rw [A85N05.bill_eq hn]
  linarith only [off_diagonal hn he]

theorem margin (hn : threshold ≤ N) (he : Even N) :
    Close85.limit N - 51.380210873826 * H N - A85N05.other N - 9 * signed N <
    18 * ((D b170 N : ℝ) - (3439258:ℝ)/10^12 * H N) := by
  linarith only [Close85.margin hn he,bill hn he]

/- Retain a chosen secondary character term and apply the totient loss
only to deviations from that term. The index set agrees with A80N05.low. -/
open A80N05 (low spike)
theorem correction_low (N : ℕ) :
    correction N (a N) = ∑ x ∈ low N N, response N (a N) x.1 * Product85.proj N x := by
  rw [correction_eq]
  symm
  refine sum_subset ?_ ?_
  · intro x hx
    obtain ⟨hx,hl⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨(mem_filter.mp hx).1,hl⟩
  intro x hx hx'
  have hd : x.1 ∉ divisors N cut := by
    intro hd
    obtain ⟨hp,hsmall⟩ := mem_filter.mp hx
    have hN : (modulus (small N cut)).Coprime N :=
      (Sift.coprime (mem_powerset.mpr (Subset.refl _))).symm
    exact hx' (mem_filter.mpr ⟨mem_filter.mpr ⟨hp,
      Nat.Coprime.of_dvd_left (Nat.mem_divisors.mp hd).1 hN⟩,hsmall⟩)
  rw [a,response_zero hd,zero_mul]

def deviation (N : ℕ) (f : Pair → ℝ) :=
  ∑ x ∈ low N N, |Product85.proj N x - f x| / (x.1.totient:ℝ)

theorem transfer_low (hn : threshold ≤ N) (he : Even N) (f : Pair → ℝ) :
    correction N (a N) ≤ (∑ x ∈ low N N, charge N x.1 (f x)) +
      0.26313 * log N * deviation N f := by
  rw [correction_low,deviation,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun x hx ↦ ?_
  have hd : 0 < x.1 := lt_of_lt_of_le (by decide)
    (A80N05.in_packet.mp (mem_filter.mp (mem_filter.mp hx).1).1).1
  have h := (le_abs_self (response N (a N) x.1 * (Product85.proj N x - f x)))
  rw [abs_mul] at h
  have hb := h.trans (mul_le_mul_of_nonneg_right (totient_response hn he hd)
    (abs_nonneg (Product85.proj N x - f x)))
  rw [div_eq_mul_inv]
  linarith only [hb,charge_le hn he x.1 (f x)]

theorem isolate (hn : threshold ≤ N) (he : Even N) {x : Pair} (hx : x ∈ low N N) (y : ℝ) :
    correction N (a N) ≤ charge N x.1 y + 0.26313 * log N * deviation N (spike x y) := by
  have h := transfer_low hn he (spike x y)
  rw [sum_eq_single_of_mem x hx] at h
  · simpa only [spike,eq_self_iff_true,ite_true] using h
  intro z _ hz
  simp [spike,hz,charge]

theorem exact_off (hn : threshold ≤ N) (he : Even N) :
    (OffDiagonal.count N:ℝ) ≤ 2.854456159657 * H N + correction N (a N) / 2 := by
  have h := Product85.sieve hn he (valid hn)
  rw [price,exact_main] at h
  change _ ≤ _ + 1 + (((region N).card:ℝ) * rho N cut top + correction N (a N) +
    (N:ℝ)/(10^25 * log N^4))/2 at h
  have hx : (0:ℝ) ≤ (N:ℝ)/(10^25 * log N^4) := by positivity
  linarith only [h,principal hn he,negligible hn,hx,P13.hpos (above hn)]

/-- Explicit signed budget, with no unpriced sieve main term. -/
theorem budget (hn : threshold ≤ N) (he : Even N) :
    15.242749862730101610 * H N - A85N05.other N - 9 * correction N (a N) <
    18 * ((D b170 N : ℝ) - (3439258:ℝ)/10^12 * H N) := by
  linarith only [Close85.lower hn he,Close85.margin hn he,A85N05.bill_eq hn,exact_off hn he]

theorem budget_model (hn : threshold ≤ N) (he : Even N) (f : Pair → ℝ) :
    15.242749862730101610 * H N - A85N05.other N -
      9 * (∑ x ∈ low N N, charge N x.1 (f x)) - 2.36817 * log N * deviation N f <
      18 * ((D b170 N : ℝ) - (3439258:ℝ)/10^12 * H N) := by
  linarith only [budget hn he,transfer_low hn he f]

#print axioms valid
#print axioms phi_le
#print axioms response_pre
#print axioms large_response
#print axioms region_bound
#print axioms off_diagonal
#print axioms isolate
#print axioms budget_model
end Article169.A86N10
