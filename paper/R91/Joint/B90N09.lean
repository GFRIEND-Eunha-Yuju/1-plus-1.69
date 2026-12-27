import A90N03
import Close90

/-! Rank corrections for the switched complementary sieve. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000
open scoped Classical
namespace Article169.B90N09
open Finset Real
open A90N09 (edge rate rate_nn rate_le units edge_log)
open A90N09.Coupled (band phase wave pairWave project)
open A90N09.Joint (cutPrimes z payment weight)
open A88N05 (region survivors)
open C86N05 (rem)
open GoldbachBelowTwo.Sieve GoldbachBelowTwo.Sieve.Linear
  GoldbachBelowTwo.Lower170 GoldbachBelowTwo.Lower170.Wire

variable {N k : ℕ}

abbrev box (N : ℕ) := region (band N) (band N) N
abbrev good (N : ℕ) := survivors (band N) (band N) N
def rough (N : ℕ) (x : ℕ × ℕ) := siftInd (cutPrimes N) (rem N x)
def mass (N : ℕ) := ∑ x ∈ box N, rough N x
def primeMass (N : ℕ) := ∑ x ∈ good N, rough N x
def spill (N k : ℕ) := ∑ x ∈ box N,
  if ¬ (rem N x).Prime ∧ (rem N x).primeFactorsList.length % k = 1 then rough N x else 0
def clean (N k : ℕ) := pairWave N k - k * spill N k
def target (N : ℕ) := 0.388799613559136362648 * H N + 16/3 * A78N17.plus00 N

theorem rough_nn (N : ℕ) (x : ℕ × ℕ) : 0 ≤ rough N x := by
  unfold rough siftInd
  split <;> norm_num

theorem spill_nn (N k : ℕ) : 0 ≤ spill N k :=
  sum_nonneg fun x _ ↦ by split <;> first | exact rough_nn _ _ | exact le_rfl

/-- Remove exactly those non-prime remainders with the prime residue of Ω. -/
theorem identity (hn : threshold ≤ N) (hk : 2 ≤ k) :
    clean N k = (k:ℝ) * primeMass N - mass N := by
  unfold clean pairWave primeMass mass spill good survivors
  rw [project hn (fun x ↦ wave N k (rem N x)),sum_filter,mul_sum,mul_sum,
    ← sum_sub_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun x _ ↦ ?_
  change (rough N x * phase k (rem N x)) - _ = _
  by_cases hp : (rem N x).Prime
  · simp only [phase,Nat.primeFactorsList_prime hp,List.length_singleton,
      Nat.mod_eq_of_lt (show 1 < k from hk),hp,not_true_eq_false,false_and,ite_true,ite_false]
    ring
  simp only [phase,hp,not_false_eq_true,true_and,ite_false]
  split <;> ring

theorem switch_k (hn : threshold ≤ N) (hk : 2 ≤ k) :
    (k:ℝ) * clean N 4 = 4 * clean N k + (4-k) * mass N := by
  rw [identity hn (by decide),identity hn hk]
  push_cast
  ring

theorem mass_bound (hn : threshold ≤ N) (he : Even N) :
    mass N ≤ 5.706844817370738607 * H N := by
  let S := band N
  have ha : 0.41175 ≤ edge := by norm_num [edge]
  have hb := A88N05.band_above hn (show 0.166633 ≤ edge by norm_num [edge])
  have hr := (A88N05.band_ready _ hn hb).range
  have hc : A90N09.Joint.Flex.Compatible S S N :=
    fun _ h ↦ ⟨fun _ hm ↦ units hn ha hm h,fun _ ht ↦ units hn ha ht h⟩
  have ht := mul_le_mul_of_nonneg_left
    (C89N05.region_card hn ha (by norm_num [edge])) (rate_nn N)
  rw [show rate N * ((2 * log ((1-edge)/edge) + 90 / log N) * ((N:ℝ) / log N)) =
      8.000000000000000016 * (2 * log ((1-edge)/edge) + 90 / log N) * H N by
    unfold rate H; ring] at ht
  have hv : 90 / log N ≤ 90 / 10^40 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (Grid80.tall hn)
  have hp := P13.hpos (above hn)
  have hs : mass N ≤ ∑ x ∈ region S S N, payment N (weight N) x :=
    sum_le_sum fun _ hx ↦ A90N09.Joint.Flex.dominates S S hn hx
  linarith only [hs,A90N09.Joint.Flex.switched S S hn he hb hr hc,
    mul_le_mul_of_nonneg_right (rate_le N) (Nat.cast_nonneg (α:=ℝ) (region S S N).card),
    ht,hp,mul_le_mul_of_nonneg_right hv hp.le,mul_le_mul_of_nonneg_right edge_log hp.le]

theorem prime_lower (hn : threshold ≤ N) :
    2 * (B b170 N:ℝ) ≤ primeMass N + H N / 10^98 := by
  have hb := A88N05.band_above hn (show 0.166633 ≤ edge by norm_num [edge])
  have hr := (A88N05.band_ready _ hn hb).range
  have h := A90N09.Joint.Flex.small_pairs _ _ hn hr hb
  have hbridge := D89N06.bridge_finer hn (b:=b170) (a:=edge)
    (by norm_num [b170]) (by norm_num [b170,edge])
  have ht : ((good N).card:ℝ) ≤
      ((good N).filter fun x ↦ rem N x ≤ z N).card + primeMass N := by
    unfold primeMass
    rw [← sum_boole,← sum_add_distrib,← mul_one ((good N).card:ℝ),← nsmul_eq_mul,← sum_const]
    refine sum_le_sum fun x hx ↦ ?_
    split
    · exact le_add_of_nonneg_right (rough_nn _ _)
    · rename_i hz
      have hpr := (mem_filter.mp hx).2
      rw [zero_add]
      unfold rough siftInd
      refine le_of_eq (ite_eq_left ?_).symm
      intro p hp hd
      apply hz
      rw [← (Nat.prime_dvd_prime_iff_eq (Sift.is_prime N _ p hp) hpr).mp hd]
      exact Nat.le_floor (S10.small_lt_z hn hp).le
  linarith only [h,ht,hbridge,P13.hpos (above hn)]

def slack (N : ℕ) := 5.706844817370738607 * H N - mass N

theorem corrected (hn : threshold ≤ N) :
    8 * (B b170 N:ℝ) + 4 * spill N 4 + slack N ≤
      5.706844817370738608 * H N + pairWave N 4 := by
  have h := identity hn (k:=4) (by decide)
  unfold clean at h
  norm_num only [Nat.cast_ofNat] at h
  unfold slack
  linarith only [prime_lower hn,h,P13.hpos (above hn)]

theorem obstruction (hn : threshold ≤ N) (he : Even N)
    (hd : (D b170 N:ℝ) ≤ (3439258:ℝ)/10^12 * H N) :
    target N + 4 * spill N 4 + slack N < pairWave N 4 := by
  unfold target
  linarith only [(Close90.obstruction hn he hd).1,corrected hn]

theorem point (hn : threshold ≤ N) (he : Even N)
    (h : pairWave N 4 ≤ target N + 4 * spill N 4 + slack N) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  exact lt_of_not_ge fun hd ↦ (obstruction hn he hd).not_ge h

#print axioms identity
#print axioms switch_k
#print axioms mass_bound
#print axioms corrected
#print axioms obstruction
#print axioms point

open V04 (size)
abbrev cut : ℝ := 0.16666666666666666666

/-- No exception for a divisor of N. Such a factor must be a factor of t*m. -/
lemma factor_size (hn : threshold ≤ N) {x : ℕ × ℕ} (hx : x ∈ box N)
    (hr : rough N x ≠ 0) {p : ℕ} (hp : p ∈ (rem N x).primeFactorsList) :
    cut ≤ size N p := by
  have h0 : rem N x ≠ 0 := by
    intro e
    simp [e] at hp
  obtain ⟨pp,hd⟩ := (Nat.mem_primeFactorsList h0).mp hp
  obtain ⟨hxy,hl⟩ := mem_filter.mp hx
  obtain ⟨ht,hm⟩ := mem_product.mp hxy
  have big {q : ℕ} (hq : q ∈ band N) : cut ≤ size N q := by
    have hN := show (1:ℝ) < N by exact_mod_cast (above hn)
    have h := log_lt_log (rpow_pos_of_pos (zero_lt_one.trans hN) _) (mem_filter.mp hq).2.2
    rw [log_rpow (zero_lt_one.trans hN)] at h
    exact (le_div_iff₀ (log_pos hN)).mpr
      ((mul_le_mul_of_nonneg_right (show cut ≤ edge by norm_num [cut,edge])
        (log_natCast_nonneg N)).trans h.le)
  by_cases h : p ∣ N
  · have hprod : p ∣ x.1*x.2 := by
      have e := Nat.dvd_sub h hd
      unfold rem at e
      rwa [Nat.sub_sub_self hl] at e
    rcases pp.dvd_mul.mp hprod with h|h
    · rw [(Nat.prime_dvd_prime_iff_eq pp (mem_filter.mp ht).2.1).mp h]
      exact big ht
    · rw [(Nat.prime_dvd_prime_iff_eq pp (mem_filter.mp hm).2.1).mp h]
      exact big hm
  by_contra! hsmall
  have hpN : p < N := (Nat.le_of_dvd (Nat.pos_of_ne_zero h0) hd).trans_lt
    (Nat.sub_lt (zero_lt_one.trans (above hn))
      (Nat.mul_pos (mem_filter.mp ht).2.1.pos (mem_filter.mp hm).2.1.pos))
  have hmem : p ∈ cutPrimes N := mem_filter.mpr
    ⟨mem_filter.mpr ⟨mem_range.mpr hpN,pp⟩,hsmall,h⟩
  exact hr (ite_eq_right fun h' ↦ h' p hmem hd)

theorem rank_bound (hn : threshold ≤ N) {x : ℕ × ℕ} (hx : x ∈ box N)
    (hr : rough N x ≠ 0) : (rem N x).primeFactorsList.length ≤ 6 := by
  let n := rem N x
  by_cases h0 : n = 0
  · change n.primeFactorsList.length ≤ 6
    simp [h0]
  have hp := Nat.prod_primeFactorsList h0
  have hv := A90N07.log_prod N n.primeFactorsList (hp.symm ▸ h0)
  rw [hp] at hv
  have bound (l : List ℕ) (hs : ∀ p ∈ l, cut ≤ size N p) :
      (l.length:ℝ) * cut ≤ (l.map (size N)).sum := by
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.length_cons,List.map_cons,List.sum_cons,Nat.cast_add,Nat.cast_one]
      linarith only [ih (fun p h ↦ hs p (List.mem_cons_of_mem _ h)),hs a (by simp)]
  have h := bound n.primeFactorsList (fun _ hp ↦ factor_size hn hx hr hp)
  rw [hv] at h
  have hu : size N n ≤ 1 := by
    have hL := log_pos (show (1:ℝ) < N by exact_mod_cast (above hn))
    rw [size,div_le_iff₀ hL,one_mul]
    exact log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)) (Nat.cast_le.mpr (Nat.sub_le _ _))
  by_contra! ht
  have hl : (7:ℝ) ≤ n.primeFactorsList.length := by exact_mod_cast ht
  unfold cut at h
  linarith only [h,hu,hl]

def rank (N j : ℕ) :=
  ∑ x ∈ box N, if (rem N x).primeFactorsList.length = j then rough N x else 0

lemma rank_one {n : ℕ} (h : n.primeFactorsList.length = 1) : n.Prime := by
  have hn : n ≠ 0 := by rintro rfl; simp at h
  obtain ⟨r,hr⟩ := List.length_eq_one_iff.mp h
  have hp := Nat.prod_primeFactorsList hn
  have hpr := Nat.prime_of_mem_primeFactorsList (show r ∈ n.primeFactorsList by simp [hr])
  rw [hr,List.prod_singleton] at hp
  exact hp ▸ hpr

theorem spill_four (hn : threshold ≤ N) : spill N 4 = rank N 5 := by
  refine sum_congr rfl fun x hx ↦ ?_
  by_cases hr : rough N x = 0
  · simp [hr]
  have hh := rank_bound hn hx hr
  by_cases hp : (rem N x).Prime
  · simp [hp,Nat.primeFactorsList_prime hp]
  have hn1 : (rem N x).primeFactorsList.length ≠ 1 := mt rank_one hp
  simp only [hp,not_false_eq_true,true_and]
  simp only [show (rem N x).primeFactorsList.length % 4 = 1 ↔
    (rem N x).primeFactorsList.length = 5 by omega]

theorem spill_six (hn : threshold ≤ N) (hk : 6 ≤ k) : spill N k = 0 := by
  refine sum_eq_zero fun x hx ↦ ?_
  split
  · rename_i h
    by_contra hr
    have hl := (rank_bound hn hx hr).trans hk
    have e := h.2
    rcases hl.eq_or_lt with ht|ht
    · rw [ht,Nat.mod_self] at e
      contradiction
    rw [Nat.mod_eq_of_lt ht] at e
    exact h.1 (rank_one e)
  rfl

theorem four_six (hn : threshold ≤ N) :
    3 * pairWave N 4 + mass N = 2 * pairWave N 6 + 12 * rank N 5 := by
  have h := switch_k hn (k:=6) (by decide)
  unfold clean at h
  rw [spill_four hn,spill_six hn le_rfl] at h
  norm_num only [Nat.cast_ofNat] at h
  linarith only [h]

theorem exact_test (hn : threshold ≤ N) :
    pairWave N 4 ≤ target N ↔
      2 * pairWave N 6 + 12 * rank N 5 ≤ 3 * target N + mass N := by
  constructor <;> intro h <;> linarith only [four_six hn,h]

#print axioms rank_bound
#print axioms spill_four
#print axioms spill_six
#print axioms four_six
#print axioms exact_test

namespace Lower
open Sift (small modulus is_prime positive_density ordinary)
open Charge55 Wider51
open Decomp (gShift)
open Product86 (exceptionSet)
open private Article169.BG08.constant_lower from Route57.G08
attribute [local irreducible] Mertens52.start Mertens52.eps
variable {q : ℕ}
def depth (N : ℕ) := (N:ℝ) ^ (0.49989:ℝ)
def wt (N : ℕ) := Kernel53.coeff false N cut (depth N)
def supp (N : ℕ) := (modulus (cutPrimes N)).divisors.filter fun q ↦ wt N q ≠ 0
def rho (N : ℕ) := wDensity (cutPrimes N) gShift (wt N)
def delta (N : ℕ) := (29/10^15) * Q11.density (cutPrimes N)

lemma lev (hn : threshold ≤ N) : Kernel53.level N cut (depth N) = depth N :=
  max_eq_right (rpow_le_rpow_of_exponent_le
    (show (1:ℝ) ≤ N by exact_mod_cast (show 1 ≤ N by have := above hn; omega))
    (by norm_num [cut]))

lemma supported (hn : threshold ≤ N) :
    supp N ⊆ A88N05.moduli (band N) (band N) N := by
  intro q hq
  obtain ⟨hd,hw⟩ := mem_filter.mp hq
  obtain ⟨_,_,hpos,hcop⟩ := T05.coeff_support hw
  have hN := show (1:ℝ) < N by exact_mod_cast (above hn)
  have hl := log_pos hN
  have ht := T05.coeff_level hn (show 0 < cut by norm_num [cut]) hw
  change (q:ℝ) < T17.pre N cut * Kernel53.level N cut (depth N) at ht
  rw [lev hn,depth] at ht
  have hsize : (q:ℝ) ≤ (N:ℝ)^(0.4999:ℝ) := by
    refine ht.le.trans ((mul_le_mul_of_nonneg_right (T17.pre_le hn cut) (by positivity)).trans ?_)
    rw [← rpow_add (zero_lt_one.trans hN)]
    exact rpow_le_rpow_of_exponent_le hN.le (by norm_num)
  have sub := Nat.primeFactors_mono (Nat.mem_divisors.mp hd).1 (Nat.mem_divisors.mp hd).2
  rw [show (modulus (cutPrimes N)).primeFactors = cutPrimes N from
    Nat.primeFactors_prod (Sift.is_prime N cut)] at sub
  have sm : Product85.smooth N q := by
    apply Product85.smooth_of_factors
    intro p pp hdq
    have h := sub (Nat.mem_primeFactors.mpr ⟨pp,hdq,hpos.ne'⟩)
    linarith only [(div_lt_iff₀ hl).mp (mem_filter.mp h).2.1,hl]
  have hunit : ∀ p ∈ band N, p.Coprime q := by
    intro p hp
    have h := log_lt_log (rpow_pos_of_pos (zero_lt_one.trans hN) _) (mem_filter.mp hp).2.2
    rw [log_rpow (zero_lt_one.trans hN)] at h
    have pp := (mem_filter.mp hp).2.1
    apply pp.coprime_iff_not_dvd.mpr
    intro hdq
    have hb := sub (Nat.mem_primeFactors.mpr ⟨pp,hdq,hpos.ne'⟩)
    unfold edge at h
    linarith only [h,(div_lt_iff₀ hl).mp (mem_filter.mp hb).2.1,hl]
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hpos,Nat.le_floor hsize⟩,hcop⟩,
    sm,hunit,hunit⟩

lemma lower (hn : threshold ≤ N) (n : ℕ) :
    wSum (cutPrimes N) (wt N) n ≤ siftInd (cutPrimes N) n := by
  have hz := (S10.z_gt_one_iff hn).mpr (by norm_num [cut] : 0 < cut)
  have hle : Core53.z N cut ≤ Kernel53.level N cut (depth N) := le_max_left _ _
  have hsq : Core53.z N cut ^ 2 ≤ Kernel53.level N cut (depth N) := by
    rw [lev hn,depth,Core53.z,sq,← rpow_add (A88N09.npos hn)]
    exact rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ N from Nat.le_trans
      (by decide : 1 ≤ 2) (above hn))) (by norm_num [cut])
  change wSum (small N cut) (wt N) n ≤ siftInd (small N cut) n
  simp only [wt,Kernel53.coeff,Bool.false_eq_true,ite_false,lamPreLowerGen,ite_eq_left hsq]
  exact (lowerWeights_riLam_split (primeSplit_filter (is_prime N cut) Mertens52.start)
    (filter_union_split Mertens52.start) (hz.trans_le hle)
    (fun p h ↦ (S10.small_lt_z hn (mem_filter.mp h).1).trans_le hle)).lower n

lemma prune (N : ℕ) (f : ℕ → ℝ) :
    ∑ q ∈ supp N, wt N q * f q =
      ∑ q ∈ (modulus (cutPrimes N)).divisors, wt N q * f q := by
  exact sum_subset (filter_subset _ _) fun q h h' ↦ by
    have hz : wt N q = 0 := by_contra fun ht ↦ h' (mem_filter.mpr ⟨h,ht⟩)
    rw [hz,zero_mul]

lemma main_eq (N : ℕ) : ∑ q ∈ supp N, wt N q * (q.totient:ℝ)⁻¹ = rho N := by
  unfold rho wDensity
  change _ = ∑ q ∈ (modulus (cutPrimes N)).divisors, wt N q * gMul gShift q
  rw [← prune N (gMul gShift)]
  refine sum_congr rfl fun q hq ↦ ?_
  rw [S09.gMul_gShift (T05.coeff_support (mem_filter.mp hq).2).2.1,one_div]

lemma exception (hn : threshold ≤ N) (he : Even N) :
    |∑ q ∈ supp N, wt N q * (q.totient:ℝ)⁻¹ *
      A88N05.row (band N) (band N) N (exceptionSet N) q| ≤
      delta N * (box N).card := by
  rcases (exceptionSet N).eq_empty_or_nonempty with h|⟨p,h⟩
  · have h0 : 0 ≤ delta N * (box N).card := mul_nonneg
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 29/10^15) (positive_density he cut).le) (Nat.cast_nonneg _)
    simpa [A88N05.row,h] using h0
  obtain ⟨hp,z,hz⟩ := mem_filter.mp h
  have hs := (A80N05.active_real he (mem_filter.mp (mem_filter.mp hz.1).1).1
    (mem_filter.mp hz.1).2).1
  have hb := (A85N12.small_conductor hn hz).trans
    (U09.small_mono N (by norm_num [cut] : (0.079899:ℝ) ≤ cut))
  have hrec : modulus p.1.primeFactors = p.1 := Nat.prod_primeFactors_of_squarefree hs
  have hb' : 10^100 ≤ modulus p.1.primeFactors := hrec.symm ▸ Page81.large hn hz
  have hx : ∑ q ∈ supp N, wt N q * (q.totient:ℝ)⁻¹ *
      A88N05.row (band N) (band N) N (exceptionSet N) q =
      Moment79.response (cutPrimes N) p.1.primeFactors gShift (wt N) *
        A88N05.proj (band N) (band N) N p := by
    unfold Moment79.response
    rw [← prune N (fun q ↦ if p.1.primeFactors ⊆ q.primeFactors then gMul gShift q else 0),
      sum_mul]
    refine sum_congr rfl fun q hq ↦ ?_
    have hsq := (T05.coeff_support (mem_filter.mp hq).2).2.1
    have hi : p.1 ∣ q ↔ p.1.primeFactors ⊆ q.primeFactors := by
      refine ⟨fun hdq ↦ Nat.primeFactors_mono hdq hsq.ne_zero,fun ht ↦ ?_⟩
      have hv := prod_dvd_prod_of_subset _ _ (fun a : ℕ ↦ a) ht
      rwa [Nat.prod_primeFactors_of_squarefree hs,Nat.prod_primeFactors_of_squarefree hsq] at hv
    rw [A88N05.row,Product86.single hn hz,inter_eq_right.mpr (singleton_subset_iff.mpr hp),
      sum_singleton,S09.gMul_gShift hsq,one_div]
    simp only [hi]
    split <;> simp
  rw [hx,abs_mul]
  exact mul_le_mul (A85N12.response_bound hn he (by norm_num [cut]) hb hb' false (depth N))
    (A88N05.proj_le _ _ N p) (abs_nonneg _) (mul_nonneg (by norm_num) (positive_density he _).le)

lemma factor (hn : threshold ≤ N) : 0.8228 ≤ Kernel53.factor false N cut (depth N) := by
  have hp := A88N09.npos hn
  have hl := A88N09.ln hn
  let t : ℝ := 0.49989 / cut
  have hs : log (Kernel53.level N cut (depth N)) / log (Core53.z N cut) = t := by
    rw [lev hn,depth,Core53.z,log_rpow hp,log_rpow hp,mul_div_mul_right _ _ hl.ne']
  have hlog : 0.69281 ≤ log (t-1) := by
    have h := log_le_sub_one_of_pos (show 0 < 2/(t-1) by norm_num [t,cut])
    rw [log_div (by norm_num) (by norm_num [t,cut])] at h
    unfold t cut at h ⊢
    linarith only [h,log_two_gt_d9]
  have h := mul_le_mul Article169.BG08.constant_lower hlog (by norm_num) cBuchstab_pos.le
  simp only [Kernel53.factor,Bool.false_eq_true,ite_false,hs]
  rw [buchstabf_eq_on_2_4 _ (by norm_num [t,cut]) (by norm_num [t,cut])]
  rw [le_sub_iff_add_le,le_div_iff₀ (by norm_num [t,cut])]
  have h' := mul_le_mul_of_nonneg_right Positive54.eps_small (by norm_num [t,cut] : 0 ≤ t)
  unfold t cut at h h' ⊢
  linarith only [h,h']

lemma density (hn : threshold ≤ N) (he : Even N) :
    5.543 * CN N / log N ≤ rho N - delta N := by
  have h := BE03.density hn he
  have hc : Q11.density (small N ordinary) * (100 / 1149) ≤
      (1 + Mertens52.eps) * (Q11.density (small N cut) * cut) :=
    S17.density_compare hn (a := ordinary) (c := cut)
      (by norm_num [ordinary]) (by norm_num [ordinary,cut])
  have hs := (positive_density he cut).le
  have hl := mul_le_mul_of_nonneg_right Positive54.eps_small hs
  have hv : 6.737 * (CN N / log N) ≤ Q11.density (small N cut) := by
    rw [mul_div_assoc] at h
    unfold cut at hc hs hl ⊢
    linarith only [h,hc,hs,hl,div_nonneg (show 0 ≤ CN N by linarith only [Sector.cn N])
      (log_natCast_nonneg N)]
  have hx := (mul_le_mul_of_nonneg_left (factor hn) hs).trans
    (BL05.lower_density hn he (by norm_num [cut]) (depth N)).1
  change _ ≤ rho N at hx
  have h0 : 0 ≤ CN N / log N := div_nonneg (by linarith only [Sector.cn N]) (log_natCast_nonneg N)
  change _ ≤ rho N - (29/10^15) * Q11.density (small N cut)
  rw [mul_div_assoc]
  linarith only [hv,hx,h0]

#print axioms supported
#print axioms exception
#print axioms density

abbrev model (N q : ℕ) := A88N05.corrected (band N) (band N) N (exceptionSet N) q
def actual (N q : ℕ) : ℝ := (A88N05.onAP (band N) (band N) N q).card

lemma main_lower (hn : threshold ≤ N) (he : Even N) :
    (rho N - delta N) * (box N).card ≤ ∑ q ∈ supp N, wt N q * model N q := by
  refine le_trans (b := rho N * (box N).card +
    ∑ q ∈ supp N, wt N q * (q.totient:ℝ)⁻¹ *
      A88N05.row (band N) (band N) N (exceptionSet N) q) ?_ ?_
  · linarith only [(abs_le.mp (exception hn he)).1]
  rw [← main_eq,sum_mul,← sum_add_distrib]
  refine le_of_eq (sum_congr rfl fun q _ ↦ ?_)
  unfold model A88N05.corrected box
  ring

lemma actual_upper (hn : threshold ≤ N) :
    ∑ q ∈ supp N, wt N q * actual N q ≤ mass N := by
  let f (x : ℕ × ℕ) (q : ℕ) := if q ∣ rem N x then (1:ℝ) else 0
  have e (q : ℕ) : actual N q = ∑ x ∈ box N, f x q := by
    unfold actual A88N05.onAP f
    rw [sum_boole]
    apply congrArg (fun t : Finset (ℕ × ℕ) ↦ (t.card:ℝ))
    apply filter_congr
    intro x hx
    unfold rem
    rw [ZMod.natCast_eq_natCast_iff,Q10.dvd_sub_iff_modEq (mem_filter.mp hx).2]
    exact ⟨fun h ↦ h.symm,fun h ↦ h.symm⟩
  simp_rw [e,mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun x _ ↦ le_trans ?_ (lower hn (rem N x))
  rw [prune N (f x),wSum,sum_filter]
  exact le_of_eq (sum_congr rfl fun q _ ↦ by simp [f])

lemma comparison (hn : threshold ≤ N) (he : Even N) :
    (rho N - delta N) * (box N).card ≤ mass N + H N / 10^241 := by
  have hb := A88N05.band_above hn (show 0.166633 ≤ edge by norm_num [edge])
  have hr := (A88N05.band_ready _ hn hb).range
  have hd : ∑ q ∈ supp N, |actual N q - model N q| ≤ H N / 10^241 :=
    (sum_le_sum_of_subset_of_nonneg (supported hn) (fun _ _ _ ↦ abs_nonneg _)).trans
      ((A88N05.distribution _ _ hn hb he hr).trans (A86N20.error_H hn))
  refine (main_lower hn he).trans (le_trans ?_ (add_le_add (actual_upper hn) hd))
  rw [← sum_add_distrib]
  refine sum_le_sum fun q _ ↦ ?_
  have hw : |wt N q| ≤ 1 := T05.coeff_abs _ _ _ _ _
  have h := mul_le_of_le_one_left (abs_nonneg (actual N q - model N q)) hw
  rw [← abs_mul,mul_sub] at h
  linarith only [(abs_le.mp h).1]

lemma volume (hn : threshold ≤ N) :
    0.71335 * ((N:ℝ)/log N) ≤ ((box N).card:ℝ) := by
  have ha : 0.41175 ≤ edge := by norm_num [edge]
  have hl : 0.356677 ≤ log ((1-edge)/edge) := by
    unfold edge
    have h := Real.sum_range_sub_log_div_le (x := 1-2*0.411764013840016282372) (by norm_num) 6
    norm_num [sum_range_succ] at h ⊢
    linarith only [(abs_le.mp h).1]
  have hu : 120 / log N ≤ 120 / 10^40 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (Grid80.tall hn)
  unfold box band
  rw [C89N05.region_eq_band hn ha]
  refine le_trans ?_ (A86N05.band_lower hn ha (by norm_num [edge]))
  exact mul_le_mul_of_nonneg_right (by linarith only [hu,hl])
    (div_nonneg (Nat.cast_nonneg _) (log_natCast_nonneg _))

end Lower

theorem mass_lower (hn : threshold ≤ N) (he : Even N) :
    3.954099 * H N ≤ mass N := by
  have hp : 0 ≤ 5.543 * CN N / log N := div_nonneg
    (mul_nonneg (by norm_num) (by linarith only [Sector.cn N])) (log_natCast_nonneg N)
  have h := mul_le_mul (Lower.density hn he) (Lower.volume hn)
    (mul_nonneg (by norm_num) (div_nonneg (Nat.cast_nonneg _) (log_natCast_nonneg _)))
    (hp.trans (Lower.density hn he))
  rw [show 5.543 * CN N / log N * (0.71335 * ((N:ℝ)/log N)) =
    3.95409905 * H N by unfold H; ring] at h
  linarith only [h,Lower.comparison hn he,P13.hpos (above hn)]

/-- The uncorrected fourth wave requires a positive fifth-rank charge. -/
theorem wave_upper (hn : threshold ≤ N) (he : Even N) :
    pairWave N 4 + 1.318033 * H N ≤ 2/3 * pairWave N 6 + 4 * rank N 5 := by
  linarith only [four_six hn,mass_lower hn he]

theorem direct_test (hn : threshold ≤ N) (he : Even N)
    (h : pairWave N 6 + 6 * rank N 5 ≤
      2.560248920338704543972 * H N + 8 * A78N17.plus00 N) :
    pairWave N 4 ≤ target N := by
  unfold target
  linarith only [h,wave_upper hn he]

/-- For the article conclusion, the fifth rank need never be bounded. -/
theorem six_test (hn : threshold ≤ N) (he : Even N)
    (h : pairWave N 6 ≤ 2.560248920338704543972 * H N + 8 * A78N17.plus00 N) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  apply point hn he
  rw [spill_four hn]
  unfold target slack
  linarith only [h,wave_upper hn he,mass_bound hn he]

#print axioms mass_lower
#print axioms wave_upper
#print axioms direct_test
#print axioms six_test

/-- A density condition sufficient for the fourth-wave inequality to fail,
without assuming a sign for the fifth-rank contribution. -/
theorem fourth_barrier (hn : threshold ≤ N)
    (h : mass N + target N + 8 * (H N / 10^98) < 8 * (B b170 N:ℝ)) :
    target N + 4 * rank N 5 < pairWave N 4 := by
  have hi := identity hn (k:=4) (by decide)
  unfold clean at hi
  rw [spill_four hn] at hi
  norm_num only [Nat.cast_ofNat] at hi
  linarith only [h,hi,prime_lower hn,P13.hpos (above hn)]

theorem sixth_barrier (hn : threshold ≤ N) (he : Even N)
    (hd : (D b170 N:ℝ) ≤ (3439258:ℝ)/10^12 * H N) :
    3.436621829024073847472 * H N + 8 * A78N17.plus00 N + slack N < pairWave N 6 := by
  have h := obstruction hn he hd
  rw [spill_four hn] at h
  unfold target slack at *
  linarith only [h,four_six hn]

/-- An application of the sharp pair estimate with the moving anchor. -/
theorem counted (hn : threshold ≤ N) (he : Even N) :
    0.0000034392580000002 * H N + 2/3 * A78N17.plus00 N +
      A90N09.refund N 0.476206872843831663472 / 2 < (D 0.9091506706651595976 N:ℝ) := by
  have hl : log ((1-0.476206872843831663472)/0.476206872843831663472) ≤
      0.09524444423327929619 := by
    have h := Real.sum_range_sub_log_div_le (x:=1-2*0.476206872843831663472) (by norm_num) 11
    norm_num [sum_range_succ] at h ⊢
    linarith only [(abs_le.mp h).2]
  have h := Anchor90.signed hn he
  rw [P01.split 0.9091506706651595976,Nat.cast_add] at h
  have ht := A90N09.bad_with_refund hn he (b:=0.9091506706651595976)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl
  linarith only [ht,h,P13.hpos (above hn)]

theorem explicit_count (N : ℕ) (he : Even N) (hn : GoldbachBelowTwo.E 7 14000 ≤ N) :
    (3439258:ℝ)/10^12 * GoldbachBelowTwo.H N <
      (GoldbachBelowTwo.D 0.9091506706651595976 N:ℝ) := by
  rw [← Nero.e] at hn
  rw [← Nero.d,← Nero.h]
  linarith only [counted hn he,A90N09.refund_nn hn 0.476206872843831663472,
    A78N17.plus_nonneg N,P13.hpos (above hn)]

theorem positive (hn : threshold ≤ N) (he : Even N) :
    0.0000000000000000002 * H N < (D 0.909150279814778951 N:ℝ) := by
  have hl : log ((1-0.4762067656103963003201)/0.4762067656103963003201) ≤
      0.09524487414052929619 := by
    have h := Real.sum_range_sub_log_div_le (x:=1-2*0.4762067656103963003201) (by norm_num) 11
    norm_num [sum_range_succ] at h ⊢
    linarith only [(abs_le.mp h).2]
  have h := Anchor90.chen hn he
  rw [P01.split 0.909150279814778951,Nat.cast_add] at h
  have ht := A90N09.bad_with_refund hn he (b:=0.909150279814778951)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl
  linarith only [ht,h,P13.hpos (above hn),A90N09.refund_nn hn 0.4762067656103963003201]

theorem li_liu (N : ℕ) (he : Even N) (hn : GoldbachBelowTwo.E 7 14000 ≤ N) :
    GoldbachBelowTwo.LiLiu 0.909150279814778951 N := by
  rw [← Nero.e] at hn
  exact Chen89.standard hn (by norm_num) (positive hn he)

#print axioms fourth_barrier
#print axioms sixth_barrier
#print axioms counted
#print axioms explicit_count
#print axioms positive
#print axioms li_liu

/-- Simultaneous change of modulus. The fifth rank cancels from the parity relation. -/
theorem low_modes (hn : threshold ≤ N) :
    pairWave N 4 + 4 * rank N 3 = 2 * pairWave N 2 + mass N ∧
    3 * pairWave N 4 + 12 * rank N 4 =
      4 * pairWave N 3 + mass N + 12 * rank N 5 := by
  have e (j : ℕ) : pairWave N j =
      ∑ x ∈ box N, rough N x * phase j (rem N x) :=
    project hn (fun x ↦ wave N j (rem N x))
  rw [e 4,e 2,e 3]
  unfold mass rank
  simp only [mul_sum,← sum_add_distrib]
  constructor
  all_goals
    refine sum_congr rfl fun x hx ↦ ?_
    by_cases hr : rough N x = 0
    · simp [hr]
    have h := rank_bound hn hx hr
    unfold phase
    generalize (rem N x).primeFactorsList.length = j at h ⊢
    interval_cases j <;> norm_num <;> ring

theorem low_barrier (hn : threshold ≤ N) (he : Even N) (h : pairWave N 4 ≤ target N) :
    0.891324846610215909338 * H N + pairWave N 2 / 2 ≤
      rank N 3 + 4/3 * A78N17.plus00 N ∧
    0.696925039830647728014 * H N + pairWave N 3 + 3 * rank N 5 ≤
      3 * rank N 4 + 4 * A78N17.plus00 N := by
  unfold target at h
  obtain ⟨h2,h3⟩ := low_modes hn
  constructor <;> linarith only [h,h2,h3,mass_lower hn he]

/-- An abstract distribution of rank masses, in units of H.
This is not an example of an even integer. It tests the inference from
two exactly vanishing modes, even after deleting the fifth rank. -/
def modelWave (k : ℕ) (r : ℕ → ℚ) : ℚ :=
  ∑ j ∈ Icc 1 6, r j * (if j % k = 1 then (k:ℚ)-1 else -1)

theorem model_obstruction :
    ∃ r : ℕ → ℚ, (∀ j ∈ Icc 1 6, 0 ≤ r j) ∧
      (∑ j ∈ Icc 1 6, r j) = 4.8 ∧ r 1 = 1.6 ∧ r 5 = 0 ∧
      modelWave 2 r = 0 ∧ modelWave 3 r = 0 ∧ modelWave 4 r = 1.6 ∧
      modelWave 6 r = 4.8 := by
  refine ⟨fun j ↦ if j = 1 then 8/5 else if j = 2 then 12/5 else if j = 3 then 4/5 else 0,?_⟩
  decide +kernel

open Charge55 in
theorem printed (h : ∀ N : ℕ, Even N → threshold ≤ N →
    pairWave N 6 ≤ 3.436621829024073847472 * H N + 8 * A78N17.plus00 N) :
    Statement312 := by
  intro N he hn
  exact lt_of_not_ge fun hd ↦ (sixth_barrier hn he hd).not_ge
    ((h N he hn).trans (le_add_of_nonneg_right (sub_nonneg.mpr (mass_bound hn he))))

#print axioms low_modes
#print axioms low_barrier
#print axioms model_obstruction
#print axioms printed

/-- Exact one-sided criterion for the requested raw wave, retaining both
the exceptional fifth rank and the actually unused mass. -/
theorem third_criterion (hn : threshold ≤ N) :
    pairWave N 4 ≤ target N ↔
      pairWave N 3 + 3 * rank N 5 + 1.135111494173332379764 * H N ≤
      3 * rank N 4 + 4 * A78N17.plus00 N + slack N / 4 := by
  unfold target slack
  constructor <;> intro h <;> linarith only [h,(low_modes hn).2]

theorem third_point (hn : threshold ≤ N) (he : Even N)
    (h : pairWave N 3 + 1.135111494173332379764 * H N ≤
      3 * rank N 4 + 4 * A78N17.plus00 N + slack N) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  apply point hn he
  rw [spill_four hn]
  unfold target slack at *
  linarith only [h,(low_modes hn).2]

/-- The factor one third is sharp at the level of nonnegative rank
masses, even if the second mode also vanishes, by model_obstruction. -/
theorem third_ceiling (hn : threshold ≤ N) :
    3 * (pairWave N 4 - 4 * rank N 5) ≤ 4 * pairWave N 3 + mass N := by
  have hr : 0 ≤ rank N 4 := sum_nonneg fun x _ ↦ ite_nonneg (rough_nn N x) le_rfl
  linarith only [(low_modes hn).2,hr]

#print axioms third_criterion
#print axioms third_point
#print axioms third_ceiling
end Article169.B90N09
