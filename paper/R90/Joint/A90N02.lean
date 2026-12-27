import C89N08
import C89N07

/-! R90 A02. Exact marked progression sums for the C89N08 weight. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000
open scoped Classical
namespace Article169.A90N02
open Finset Real C89N08 Sift
open V04 (size)
variable {N p q m d : ℕ}

/-- Explicit signs, including words of lengths zero, one and two. -/
theorem all_units (w : List ℕ) :
    units w = 1000000000 - (atRank 1 w:ℤ) + atRank 2 w - atRank 3 w +
      atRank 4 w - atRank 5 w := by
  match w with
  | [] => rfl
  | [a] => simp [units, atRank, List.sublistsLen_succ_cons, C89N08.fee]
  | [a,b] => simp [units, atRank, List.sublistsLen_succ_cons, C89N08.fee]; ring
  | _::_::_::_ => rfl



def rows (N : ℕ) := (primes N).filter fun p ↦ kept N (N-p)

def siftAP (N d : ℕ) : ℝ := ((rows N).filter fun p ↦ p ≡ N [MOD d]).card

def rank (N k : ℕ) : ℝ := ∑ p ∈ rows N, (atRank k (tags N (N-p)) : ℝ)

theorem signed_expansion (N : ℕ) :
    linear N = (rows N).card -
      (rank N 1 - rank N 2 + rank N 3 - rank N 4 + rank N 5) / 1000000000 := by
  unfold linear signed value
  rw [← sum_filter]
  change (∑ p ∈ rows N, (units (tags N (N-p)) : ℝ) / 1000000000) = _
  simp only [all_units, Int.cast_sub, Int.cast_add, Int.cast_natCast, Int.cast_ofNat,
    ← sum_div, sum_sub_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, rank]
  ring

theorem row_info (hp : p ∈ rows N) : p < N ∧ p.Prime ∧ kept N (N-p) := by
  obtain ⟨hp,hk⟩ := mem_filter.mp hp
  exact ⟨mem_range.mp (mem_filter.mp hp).1,(mem_filter.mp hp).2,hk⟩

theorem sift_sum (N d : ℕ) :
    siftAP N d = ∑ p ∈ rows N, if d ∣ N-p then (1:ℝ) else 0 := by
  rw [siftAP, sum_boole]
  congr 2
  exact filter_congr fun p hp ↦ Nat.modEq_iff_dvd' (row_info hp).1.le

/-- Signed divisor coefficients. The inversion retains all multiplicities. -/
def coeff (N k d : ℕ) : ℝ :=
  ∑ t ∈ d.divisorsAntidiagonal,
    (ArithmeticFunction.moebius t.1 : ℝ) * atRank k (tags N t.2)

theorem rank_AP (N k : ℕ) :
    rank N k = ∑ d ∈ Icc 1 N, coeff N k d * siftAP N d := by
  have h := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq
    (f := coeff N k) (g := fun m ↦ (atRank k (tags N m) : ℝ))).mpr (fun _ _ ↦ rfl)
  simp only [sift_sum, mul_sum, mul_ite, mul_one, mul_zero]
  rw [sum_comm]
  refine sum_congr rfl fun p hp ↦ ?_
  have hm := Nat.sub_pos_of_lt (row_info hp).1
  rw [← sum_filter, ← h _ hm]
  refine sum_congr ?_ fun _ _ ↦ rfl
  ext d
  rw [Nat.mem_divisors,mem_filter,mem_Icc]
  exact ⟨fun ha ↦ ⟨⟨Nat.pos_of_dvd_of_pos ha.1 hm,
    (Nat.le_of_dvd hm ha.1).trans (Nat.sub_le _ _)⟩,ha.1⟩,fun ha ↦ ⟨ha.2,hm.ne'⟩⟩

def marks (N : ℕ) := (primes N).filter fun q ↦ 0.043 ≤ size N q

def wt (N q : ℕ) : ℝ := oneFee (label N q)

private theorem list_mass (s : Finset ℕ) (f : ℕ → ℕ) (l : List ℕ)
    (hl : ∀ q ∈ l, q ∈ s) :
    (l.map f).sum = ∑ q ∈ s, f q * l.count q := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha := hl a (by simp)
    rw [List.map_cons,List.sum_cons,ih (fun q hq ↦ hl q (List.mem_cons_of_mem _ hq))]
    simp only [List.count_cons,Nat.mul_add,sum_add_distrib,mul_ite,mul_one,mul_zero,
      beq_iff_eq]
    rw [sum_ite_eq,ite_eq_left ha,add_comm]

theorem first_factors (hp : p ∈ rows N) :
    (atRank 1 (tags N (N-p)) : ℝ) =
      ∑ q ∈ marks N, wt N q * ((N-p).factorization q : ℝ) := by
  obtain ⟨hlt,pp,hk⟩ := row_info hp
  have hm := Nat.sub_pos_of_lt hlt
  have hf : ∀ q ∈ (N-p).primeFactorsList, q ∈ marks N := by
    intro q hq
    obtain ⟨pr,hd⟩ := (Nat.mem_primeFactorsList hm.ne').mp hq
    have hqn := (Nat.le_of_dvd hm hd).trans_lt (Nat.sub_lt (by omega) pp.pos)
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr hqn,pr⟩,hk.2.2.2 q hq⟩
  have he : atRank 1 (tags N (N-p)) =
      ((N-p).primeFactorsList.map (oneFee ∘ label N)).sum := by
    rw [atRank,List.sublistsLen_one,List.map_map,List.map_reverse,List.sum_reverse,tags,
      ((List.perm_insertionSort _ _).map _).sum_eq,List.map_map]
    rfl
  rw [he,list_mass _ _ _ hf]
  simp only [Nat.primeFactorsList_count_eq,Nat.cast_sum,Nat.cast_mul,Function.comp_apply,wt]

theorem first_powers (N : ℕ) :
    rank N 1 = ∑ q ∈ marks N, wt N q * ∑ j ∈ Icc 1 N, siftAP N (q^j) := by
  simp only [sift_sum]
  conv_rhs =>
    enter [2,q,2]
    rw [sum_comm]
  simp only [mul_sum]
  rw [sum_comm (s:=marks N)]
  refine sum_congr rfl fun p hp ↦ ?_
  rw [first_factors hp]
  refine sum_congr rfl fun q hq ↦ ?_
  have hm := Nat.sub_pos_of_lt (row_info hp).1
  have pr := (mem_filter.mp (mem_filter.mp hq).1).2
  have he : ((Icc 1 N).filter fun j ↦ q^j ∣ N-p) = Icc 1 ((N-p).factorization q) := by
    have hl := (Nat.factorization_lt q hm.ne').trans_le (Nat.sub_le N p)
    ext j
    rw [mem_filter,mem_Icc,mem_Icc,pr.pow_dvd_iff_le_factorization hm.ne']
    omega
  rw [← mul_sum,sum_boole,he,Nat.card_Icc,Nat.add_sub_cancel]


def cell (N i : ℕ) := (marks N).filter fun q ↦ label N q = i

theorem by_cells (N : ℕ) (f : ℕ → ℝ) :
    (∑ q ∈ marks N, wt N q * f q) =
      ∑ i ∈ range 12, (oneFee i:ℝ) * ∑ q ∈ cell N i, f q := by
  have h : ∀ q ∈ marks N, label N q ∈ range 13 :=
    fun q _ ↦ mem_range.mpr (lt_of_le_of_lt (min_le_left _ _) (by decide : 12 < 13))
  rw [← sum_fiberwise_of_maps_to h,sum_range_succ]
  have hz : oneFee 12 = 0 := by decide
  have eq (i : ℕ) :
      (∑ q ∈ marks N with label N q = i, wt N q * f q) =
        (oneFee i:ℝ) * ∑ q ∈ cell N i, f q := by
    rw [mul_sum]
    refine sum_congr rfl fun q hq ↦ ?_
    rw [wt,(mem_filter.mp hq).2]
  simp only [eq,hz,Nat.cast_zero,zero_mul,add_zero]

theorem first_bands (N : ℕ) :
    rank N 1 = ∑ i ∈ range 12, (oneFee i:ℝ) *
      ∑ q ∈ cell N i, ∑ j ∈ Icc 1 N, siftAP N (q^j) := by
  rw [first_powers,by_cells]

def high (N : ℕ) : ℝ := ∑ d ∈ Icc 1 N,
  (coeff N 2 d - coeff N 3 d + coeff N 4 d - coeff N 5 d) * siftAP N d

theorem loss_AP (N : ℕ) :
    linearLoss N = mainRate * H N - (rows N).card +
      ((∑ i ∈ range 12, (oneFee i:ℝ) *
        ∑ q ∈ cell N i, ∑ j ∈ Icc 1 N, siftAP N (q^j)) - high N) / 1000000000 := by
  rw [linearLoss,signed_expansion,← first_bands,rank_AP N 2,rank_AP N 3,rank_AP N 4,rank_AP N 5]
  simp only [high,sub_mul,add_mul,sum_sub_distrib,sum_add_distrib]
  ring

#print axioms signed_expansion
#print axioms rank_AP
#print axioms first_bands
#print axioms loss_AP

/-- The window tests only the interval, with no factorization condition. -/
def window (N : ℕ) := (primes N).filter fun p ↦
  1 < N-p ∧ 0.999999 < size N (N-p) ∧ size N (N-p) < 1

def tinyPrimes (N : ℕ) := (primes N).filter fun q ↦ size N q < 0.043

def plain (N d : ℕ) : ℝ := ((window N).filter fun p ↦ p ≡ N [MOD d]).card

theorem keep_iff (hp : p ∈ window N) :
    kept N (N-p) ↔ ∀ q ∈ tinyPrimes N, ¬q ∣ N-p := by
  obtain ⟨hp,h1,hl,hu⟩ := mem_filter.mp hp
  have pp := (mem_filter.mp hp).2
  have hm := zero_lt_one.trans h1
  constructor
  · intro hk q hq hd
    obtain ⟨hpq,hlt⟩ := mem_filter.mp hq
    exact hlt.not_ge (hk.2.2.2 q ((Nat.mem_primeFactorsList hm.ne').mpr
      ⟨(mem_filter.mp hpq).2,hd⟩))
  intro h
  refine ⟨h1,hl,hu,fun q hq ↦ le_of_not_gt fun hlt ↦ ?_⟩
  obtain ⟨pr,hd⟩ := (Nat.mem_primeFactorsList hm.ne').mp hq
  have hqn := (Nat.le_of_dvd hm hd).trans_lt (Nat.sub_lt (by omega) pp.pos)
  exact h q (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr hqn,pr⟩,hlt⟩) hd

theorem product_expand (N m : ℕ) :
    indicator (tinyPrimes N) m =
      ∑ t ∈ (tinyPrimes N).powerset, (-1:ℝ)^t.card *
        if modulus t ∣ m then (1:ℝ) else 0 := by
  let f : ℕ → ℝ := fun q ↦ if q ∣ m then -1 else 0
  have hprod : indicator (tinyPrimes N) m = ∏ q ∈ tinyPrimes N, (1 + f q) := by
    unfold indicator
    split
    · rename_i h
      exact (prod_eq_one fun q hq ↦ by simp [f,h q hq]).symm
    rename_i h
    push Not at h
    obtain ⟨q,hq,hd⟩ := h
    exact (prod_eq_zero hq (by simp [f,hd])).symm
  rw [hprod,prod_one_add]
  refine sum_congr rfl fun t ht ↦ ?_
  by_cases hd : modulus t ∣ m
  · rw [ite_eq_left hd, mul_one, ← prod_const]
    refine prod_congr rfl fun q hq ↦ ?_
    exact ite_eq_left (dvd_trans (dvd_prod_of_mem (fun i ↦ i) hq) hd)
  rw [ite_eq_right hd,mul_zero]
  by_contra h
  apply hd
  apply prod_primes_dvd m (fun q hq ↦ (mem_filter.mp (mem_filter.mp
    (mem_powerset.mp ht hq)).1).2.prime)
  intro q hq
  by_contra hnd
  exact h (prod_eq_zero hq (by simp [f,hnd]))

def rawAP (N d : ℕ) : ℝ :=
  ∑ t ∈ (tinyPrimes N).powerset, (-1:ℝ)^t.card * plain N (Nat.lcm d (modulus t))

theorem sift_raw (N d : ℕ) : siftAP N d = rawAP N d := by
  have hr : rows N = (window N).filter fun p ↦ kept N (N-p) := by
    ext p
    simp only [rows,window,mem_filter]
    exact ⟨fun h ↦ ⟨⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1⟩,h.2⟩,fun h ↦ ⟨h.1.1,h.2⟩⟩
  rw [sift_sum,hr,sum_filter]
  simp only [rawAP,plain,← sum_boole,mul_sum]
  rw [sum_comm (s:=(tinyPrimes N).powerset)]
  refine sum_congr rfl fun p hp ↦ ?_
  have hpN := (mem_range.mp (mem_filter.mp (mem_filter.mp hp).1).1).le
  simp only [Nat.modEq_iff_dvd' hpN,Nat.lcm_dvd_iff,keep_iff hp]
  by_cases hd : d ∣ N-p
  · simpa only [hd,true_and,ite_true,indicator] using product_expand N (N-p)
  simp [hd]

theorem loss_raw (N : ℕ) :
    linearLoss N = mainRate * H N - rawAP N 1 +
      ((∑ i ∈ range 12, (oneFee i:ℝ) *
        ∑ q ∈ cell N i, ∑ j ∈ Icc 1 N, rawAP N (q^j)) -
       ∑ d ∈ Icc 1 N, (coeff N 2 d - coeff N 3 d + coeff N 4 d - coeff N 5 d) *
         rawAP N d) / 1000000000 := by
  have he : siftAP N 1 = (rows N).card := by simp [sift_sum]
  simp only [loss_AP,high,← sift_raw,he]

#print axioms loss_raw

/- Rework A85N12.small_conductor, the A88N12 package, Bias79.part and
A79N16.beta_bound at the smaller separation threshold. This is essential
for marks in the first three bands. -/
section Sieve
open Charge55 A85N12 Kernel53 Ideal53 Scheme53 Ux17 Moment79
open GoldbachBelowTwo.Sieve GoldbachBelowTwo.Lower170 GoldbachBelowTwo.Lower170.Decomp
open Bias79 (bias rest)
open private Article169.A88N12.full_model from A88N12
open private Article169.T10.sqrt_log from Route54.T10
open private Article169.A85N11.Shift.injective_sum Article169.A85N11.Shift.collect from A85N11
open private Article169.A76N10.reciprocal Article169.A76N10.width from A76N10
attribute [local irreducible] Mertens52.eps Mertens52.start
variable {c : ℝ}

theorem conductor43 (hn : threshold ≤ N) {p : A80N05.Pair} {z : ℂ}
    (hc : Page81.Candidate N p z) : p.1.primeFactors ⊆ small N 0.043 := by
  obtain ⟨ha,hq⟩ := mem_filter.mp (mem_filter.mp hc.1).1
  have hL := K15.huge hn
  have hl : 0 < log N := by linarith only [hL]
  have hu : (p.1:ℝ) < exp (0.043 * log N) := by
    refine lt_of_le_of_lt hq ?_
    refine lt_of_lt_of_le ?_ (pow_div_factorial_le_exp (0.043 * log N) (by positivity) 8)
    norm_num [Nat.factorial]
    linarith only [mul_le_mul_of_nonneg_right hL (show 0 ≤ log N ^ 7 by positivity),
      show 0 < log N ^ 7 by positivity]
  intro q hq'
  obtain ⟨hp,hd,hne⟩ := Nat.mem_primeFactors.mp hq'
  have hlt : (q:ℝ) < exp (0.043 * log N) :=
    lt_of_le_of_lt (Nat.cast_le.mpr (Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hd)) hu
  have hs : log q < 0.043 * log N := (log_lt_iff_lt_exp (Nat.cast_pos.mpr hp.pos)).mpr hlt
  have hN : 0 < (N:ℝ) := Nat.cast_pos.mpr (zero_lt_one.trans (above hn))
  have hqn : q < N := Nat.cast_lt.mp ((log_lt_log_iff (Nat.cast_pos.mpr hp.pos) hN).mp
    (by linarith only [hs,hl]))
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr hqn,hp⟩,(div_lt_iff₀ hl).mpr hs,
    hp.coprime_iff_not_dvd.mp (Nat.Coprime.of_dvd_left hd (mem_filter.mp ha).2)⟩


private theorem package43 (hn : threshold ≤ N) (he : Even N) {ε : ℝ}
    (hu : ε ≤ 0.000186)
    (h0 : (¬ ∃ p z, Page81.Candidate N p z) → Bias79.error N (modulus ∅) 0 ≤ ε * H N)
    (h1 : ∀ {p z}, Page81.Candidate N p z →
       ∃ Y, |Y| ≤ T09.X N ∧ Bias79.error N p.1 Y ≤ ε * H N) :
    ∃ a : Account N, a.B ⊆ small N 0.043 ∧ Bias79.error N (modulus a.B) a.Y ≤ ε * H N := by
  have hl := mul_le_mul_of_nonneg_right hu (P13.hpos (above hn)).le
  by_cases h : ∃ p z, Page81.Candidate N p z
  · obtain ⟨p,z,hc⟩ := h
    obtain ⟨Y,hy,hb⟩ := h1 hc
    have hd := (A80N05.active_real he (mem_filter.mp (mem_filter.mp hc.1).1).1
      (mem_filter.mp hc.1).2).1
    have hq : modulus p.1.primeFactors = p.1 := Nat.prod_primeFactors_of_squarefree hd
    have hs := conductor43 hn hc
    have hlrg : 10^100 ≤ modulus p.1.primeFactors := hq.symm ▸ Page81.large hn hc
    have h20 : 10^20 ≤ modulus p.1.primeFactors := le_trans (by norm_num) hlrg
    have Hm : Bias79.Model N p.1.primeFactors Y :=
      ⟨hs.trans (U09.small_mono N (by norm_num [ordinary])),h20,hy⟩
    have hu' : Bias79.error N (modulus p.1.primeFactors) Y ≤ ε * H N := by rwa [hq]
    exact ⟨⟨_,Y,hs.trans (U09.small_mono N (by norm_num)),Or.inr ⟨Hm,hlrg⟩,hu'.trans hl⟩,hs,hu'⟩
  exact ⟨⟨∅,0,empty_subset _,Or.inl rfl,(h0 h).trans hl⟩,empty_subset _,h0 h⟩


theorem account43 (hn : threshold ≤ N) (he : Even N) :
    ∃ a : Account N, a.B ⊆ small N 0.043 ∧ Bias79.error N (modulus a.B) a.Y ≤ 1.011e-61 * H N := by
  apply package43 hn he (by norm_num)
  · intro h
    have hb := A86N02.integrated hn he (M:=Choice81.plain) (Or.inl ⟨h,rfl⟩)
    have hz : Modal79.amplitude N Choice81.plain.f = 0 := by
      simp [Modal79.amplitude,Choice81.plain]
    rw [hz] at hb
    rw [show modulus ∅ = 1 by simp [modulus]]
    exact hb.trans (mul_le_mul_of_nonneg_right (by norm_num) (P13.hpos (above hn)).le)
  intro p z hc
  obtain ⟨_,hl,hu⟩ := A81N05.real_box hn hc.1 hc.2.1 hc.2.2
  have hz : |-(p.2 N).re| ≤ 1 := by
    rw [abs_neg]
    exact (Complex.abs_re_le_norm _).trans (p.2.norm_le_one _)
  have hm : Choice81.Valid N (Choice81.adjusted N p z) := Or.inr ⟨p,z,hc,rfl⟩
  exact Article169.A88N12.full_model (β:=z.re) (σ:= -(p.2 N).re) hn he hm rfl rfl hl.le hu.le hz


variable {B : Finset ℕ} {Y : ℝ}
private theorem base43 (h : Bias79.Model N B Y) (sub : B ⊆ small N c) (hs : separated N d c) :
    rest N (modulus B) Y d = Ux17.E N d := by
  have hd : Nat.Coprime d (modulus B) :=
    Nat.coprime_prod_right_iff.mpr fun p hp ↦ hs p (sub hp)
  have hz : ¬modulus B ∣ d := by
    intro hx
    have hm := hd.gcd_eq_one
    rw [Nat.gcd_eq_right hx] at hm
    exact (by norm_num : ¬10^20 ≤ (1:ℕ)) (hm ▸ h.big)
  rw [rest,bias,ite_eq_right hz,sub_zero]

private theorem part43 (_h : Bias79.Model N B Y) (sub : B ⊆ small N c) (hs : separated N d c)
    (hq : q ∈ (modulus (small N c)).divisors) :
    bias (modulus B) Y (Nat.lcm d q) =
      (Y / d.totient) * (if B ⊆ q.primeFactors then gMul gShift q else 0) := by
  have hm : Nat.Coprime d (modulus (small N c)) := Nat.coprime_prod_right_iff.mpr hs
  have hd := (Nat.mem_divisors.mp hq).1
  have hp := is_prime N c
  have hb := fun p (hh : p ∈ B) ↦ hp p (sub hh)
  have hq' := Nat.Coprime.of_dvd_right hd hm
  have hs' := Nat.squarefree_prod_primeFactors (modulus (small N c))
  rw [show (modulus (small N c)).primeFactors = small N c from
    Nat.primeFactors_prod hp] at hs'
  have hsq := hs'.squarefree_of_dvd hd
  have hdiv : modulus B ∣ d*q ↔ B ⊆ q.primeFactors := by
    have hc : (modulus B).Coprime d :=
      (Nat.coprime_prod_right_iff.mpr (fun p h' ↦ hs p (sub h'))).symm
    constructor
    · intro a
      have he := Nat.primeFactors_mono (hc.dvd_of_dvd_mul_left a) (Nat.pos_of_mem_divisors hq).ne'
      rwa [show (modulus B).primeFactors = B from Nat.primeFactors_prod hb] at he
    · intro a
      have hx : modulus B ∣ ∏ p ∈ q.primeFactors, p := prod_dvd_prod_of_subset _ _ _ a
      rw [Nat.prod_primeFactors_of_squarefree hsq] at hx
      exact dvd_mul_of_dvd_right hx _
  simp only [hq'.lcm_eq_mul,bias,hdiv]
  split
  · rw [S09.gMul_gShift hsq,Nat.totient_mul hq',Nat.cast_mul]
    ring
  · ring


private theorem estimate43 (a : Account N) (sub : a.B ⊆ small N c) (hn : threshold ≤ N) (he : Even N) (ho : 0 < c)
    (hs : separated N d c) (up : Bool) (D : ℝ) :
    |test up N d c D (realAP N) - center up N d c D| ≤
      |A85N12.change a c up D d| + (29/10^15 * (T09.X N * Q11.density (small N c))) *
        (1 / d.totient) := by
  have hsplit : test up N d c D (realAP N) - center up N d c D =
      A85N12.change a c up D d + (a.Y / d.totient) *
        response (small N c) a.B gShift (Kernel53.coeff up N c D) := by
    rw [test_eq hs,A85N12.change,response,mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun q hq => ?_
    rcases a.spec with h|⟨h,hbig⟩
    · simp [rest,bias,h]
    rw [rest,part43 h sub hs hq]
    ring
  rw [hsplit]
  refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
  rcases a.spec with h|⟨h,hbig⟩
  · rw [h,zero_div,zero_mul,abs_zero]
    exact mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg (BL01.mass_nonneg _)
      (positive_density he c).le)) (by positivity)
  rw [abs_mul,abs_div,abs_of_nonneg (Nat.cast_nonneg d.totient : (0:ℝ) ≤ d.totient)]
  refine (mul_le_mul (div_le_div_of_nonneg_right h.amp (Nat.cast_nonneg _))
    (response_bound hn he ho sub hbig up D) (abs_nonneg _)
    (div_nonneg (BL01.mass_nonneg N) (Nat.cast_nonneg _))).trans_eq ?_
  ring


private theorem beta43 (hn : threshold ≤ N) (he : Even N)
    (hl : 0.043 ≤ c) (hc : c ≤ ordinary) (up : Bool) (d : ℝ) :
    |T04.beta up N c d| ≤ 0.00000000000001 := by
  have ho : 0 < c := lt_of_lt_of_le (by norm_num) hl
  have hL := log_pos (show (1:ℝ) < N by exact_mod_cast (show 1 < N from above hn))
  have hs := sqrt_pos_of_pos hL
  have hv : Q11.density (small N c) * log N ≤ 27 * CN N := by
    refine (BD10.density_upper hn he (le_trans (by norm_num) hl)
      (hc.trans (by norm_num [ordinary]))).trans ?_
    exact mul_le_mul_of_nonneg_right ((div_le_iff₀ ho).mpr (by linarith only [hl]))
      (by linarith only [Sector.cn N])
  have h : Q11.density (small N c) ≤ 1 / 10^16 := by
    apply le_of_mul_le_mul_right _ hL
    refine hv.trans ((mul_le_mul_of_nonneg_left (K03.cn_sqrt hn)
      (by norm_num : (0:ℝ) ≤ 27)).trans ?_)
    rw [← mul_assoc]
    conv_rhs => rw [← mul_self_sqrt hL.le, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ hs.le
    rw [one_div, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
    refine le_trans ?_ (Article169.T10.sqrt_log (by decide : 5 ≤ 14000)
      (by decide : 20*2 ≤ 10^5) hn)
    norm_num
  exact (Ux06.beta_density hn ho up d).trans
    ((mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 2.9)).trans (by norm_num))


private theorem scale43 (hn : threshold ≤ N) (he : Even N) (hl : 0.043 ≤ c) (hc : c ≤ ordinary) :
    T09.X N * Q11.density (small N c) ≤ 28*H N := by
  have ho : 0 < c := by linarith
  have hL := log_pos (show (1:ℝ) < N by exact_mod_cast (show 1 < N from above hn))
  have hv : Q11.density (small N c) * log N ≤ 27 * CN N := by
    refine (BD10.density_upper hn he (le_trans (by norm_num) hl)
      (hc.trans (by norm_num [ordinary]))).trans ?_
    exact mul_le_mul_of_nonneg_right ((div_le_iff₀ ho).mpr (by linarith only [hl]))
      (by linarith only [Sector.cn N])
  have hd := (le_div_iff₀ hL).mpr hv
  have ha := mul_le_mul (BL01.mass_le hn) hd (positive_density he c).le
    ((BL01.mass_nonneg N).trans (BL01.mass_le hn))
  refine ha.trans ?_
  rw [show 1.000001 * N / log N * (27 * CN N / log N) = (1.000001 * 27)*H N by unfold H; ring]
  exact mul_le_mul_of_nonneg_right (by norm_num) (P13.hpos (above hn)).le




#print axioms account43
#print axioms estimate43
#print axioms beta43
#print axioms scale43

/-- One budget per family, independent of the number of cells in the family. -/
def dev (up : Bool) (N d : ℕ) : ℝ :=
  |test up N d 0.043 (BL18.radius N d) (realAP N) -
    price up N d 0.043 (BL18.radius N d) (T09.X N)|

def usable (N d : ℕ) : Prop :=
  0 < d ∧ d.Coprime N ∧ separated N d 0.043 ∧ size N d + 0.043 ≤ 0.499899

theorem family_error (hn : threshold ≤ N) (he : Even N) (up : Bool) (S : Finset ℕ)
    (hf : ∀ d ∈ S, usable N d) :
    (∑ d ∈ S, dev up N d) ≤
      1.012e-61 * H N + 8.12e-13 * H N * ∑ d ∈ S, (1:ℝ)/d.totient := by
  obtain ⟨A,hsub,hA⟩ := account43 hn he
  have hh : ∀ d ∈ S, 0 < d ∧ d.Coprime N ∧ separated N d 0.043 :=
    fun d hd ↦ ⟨(hf d hd).1,(hf d hd).2.1,(hf d hd).2.2.1⟩
  have hs : ∀ d ∈ S, BL18.Fits N d 0.043 (BL18.radius N d) :=
    fun d hd ↦ BL18.fits_radius hn (hf d hd).1 (hf d hd).2.2.2
  obtain ⟨ht,hsl⟩ := Article169.A85N11.Shift.injective_sum hn 0.043 (by norm_num)
    (modulus A.B) A.Y up S (BL18.radius N) hh hs
  have hj : (∑ d ∈ S, |rest N (modulus A.B) A.Y d|) ≤ Bias79.error N (modulus A.B) A.Y :=
    sum_le_sum_of_subset_of_nonneg hsl fun _ _ _ ↦ abs_nonneg _
  let C := 29/10^15 * (T09.X N * Q11.density (small N 0.043))
  refine le_trans (Article169.A85N11.Shift.collect _ (dev up N)
    (fun d ↦ |A85N12.change A 0.043 up (BL18.radius N d) d|) _
    (fun d ↦ (1:ℝ)/d.totient) C _ ht hj ?_) ?_
  · intro d hd
    have sep := (hh d hd).2.2
    refine (abs_sub_le _ (Ux17.center up N d 0.043 (BL18.radius N d)) _).trans
      (add_le_add (estimate43 A hsub hn he (by norm_num) sep up _) ?_)
    rw [Ux17.center,T04.center,add_sub_cancel_left,abs_mul]
    have hz : rest N (modulus A.B) A.Y d = Ux17.E N d := by
      rcases A.spec with h|⟨h,_⟩
      · simp [rest,bias,h]
      exact base43 h hsub sep
    rw [hz]
    exact mul_le_mul_of_nonneg_right ((beta43 hn he le_rfl (by norm_num [ordinary]) up _).trans
      (by norm_num)) (abs_nonneg _)
  refine add_le_add ?_ (mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun _ _ ↦ by positivity))
  · linarith only [hA,P13.hpos (above hn)]
  unfold C
  linarith only [scale43 hn he (c:=0.043) le_rfl (by norm_num [ordinary])]

def live (N : ℕ) := V04.band N 0.043 0.334

theorem label_end (h : 0.334 ≤ size N q) : label N q = 12 := by

  have he : (edges.filter fun a ↦ (a:ℝ) ≤ 1000 * size N q) = (edges : List ℝ) := by
    apply List.filter_eq_self.mpr
    intro a ha
    have hb : a ≤ 334 := by
      norm_num [edges] at ha
      rcases ha with h|h|h|h|h|h|h|h|h|h|h|h <;> rw [h] <;> norm_num
    simp only [decide_eq_true_eq]
    linarith only [h,hb]
  rw [label,he]
  rfl

theorem live_usable (hq : q ∈ live N) : usable N q := by
  obtain ⟨hp,hd,hl,hu⟩ := V04.mem_band.mp hq
  have pr := (mem_filter.mp hp).2
  exact ⟨pr.pos,pr.coprime_iff_not_dvd.mpr hd,V04.coprime_small pr hl,
    by linarith only [hu]⟩

theorem cell_usable (hn : threshold ≤ N) {i : ℕ} (hi : i < 12) (hq : q ∈ cell N i) (hd : ¬q ∣ N) :
    usable N q ∧ BL18.Fits N q 0.043 (BL18.radius N q) := by
  obtain ⟨hm,he⟩ := mem_filter.mp hq
  obtain ⟨hp,hl⟩ := mem_filter.mp hm
  have hu : size N q < 0.334 := lt_of_not_ge fun h ↦ hi.ne (he.symm.trans (label_end h))
  have ha := live_usable (V04.mem_band.mpr ⟨hp,hd,hl,hu⟩)
  exact ⟨ha,BL18.fits_radius hn ha.1 ha.2.2.2⟩

theorem discrepancy (hn : threshold ≤ N) (he : Even N) :
    (∑ q ∈ live N, dev true N q) ≤ 2.44e-12 * H N := by
  have hm : (∑ q ∈ live N, (1:ℝ)/q.totient) ≤ 3 := by
    refine le_trans (le_of_eq ?_) ((Article169.A76N10.reciprocal hn
      (by norm_num : (0.01:ℝ) ≤ 0.043) (by norm_num : (0.043:ℝ) ≤ 0.334)).trans ?_)
    · refine sum_congr rfl fun q hq ↦ ?_
      have pr := (mem_filter.mp (V04.mem_band.mp hq).1).2
      rw [Nat.totient_prime pr,Nat.cast_sub pr.one_le,Nat.cast_one]
    unfold Article169.A76N10.width
    have hx := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < (0.334/0.043)/4)
    rw [Real.log_div (by norm_num) (by norm_num),show (4:ℝ) = 2^2 by norm_num,log_pow] at hx
    push_cast at hx
    linarith only [hx,Real.log_two_lt_d9]
  have h := family_error hn he true (live N) (fun _ hq ↦ live_usable hq)
  linarith only [h,mul_le_mul_of_nonneg_left hm (P13.hpos (above hn)).le,P13.hpos (above hn)]

theorem base_discrepancy (hn : threshold ≤ N) (he : Even N) :
    dev false N 1 ≤ 8.13e-13 * H N := by
  have hu : usable N 1 := by
    refine ⟨by decide,Nat.coprime_one_left _,fun _ _ ↦ Nat.coprime_one_left _,?_⟩
    norm_num [size]
  have h := family_error hn he false {1} (by simpa using hu)
  simp only [sum_singleton,Nat.totient_one,Nat.cast_one,div_one,mul_one] at h
  linarith only [h,P13.hpos (above hn)]

#print axioms family_error
#print axioms cell_usable
#print axioms discrepancy
#print axioms base_discrepancy


theorem fee_le : ∀ i ∈ range 13, oneFee i ≤ 1000000000 := by decide

theorem wt_range (N q : ℕ) : 0 ≤ wt N q ∧ wt N q ≤ 1000000000 := by
  exact ⟨Nat.cast_nonneg _,by
    have h := fee_le (label N q) (mem_range.mpr
      (lt_of_le_of_lt (min_le_left _ _) (by decide : 12 < 13)))
    unfold wt
    exact_mod_cast h⟩

theorem wt_zero (h : 0.334 ≤ size N q) : wt N q = 0 := by
  rw [wt,label_end h,show oneFee 12 = 0 by decide,Nat.cast_zero]

theorem ap_le (N d : ℕ) : siftAP N d ≤ (N:ℝ) / d := by
  have hc : ((rows N).filter fun p ↦ p ≡ N [MOD d]).card ≤ N/d := by
    rw [← Nat.card_multiples']
    apply card_le_card_of_injOn (fun p ↦ N-p)
    · intro p hp
      obtain ⟨hr,hh⟩ := mem_filter.mp hp
      have h := (row_info hr).1
      exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.sub_le N p)),
        (Nat.sub_pos_of_lt h).ne',(Nat.modEq_iff_dvd' h.le).mp hh⟩
    intro p hp q hq heq
    have := (row_info (mem_filter.mp hp).1).1
    have := (row_info (mem_filter.mp hq).1).1
    change N-p=N-q at heq
    omega
  exact (Nat.cast_le.mpr hc).trans (Nat.cast_div_le (α:=ℝ))


/-- A geometric series over the powers, then a telescoping sum over all integers. -/
theorem powers_one (hn : threshold ≤ N) (hq : q ∈ marks N) :
    (∑ j ∈ Icc 2 N, siftAP N (q^j)) ≤ (N:ℝ)/((q:ℝ)-1) - (N:ℝ)/q := by
  have hq1 : (1:ℝ) < q := by exact_mod_cast (mem_filter.mp (mem_filter.mp hq).1).2.one_lt
  have hq0 := zero_lt_one.trans hq1
  have hq2 := sub_pos.mpr hq1
  let g (j : ℕ) := -((N:ℝ)*q/((q:ℝ)^j*(q-1)))
  have he : Icc 2 N = Ico 2 (N+1) := by ext j; simp
  rw [he]
  refine le_trans (b:=∑ j ∈ Ico 2 (N+1), (g (j+1)-g j)) ?_ ?_
  · refine sum_le_sum fun j _ ↦ (ap_le N _).trans (le_of_eq ?_)
    dsimp only [g]
    rw [Nat.cast_pow,pow_succ]
    field_simp
    ring
  rw [sum_Ico_sub g (by have := above hn; omega)]
  have h : g (N+1) ≤ 0 := neg_nonpos.mpr (by positivity)
  refine (sub_le_sub h (le_refl (g 2))).trans ?_
  dsimp only [g]
  apply le_of_eq
  field_simp
  ring

theorem small_log (hn : threshold ≤ N) : 12 * log (1+log N) ≤ 0.0000001 * log N := by
  have hL := K15.huge hn
  have hp : 0 < 1+log N := by linarith only [hL]
  have h := log_le_sub_one_of_pos (show 0 < (1+log N)/10^10 by positivity)
  rw [log_div hp.ne' (by positivity),log_pow] at h
  push_cast at h
  linarith only [h,hL,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 10)]

theorem tiny_log (hn : threshold ≤ N) :
    0 < Sector.tiny N ∧ 0.999999 * log N ≤ log (Sector.tiny N) := by
  have hn0 : (0:ℝ) < N := Nat.cast_pos.mpr (zero_lt_one.trans (above hn))
  have hL := K15.huge hn
  have hp : 0 < 1+log N := by linarith only [hL]
  unfold Sector.tiny
  refine ⟨by positivity,?_⟩
  rw [log_div hn0.ne' (by positivity),log_pow]
  push_cast
  linarith only [small_log hn,hL]

theorem power_tail (hn : threshold ≤ N) :
    (∑ q ∈ marks N, ∑ j ∈ Icc 2 N, siftAP N (q^j)) ≤ H N / 10^150 := by
  let b := ⌈(1+log N)^12⌉₊
  have hL := K15.huge hn
  have hpos : 0 < log N := by linarith only [hL]
  have h1 : 0 < 1+log N := by positivity
  have hb : (1+log N)^12 ≤ (b:ℝ) := Nat.le_ceil _
  have hb0 : 0 < (b:ℝ) := lt_of_lt_of_le (by positivity) hb
  have hbq (q : ℕ) (hq : q ∈ marks N) : b < q := by
    obtain ⟨hp,hl⟩ := mem_filter.mp hq
    have hq1 : (1:ℝ) < q := by exact_mod_cast (mem_filter.mp hp).2.one_lt
    have hq0 := zero_lt_one.trans hq1
    have h : 2*(1+log N)^12 ≤ (q:ℝ) := by
      rw [← log_le_log_iff (by positivity) hq0,log_mul (by norm_num) (by positivity),log_pow]
      push_cast
      linarith only [Real.log_two_lt_d9,small_log hn,hL,(le_div_iff₀ hpos).mp hl]
    have h2 := one_le_pow₀ (show 1 ≤ 1 + log N by linarith only [hpos]) (n:=12)
    have h3 : b ≤ q-1 := Nat.ceil_le.mpr (by
      rw [Nat.cast_sub (mem_filter.mp hp).2.one_le,Nat.cast_one]
      linarith only [h,h2])
    have := (mem_filter.mp hp).2.one_lt
    omega
  have ht : marks N ⊆ Ico (b+1) (N+1) := by
    intro q hq
    exact mem_Ico.mpr ⟨hbq q hq,Nat.lt_succ_of_lt
      (mem_range.mp (mem_filter.mp (mem_filter.mp hq).1).1)⟩
  let g (j : ℕ) := -((N:ℝ)/((j:ℝ)-1))
  refine le_trans (b:=∑ j ∈ Ico (b+1) (N+1), (g (j+1) - g j)) ?_ ?_
  · refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg ht ?_)
    · refine sum_le_sum fun q hq ↦ (powers_one hn hq).trans (le_of_eq ?_)
      simp [g,sub_eq_add_neg,add_comm,add_assoc]
    intro j hj _
    have hjb : (b:ℝ) + 1 ≤ j := by exact_mod_cast (mem_Ico.mp hj).1
    simp only [g, Nat.cast_add,Nat.cast_one,add_sub_cancel_right,neg_sub_neg]
    exact sub_nonneg.mpr (div_le_div_of_nonneg_left (by positivity)
      (by linarith only [hjb,hb0]) (by linarith))
  refine le_trans ?_ (Sector.tiny_bound hn)
  by_cases hc : b+1 ≤ N+1
  · rw [sum_Ico_sub g hc]
    simp only [g,Nat.cast_add,Nat.cast_one,add_sub_cancel_right,neg_sub_neg]
    exact (sub_le_self _ (by positivity)).trans (div_le_div_of_nonneg_left
      (by positivity) (by positivity) hb)
  rw [Ico_eq_empty_of_le (le_of_not_ge hc),sum_empty]
  exact (tiny_log hn).1.le

#print axioms power_tail


/-- The actual sieve pool, before enforcing the complement window. -/
def roughPool (N : ℕ) := (pool N).filter fun p ↦ Sift.cut 0.043 N (N-p)

theorem pool_eq (N d : ℕ) :
    V04.restricted N 0.043 (fun _ ↦ 1) d =
      ∑ p ∈ roughPool N, if d ∣ N-p then (1:ℝ) else 0 := by
  rw [V04.restricted,ap,roughPool,sum_filter]
  refine sum_congr rfl fun p hp ↦ ?_
  have h := mem_range.mp (mem_filter.mp (mem_filter.mp hp).1).1
  simp only [indicator,Nat.modEq_iff_dvd' h.le,← root_iff hp]
  split_ifs <;> norm_num

theorem in_pool (hp : p ∈ rows N) (hd : ¬p ∣ N) : p ∈ roughPool N := by
  have hk := (row_info hp).2.2
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp hp).1,hk.1,hd⟩,hk.1,?_⟩
  intro q hq
  exact hk.2.2.2 q (by rwa [← Nat.toFinset_factors,List.mem_toFinset] at hq)

def exactPrice (up : Bool) (N d : ℕ) :=
  price up N d 0.043 (BL18.radius N d) (T09.X N)

private theorem dropped (hn : threshold ≤ N) (p : ℕ) (hp : p ∈ roughPool N \ rows N) :
      1 < N-p ∧ N-p ≤ ⌊Sector.tiny N⌋₊ := by
  have hl : 0 < log N := by linarith only [K15.huge hn]
  have hN : 0 < (N:ℝ) := Nat.cast_pos.mpr (zero_lt_one.trans (above hn))
  obtain ⟨hu,hout⟩ := mem_sdiff.mp hp
  obtain ⟨hpool,hm,hc⟩ := mem_filter.mp hu
  have hpr := (mem_filter.mp hpool).1
  have pp := (mem_filter.mp hpr).2
  have hmp : 0 < ((N-p:ℕ):ℝ) := Nat.cast_pos.mpr (zero_lt_one.trans hm)
  refine ⟨hm,Nat.le_floor ((log_le_log_iff hmp (tiny_log hn).1).mp
    (le_trans ?_ (tiny_log hn).2))⟩
  by_contra! hv
  apply hout
  refine mem_filter.mpr ⟨hpr,hm,(lt_div_iff₀ hl).mpr hv,(div_lt_iff₀ hl).mpr ?_,?_⟩
  · rw [one_mul]
    exact log_lt_log hmp (Nat.cast_lt.mpr (Nat.sub_lt (by omega) pp.pos))
  intro q hq
  exact hc q (by rw [← Nat.toFinset_factors,List.mem_toFinset]; exact hq)

theorem anchor (hn : threshold ≤ N) (he : Even N) :
    exactPrice false N 1 ≤ ((rows N).card:ℝ) + 8.14e-13 * H N := by
  have exc := dropped hn
  have ht : (roughPool N \ rows N).card ≤ (Icc 1 ⌊Sector.tiny N⌋₊).card := by
    apply card_le_card_of_injOn (fun p ↦ N-p)
    · intro p hp
      exact mem_Icc.mpr ⟨(exc p hp).1.le,(exc p hp).2⟩
    intro p hp q hq h
    have := (exc p hp).1
    have := (exc q hq).1
    change N-p=N-q at h
    omega
  rw [Nat.card_Icc,Nat.add_sub_cancel] at ht
  have hu : ((roughPool N).card:ℝ) ≤ (rows N).card + H N / 10^150 := by
    have hm : (roughPool N).card ≤ (rows N).card + ⌊Sector.tiny N⌋₊ := by
      have hx := card_le_card (show roughPool N ⊆ rows N ∪ (roughPool N \ rows N) from
        fun x hx ↦ by
          by_cases h : x ∈ rows N
          · exact mem_union_left _ h
          exact mem_union_right _ (mem_sdiff.mpr ⟨hx,h⟩))
      have := card_union_le (rows N) (roughPool N \ rows N)
      omega
    refine le_trans (Nat.cast_le.mpr hm) ?_
    rw [Nat.cast_add]
    exact add_le_add le_rfl ((Nat.floor_le (tiny_log hn).1.le).trans (Sector.tiny_bound hn))
  have hs := (Test53.tests hn he (by norm_num : (0:ℝ) < 0.043) 1 (BL18.radius N 1)).1
  rw [pool_eq] at hs
  simp only [one_dvd,ite_true,sum_const,nsmul_eq_mul,mul_one] at hs
  have hd := (abs_le.mp (base_discrepancy hn he)).1
  unfold exactPrice
  linarith only [hu,hs,hd,P13.hpos (above hn)]

theorem factor_card (_hn : threshold ≤ N) (hm : 0 < m) (hu : m ≤ N) :
    (m.primeFactors.card:ℝ) ≤ 2 * log N := by
  have hl : 2^m.primeFactors.card ≤ N :=
    (pow_card_le_prod m.primeFactors (fun i ↦ i) 2
      (fun _ h ↦ (Nat.prime_of_mem_primeFactors h).two_le)).trans
        ((Nat.le_of_dvd hm (Nat.prod_primeFactors_dvd m)).trans hu)
  have h : (2:ℝ)^m.primeFactors.card ≤ N := by exact_mod_cast hl
  have hv := log_le_log (by positivity) h
  rw [log_pow] at hv
  linarith only [hv,mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le
    (Nat.cast_nonneg (α:=ℝ) m.primeFactors.card),Nat.cast_nonneg (α:=ℝ) m.primeFactors.card]

def portion (N q : ℕ) := wt N q / 1000000000

theorem portion_range (N q : ℕ) : 0 ≤ portion N q ∧ portion N q ≤ 1 := by
  unfold portion
  constructor <;> linarith only [(wt_range N q).1,(wt_range N q).2]

def incident (N p q : ℕ) := if q ∣ N-p then portion N q else 0

theorem incident_nn (N p q : ℕ) : 0 ≤ incident N p q :=
  ite_nonneg (portion_range N q).1 le_rfl

def bad (N : ℕ) := (rows N).filter fun p ↦ p ∣ N

theorem bad_mass (hn : threshold ≤ N) :
    (∑ p ∈ bad N, ∑ q ∈ marks N, incident N p q) ≤ H N / 10^150 := by
  have hl : 0 < log N := by linarith only [K15.huge hn]
  have hN : 0 < N := zero_lt_one.trans (above hn)
  have sub : bad N ⊆ N.primeFactors := by
    intro p hp
    obtain ⟨hr,hd⟩ := mem_filter.mp hp
    exact Nat.mem_primeFactors.mpr ⟨(row_info hr).2.1,hd,hN.ne'⟩
  have hc : ((bad N).card:ℝ) ≤ 2 * log N :=
    (Nat.cast_le.mpr (card_le_card sub)).trans (factor_card hn hN le_rfl)
  have hb (p : ℕ) (hp : p ∈ bad N) : (∑ q ∈ marks N, incident N p q) ≤ 2 * log N := by
    have hm := Nat.sub_pos_of_lt (row_info (mem_filter.mp hp).1).1
    unfold incident
    rw [← sum_filter]
    have h : ((marks N).filter fun q ↦ q ∣ N-p) ⊆ (N-p).primeFactors := by
      intro q hq
      obtain ⟨ha,hd⟩ := mem_filter.mp hq
      exact Nat.mem_primeFactors.mpr ⟨(mem_filter.mp (mem_filter.mp ha).1).2,hd,hm.ne'⟩
    refine le_trans (sum_le_sum fun q _ ↦ (portion_range N q).2) ?_
    rw [sum_const,nsmul_eq_mul,mul_one]
    exact (Nat.cast_le.mpr (card_le_card h)).trans (factor_card hn hm (Nat.sub_le _ _))
  refine le_trans (sum_le_sum hb) ?_
  rw [sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right hc (by positivity)).trans
    (le_trans ?_ (Sector.tiny_bound hn))
  rw [← log_le_log_iff (by positivity) (tiny_log hn).1,log_mul (by positivity) (by positivity),
    log_mul (by norm_num) hl.ne']
  have hx := log_le_log hl (show log N ≤ 1 + log N by linarith)
  linarith only [hx,small_log hn,(tiny_log hn).2,Real.log_two_lt_d9,K15.huge hn]

#print axioms anchor
#print axioms bad_mass


def firstMain (N : ℕ) := ∑ q ∈ live N, portion N q * exactPrice true N q

theorem one_live (hn : threshold ≤ N) (he : Even N) (_hq : q ∈ live N) :
    (∑ p ∈ roughPool N, incident N p q) ≤
      portion N q * exactPrice true N q + dev true N q := by
  have hs := (Test53.tests hn he (by norm_num : (0:ℝ) < 0.043) q (BL18.radius N q)).2
  have ht : V04.restricted N 0.043 (fun _ ↦ 1) q ≤
      exactPrice true N q + dev true N q := by
    unfold exactPrice dev
    exact hs.trans (by linarith only [le_abs_self (test true N q 0.043 (BL18.radius N q)
      (realAP N) - price true N q 0.043 (BL18.radius N q) (T09.X N))])
  have h := mul_le_mul_of_nonneg_left ht (portion_range N q).1
  rw [pool_eq,mul_sum,mul_add] at h
  simp only [mul_ite,mul_one,mul_zero] at h
  exact h.trans (add_le_add le_rfl (mul_le_of_le_one_left (abs_nonneg _) (portion_range N q).2))

theorem pool_marks (hn : threshold ≤ N) (he : Even N) :
    (∑ p ∈ roughPool N, ∑ q ∈ marks N, incident N p q) ≤ firstMain N + 2.44e-12 * H N := by
  have hsub : live N ⊆ marks N := by
    intro q hq
    obtain ⟨hp,_,hl,_⟩ := V04.mem_band.mp hq
    exact mem_filter.mpr ⟨hp,hl⟩
  rw [sum_comm]
  refine le_trans (le_of_eq (sum_subset hsub ?_).symm) ?_
  · intro q hq hnq
    refine sum_eq_zero fun p hp ↦ ?_
    unfold incident
    split
    · rename_i hd
      obtain ⟨hpr,hl⟩ := mem_filter.mp hq
      have hnd := F11.not_dvd_of_hit (mem_filter.mp hp).1 (mem_filter.mp hpr).2 hd
      have hhi : 0.334 ≤ size N q := le_of_not_gt fun h ↦
        hnq (V04.mem_band.mpr ⟨hpr,hnd,hl,h⟩)
      rw [portion,wt_zero hhi,zero_div]
    rfl
  have h := sum_le_sum fun q hq ↦ one_live hn he (q:=q) hq
  rw [sum_add_distrib] at h
  exact h.trans (add_le_add le_rfl (discrepancy hn he))

theorem distinct_cost (hn : threshold ≤ N) (he : Even N) :
    (∑ q ∈ marks N, portion N q * siftAP N q) ≤
      firstMain N + 2.44e-12 * H N + H N / 10^150 := by
  let f (p : ℕ) := ∑ q ∈ marks N, incident N p q
  have hsub : rows N ⊆ roughPool N ∪ bad N := by
    intro p hp
    by_cases hd : p ∣ N
    · exact mem_union_right _ (mem_filter.mpr ⟨hp,hd⟩)
    exact mem_union_left _ (in_pool hp hd)
  have hf (p : ℕ) : 0 ≤ f p := sum_nonneg fun _ _ ↦ incident_nn _ _ _
  simp only [sift_sum,mul_sum,mul_ite,mul_one,mul_zero]
  rw [sum_comm]
  change (∑ p ∈ rows N, f p) ≤ _
  refine (sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ ↦ hf p)).trans ?_
  refine le_trans ?_ (add_le_add (pool_marks hn he) (bad_mass hn))
  change _ ≤ (∑ p ∈ roughPool N, f p) + ∑ p ∈ bad N, f p
  rw [← sum_union_inter]
  exact le_add_of_nonneg_right (sum_nonneg fun p _ ↦ hf p)

/-- A single upper bound on the actual first mark. All multiplicities included. -/
theorem first_upper (hn : threshold ≤ N) (he : Even N) :
    rank N 1 / 1000000000 ≤ firstMain N + 2.45e-12 * H N := by
  have heq : Icc 1 N = insert 1 (Icc 2 N) := by
    have := above hn
    ext j
    rw [mem_insert,mem_Icc,mem_Icc]
    omega
  rw [first_powers,sum_div]
  refine le_trans (b:=∑ q ∈ marks N,
    (portion N q * siftAP N q + ∑ j ∈ Icc 2 N, siftAP N (q^j))) ?_ ?_
  · refine sum_le_sum fun q _ ↦ ?_
    rw [heq,sum_insert (by simp),pow_one]
    have h : 0 ≤ ∑ j ∈ Icc 2 N, siftAP N (q^j) :=
      sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
    refine le_trans (le_of_eq ?_) (add_le_add le_rfl
      (mul_le_of_le_one_left h (portion_range N q).2))
    unfold portion
    ring
  rw [sum_add_distrib]
  linarith only [distinct_cost hn he,power_tail hn,P13.hpos (above hn)]

def linearFloor (N : ℕ) :=
  exactPrice false N 1 - firstMain N + high N / 1000000000

theorem linear_lower (hn : threshold ≤ N) (he : Even N) :
    linearFloor N - 3.27e-12 * H N ≤ linear N := by
  have h : high N = rank N 2 - rank N 3 + rank N 4 - rank N 5 := by
    simp only [high,rank_AP,sub_mul,add_mul,sum_sub_distrib,sum_add_distrib]
  rw [linearFloor,h,signed_expansion]
  linarith only [anchor hn he,first_upper hn he,P13.hpos (above hn)]

theorem loss_upper (hn : threshold ≤ N) (he : Even N) :
    linearLoss N ≤ (mainRate + 3.27e-12) * H N - linearFloor N := by
  rw [linearLoss]
  linarith only [linear_lower hn he]

#print axioms pool_marks
#print axioms first_upper
#print axioms linear_lower
#print axioms loss_upper


def active (N i : ℕ) := (live N).filter fun q ↦ label N q = i

theorem active_map (hq : q ∈ live N) : label N q ∈ range 12 := by
  have hs := (V04.mem_band.mp hq).2.2.2
  have h : (edges.filter fun a ↦ (a:ℝ) ≤ 1000 * size N q).length < 12 := by
    have he : (edges : List ℝ) = ([58,78,100,125,150,180,210,240,270,300,320] : List ℝ) ++
        [334] := by norm_num [edges]
    rw [he,List.filter_append]
    have hx : ¬(334:ℝ) ≤ 1000 * size N q := by linarith only [hs]
    have ez : ([334] : List ℝ).filter (fun a ↦ a ≤ 1000 * size N q) = [] := by simp [hx]
    rw [ez,List.append_nil]
    exact lt_of_le_of_lt (List.length_filter_le _ _) (by decide : 11 < 12)
  exact mem_range.mpr (lt_of_le_of_lt (min_le_right _ _) h)

theorem firstMain_bands (N : ℕ) :
    firstMain N = ∑ i ∈ range 12, ((oneFee i:ℝ)/1000000000) *
      ∑ q ∈ active N i, exactPrice true N q := by
  rw [firstMain,← sum_fiberwise_of_maps_to (g:=label N)
    (t:=range 12) (fun _ h ↦ active_map h)]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [mul_sum]
  refine sum_congr rfl fun q hq ↦ ?_
  rw [portion,wt,(mem_filter.mp hq).2]

theorem band_errors (hn : threshold ≤ N) (he : Even N) :
    (∑ i ∈ range 12, ∑ q ∈ active N i, dev true N q) ≤ 2.44e-12 * H N := by
  unfold active
  rw [sum_fiberwise_of_maps_to (fun _ h ↦ active_map h)]
  exact discrepancy hn he

#print axioms firstMain_bands
#print axioms band_errors


def edge (i : ℕ) := (43 :: edges).getD i 1000
def index (n : ℕ) := min 12 (edges.filter fun (a : ℕ) ↦ a ≤ n).length

theorem edge_check : ∀ i ∈ range 12,
    43 ≤ edge i ∧ edge i < edge (i+1) ∧ edge (i+1) ≤ 334 ∧
    index (edge i) = i ∧ index (edge (i+1)-1) = i ∧ index (edge (i+1)) = i+1 ∧
    (i = 0 ∨ index (edge i - 1) < i) := by decide +kernel

theorem index_mono : Monotone index := by
  intro a b hab
  apply min_le_min_left
  suffices h : ∀ s : List ℕ, (s.filter fun (x : ℕ) ↦ x ≤ a).length ≤
      (s.filter fun (x : ℕ) ↦ x ≤ b).length from h edges
  intro s
  induction s with
  | nil => exact le_rfl
  | cons x l ih =>
    by_cases hx : x ≤ a
    · simp [hx,hx.trans hab,ih]
    by_cases hy : x ≤ b
    · simp [hx,hy]; omega
    simp [hx,hy,ih]

theorem label_index (hx : 0 ≤ 1000 * size N q) :
    label N q = index ⌊1000 * size N q⌋₊ := by
  have eq (s : List ℕ) :
      ((s : List ℝ).filter fun x ↦ x ≤ 1000 * size N q).length =
      (s.filter fun (x : ℕ) ↦ x ≤ ⌊1000 * size N q⌋₊).length := by
    induction s with
    | nil => rfl
    | cons a l ih =>
      change (((a:ℝ) :: (l : List ℝ)).filter _).length = _
      by_cases ha : (a:ℝ) ≤ 1000 * size N q
      · simpa [ha,Nat.le_floor_iff hx] using ih
      simpa [ha,Nat.le_floor_iff hx] using ih
  exact congrArg (min 12) (eq edges)

theorem index_interval {i n : ℕ} (hi : i ∈ range 12) (hn : 43 ≤ n) :
    index n = i ↔ edge i ≤ n ∧ n < edge (i+1) := by
  obtain ⟨_,_,_,h1,h2,h3,h4⟩ := edge_check i hi
  constructor
  · intro h
    constructor
    · rcases h4 with rfl|h4
      · exact hn
      by_contra! hl
      have := index_mono (show n ≤ edge i - 1 by omega)
      omega
    by_contra! hu
    have := index_mono hu
    omega
  rintro ⟨hl,hu⟩
  exact le_antisymm ((index_mono (show n ≤ edge (i+1)-1 by omega)).trans_eq h2)
    (h1 ▸ index_mono hl)

#print axioms label_index
#print axioms index_interval


theorem active_eq_band (N : ℕ) {i : ℕ} (hi : i ∈ range 12) :
    active N i = V04.band N ((edge i:ℝ)/1000) ((edge (i+1):ℝ)/1000) := by
  obtain ⟨hl,_,hu,_⟩ := edge_check i hi
  have ha : (43:ℝ) ≤ edge i := by exact_mod_cast hl
  have hb : (edge (i+1):ℝ) ≤ 334 := by exact_mod_cast hu
  ext q
  have eq (hx : 0.043 ≤ size N q) : label N q = i ↔
      (edge i:ℝ)/1000 ≤ size N q ∧ size N q < (edge (i+1):ℝ)/1000 := by
    have hz : 0 ≤ 1000 * size N q := by linarith only [hx]
    have h43 : 43 ≤ ⌊1000 * size N q⌋₊ := Nat.le_floor (by push_cast; linarith only [hx])
    rw [label_index hz,index_interval hi h43,← not_le (a:=edge (i+1)),
      Nat.le_floor_iff hz,Nat.le_floor_iff hz,not_le]
    constructor <;> rintro ⟨h1,h2⟩ <;> constructor <;> linarith only [h1,h2]
  rw [active,mem_filter,live,V04.mem_band,V04.mem_band]
  constructor
  · rintro ⟨⟨hp,hd,hlo,_⟩,he⟩
    exact ⟨hp,hd,(eq hlo).mp he⟩
  rintro ⟨hp,hd,hlo,hhi⟩
  have h := show 0.043 ≤ size N q by linarith only [hlo,ha]
  exact ⟨⟨hp,hd,h,by linarith only [hhi,hb]⟩,(eq h).mpr ⟨hlo,hhi⟩⟩

def segmentAP (N i : ℕ) := V04.band N ((edge i:ℝ)/1000) ((edge (i+1):ℝ)/1000)

theorem all_bands (hn : threshold ≤ N) (he : Even N) :
    (∀ i ∈ range 12, ∀ q ∈ segmentAP N i,
      usable N q ∧ BL18.Fits N q 0.043 (BL18.radius N q)) ∧
    (∑ i ∈ range 12, ∑ q ∈ segmentAP N i, dev true N q) ≤ 2.44e-12 * H N ∧
    rank N 1 / 1000000000 ≤
      (∑ i ∈ range 12, ((oneFee i:ℝ)/1000000000) *
        ∑ q ∈ segmentAP N i, exactPrice true N q) + 2.45e-12 * H N := by
  constructor
  · intro i hi q hq
    rw [segmentAP,← active_eq_band N hi] at hq
    have hu := live_usable (mem_filter.mp hq).1
    exact ⟨hu,BL18.fits_radius hn hu.1 hu.2.2.2⟩
  constructor
  · refine le_trans (le_of_eq ?_) (band_errors hn he)
    refine sum_congr rfl fun i hi ↦ ?_
    rw [segmentAP,active_eq_band N hi]
  refine (first_upper hn he).trans (le_of_eq ?_)
  rw [firstMain_bands]
  congr 1
  refine sum_congr rfl fun i hi ↦ ?_
  rw [segmentAP,active_eq_band N hi]

#print axioms all_bands


/-- Loss incurred on replacing the original window by the standard pool.
The estimate is per modulus and retains the reciprocal modulus. -/
theorem window_change (hn : threshold ≤ N) (hd : usable N d) :
    |siftAP N d - V04.restricted N 0.043 (fun _ ↦ 1) d| ≤ H N / 10^150 / d := by
  let X := (rows N).filter fun p ↦ d ∣ N-p
  let Y := (roughPool N).filter fun p ↦ d ∣ N-p
  have hN : 0 < N := zero_lt_one.trans (above hn)
  have hd0 : (0:ℝ) < d := Nat.cast_pos.mpr hd.1
  have hl : 0 < log N := by linarith only [K15.huge hn]
  have hs : (2 * log N) * d ≤ Sector.tiny N := by
    rw [← log_le_log_iff (by positivity) (tiny_log hn).1,
      log_mul (by positivity) hd0.ne',log_mul (by norm_num) hl.ne']
    have h1 := log_le_log hl (show log N ≤ 1 + log N by linarith)
    have h2 : size N d ≤ 0.46 := by linarith only [hd.2.2.2]
    linarith only [h1,(div_le_iff₀ hl).mp h2,Real.log_two_lt_d9,K15.huge hn,
      (tiny_log hn).2,small_log hn]
  have hXY : X ⊆ Y ∪ N.primeFactors := by
    intro p hp
    obtain ⟨hr,hm⟩ := mem_filter.mp hp
    by_cases h : p ∣ N
    · exact mem_union_right _ (Nat.mem_primeFactors.mpr ⟨(row_info hr).2.1,h,hN.ne'⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨in_pool hr h,hm⟩)
  have hYX : Y ⊆ X ∪ (Y \ X) := by
    intro p hp
    by_cases h : p ∈ X
    · exact mem_union_left _ h
    exact mem_union_right _ (mem_sdiff.mpr ⟨hp,h⟩)
  have sub (p : ℕ) (hp : p ∈ Y \ X) : p ∈ roughPool N \ rows N := by
    obtain ⟨hy,hx⟩ := mem_sdiff.mp hp
    obtain ⟨hr,hm⟩ := mem_filter.mp hy
    exact mem_sdiff.mpr ⟨hr,fun h ↦ hx (mem_filter.mpr ⟨h,hm⟩)⟩
  have hc : (Y \ X).card ≤ ⌊Sector.tiny N⌋₊ / d := by
    rw [← Nat.card_multiples']
    apply card_le_card_of_injOn (fun p ↦ N-p)
    · intro p hp
      obtain ⟨ha,hb⟩ := dropped hn p (sub p hp)
      exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hb),
        (zero_lt_one.trans ha).ne',(mem_filter.mp (mem_sdiff.mp hp).1).2⟩
    intro p hp q hq h
    have := (dropped hn p (sub p hp)).1
    have := (dropped hn q (sub q hq)).1
    change N-p=N-q at h
    omega
  rw [sift_sum,pool_eq,sum_boole,sum_boole]
  change |(X.card:ℝ) - Y.card| ≤ _
  rw [abs_le]
  have ha := Nat.cast_le (α:=ℝ) |>.mpr
    ((card_le_card hXY).trans (card_union_le _ _))
  have hb := Nat.cast_le (α:=ℝ) |>.mpr
    ((card_le_card hYX).trans (card_union_le _ _))
  rw [Nat.cast_add] at ha hb
  have hv : ((Y \ X).card:ℝ) ≤ H N / 10^150 / d :=
    (Nat.cast_le.mpr hc).trans (Nat.cast_div_le.trans (div_le_div_of_nonneg_right
      ((Nat.floor_le (tiny_log hn).1.le).trans (Sector.tiny_bound hn)) hd0.le))
  have hw := (factor_card hn hN le_rfl).trans ((le_div_iff₀ hd0).mpr
    (hs.trans (Sector.tiny_bound hn)))
  constructor <;> linarith only [ha,hb,hv,hw]

/-- Per-modulus upper or lower deficit in the actual AP, with no free choice
of an error term. -/
def shortfall (up : Bool) (N d : ℕ) :=
  max 0 (if up then siftAP N d - exactPrice true N d else exactPrice false N d - siftAP N d)

theorem actual_family (hn : threshold ≤ N) (he : Even N) (up : Bool) (S : Finset ℕ)
    (hf : ∀ d ∈ S, usable N d) :
    (∑ d ∈ S, shortfall up N d) ≤
      1.012e-61 * H N + 8.121e-13 * H N * ∑ d ∈ S, (1:ℝ)/d.totient := by
  have hp := P13.hpos (above hn)
  have hpt (d : ℕ) (hd : d ∈ S) : shortfall up N d ≤
      dev up N d + H N / 10^150 * (1 / d.totient) := by
    have ht := Test53.tests hn he (by norm_num : (0:ℝ) < 0.043) d (BL18.radius N d)
    have hc := abs_le.mp (window_change hn (hf d hd))
    have hu : H N / 10^150 / d ≤ H N / 10^150 * (1 / d.totient) := by
      rw [← mul_div_assoc,mul_one]
      exact div_le_div_of_nonneg_left (by positivity) (Nat.cast_pos.mpr
        (Nat.totient_pos.mpr (hf d hd).1)) (Nat.cast_le.mpr (Nat.totient_le d))
    apply max_le (add_nonneg (abs_nonneg _) (by positivity))
    cases up
    · simp only [Bool.false_eq_true,ite_false,exactPrice,dev]
      linarith only [hc.1,hu,ht.1,neg_le_abs (test false N d 0.043 (BL18.radius N d)
        (realAP N) - price false N d 0.043 (BL18.radius N d) (T09.X N))]
    · simp only [ite_true,exactPrice,dev]
      linarith only [hc.2,hu,ht.2,le_abs_self (test true N d 0.043 (BL18.radius N d)
        (realAP N) - price true N d 0.043 (BL18.radius N d) (T09.X N))]
  have h := sum_le_sum hpt
  rw [sum_add_distrib,← mul_sum] at h
  have hu : 0 ≤ H N * ∑ d ∈ S, (1:ℝ)/d.totient :=
    mul_nonneg hp.le (sum_nonneg fun _ _ ↦ by positivity)
  linarith only [h,hu,family_error hn he up S hf]

#print axioms window_change
#print axioms actual_family


/-- Mixed signs use disjoint families. The reciprocal mass is charged only once. -/
def oriented (N d : ℕ) (w : ℝ) :=
  if 0 ≤ w then exactPrice false N d else exactPrice true N d

theorem signed_family (hn : threshold ≤ N) (he : Even N) (S : Finset ℕ) (w : ℕ → ℝ)
    (hf : ∀ d ∈ S, usable N d) (hw : ∀ d ∈ S, |w d| ≤ 1) :
    (∑ d ∈ S, w d * oriented N d (w d)) - (∑ d ∈ S, w d * siftAP N d) ≤
      2.024e-61 * H N + 8.121e-13 * H N * ∑ d ∈ S, (1:ℝ)/d.totient := by
  let P (d : ℕ) := 0 ≤ w d
  let f (d : ℕ) := w d * oriented N d (w d) - w d * siftAP N d
  have hp : (∑ d ∈ S with P d, f d) ≤ ∑ d ∈ S with P d, shortfall false N d := by
    refine sum_le_sum fun d hd ↦ ?_
    obtain ⟨hs,hd⟩ := mem_filter.mp hd
    have h : 0 ≤ w d := hd
    rw [show f d = w d * (exactPrice false N d - siftAP N d) by
      rw [mul_sub]; simp only [f,oriented,ite_eq_left h]]
    simp only [shortfall,Bool.false_eq_true,ite_false]
    exact (mul_le_mul_of_nonneg_left (le_max_right _ _) h).trans
      (mul_le_of_le_one_left (le_max_left _ _) (abs_le.mp (hw d hs)).2)
  have hm : (∑ d ∈ S with ¬P d, f d) ≤ ∑ d ∈ S with ¬P d, shortfall true N d := by
    refine sum_le_sum fun d hd ↦ ?_
    obtain ⟨hs,hd⟩ := mem_filter.mp hd
    have h : ¬0 ≤ w d := hd
    rw [show f d = -w d * (siftAP N d - exactPrice true N d) by
      simp only [f,oriented,ite_eq_right h]; ring]
    simp only [shortfall,ite_true]
    exact (mul_le_mul_of_nonneg_left (le_max_right _ _) (neg_nonneg.mpr (le_of_not_ge h))).trans
      (mul_le_of_le_one_left (le_max_left _ _) (neg_le.mp (abs_le.mp (hw d hs)).1))
  have hu := hp.trans (actual_family hn he false _ (fun d hd ↦ hf d (mem_filter.mp hd).1))
  have hv := hm.trans (actual_family hn he true _ (fun d hd ↦ hf d (mem_filter.mp hd).1))
  rw [← sum_sub_distrib]
  change (∑ d ∈ S, f d) ≤ _
  rw [← sum_filter_add_sum_filter_not S P f,
    ← sum_filter_add_sum_filter_not S P (fun d ↦ (1:ℝ)/d.totient)]
  linarith only [hu,hv]

#print axioms signed_family

end Sieve
end Article169.A90N02
