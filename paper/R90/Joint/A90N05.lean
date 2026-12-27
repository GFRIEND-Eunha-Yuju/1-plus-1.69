import Fine89

/-! R90.05. The primitive conductor expansion at Q = floor(N^0.499999).
The small-prime tag is taken at the new sieve exponent 0.166666.
The pair region, Page exceptional set and analytic estimates stay at N.
The local identities adapt Primitive88, Tag88 and Shift89 to B89N05.
The requested bound is triples. The improved outer integral gives
triples_integral, chen, explicit_count and one_plus_1p91454740837250.
The article parameter b170 is only covered by the necessary condition obstruction. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 6000000
open scoped Classical
namespace Article169.A90N05
open Finset Real Wider51 LeanLab.PNTPort BV
open A80N05 (Pair atMod low)
open Product85 (w U)
open Product86 (exceptionSet)
open A88N05 (PrimeBand region onAP proj twist outputs)
open B89N05 (Q moduli weight cutPrimes payment z)
open Switch88 (atom test tau)
variable {N n q r u : ℕ} {S B : Finset ℕ}

def window (N : ℕ) := (Icc 1 (Q N)).filter fun q => q.Coprime N

def total (N n q : ℕ) : ℝ := 1 + ∑ p ∈ atMod (Q N) q, atom N n p

theorem unit_total (hn : n ≤ N) (hq : q ∈ window N) (hc : n.Coprime q) :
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

theorem erase_exact (hn : n ≤ N) (hq : r*u ∈ window N)
    (hs : Squarefree (r*u)) (hr : r.Prime) (hd : r ∣ n) (hu : n.Coprime u) :
    total N n (r*u) / ((r*u).totient:ℝ) - test N n (r*u) =
      test N n u / ((r:ℝ)-1) := by
  obtain ⟨hq,ha⟩ := mem_filter.mp hq
  obtain ⟨hl,hb⟩ := mem_Icc.mp hq
  have hup : 0 < u := Nat.pos_of_mul_pos_left hl
  have huq : u ∈ window N := mem_filter.mpr ⟨mem_Icc.mpr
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

theorem unit_zero (hn : n ≤ N) (hq : q ∈ window N) (hc : n.Coprime q) :
    defect N n q = 0 := by
  have hp : 0 < (q.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr
    (mem_Icc.mp (mem_filter.mp hq).1).1)
  rw [defect,unit_total hn hq hc,mul_div_cancel_right₀ _ hp.ne',sub_self]

theorem drop_bound (hn : threshold ≤ N) (hle : n ≤ N)
    (ht : ∀ p ∈ cutPrimes N, p ∣ n → p = r ∧ log N ^ 6 ≤ (p:ℝ)-1)
    (hw : weight N q ≠ 0) (hc : ¬ n.Coprime q) :
    r ∣ q ∧ N ≠ n ∧ |defect N n q| ≤ test N n (q/r) / log N ^ 6 := by
  obtain ⟨hm,hs,hp,_⟩ := B89N05.support hn hw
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
      refine (mul_le_of_le_one_left (abs_nonneg _) (B89N05.unit N q)).trans (h.trans_eq ?_)
      have hpos : N-n ≠ 0 := by omega
      simp [test,hr,Nat.mem_divisors,hpos]
    _ ≤ _ := by
      rw [← sum_div,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hc) hlt

theorem product_tag (hn : threshold ≤ N) (hb : PrimeBand B N) (hs : Admissible S N)
    (hcut : ∀ t ∈ B, 0.166666 * log N ≤ log t)
    {x : ℕ × ℕ} (hx : x ∈ region S B N) : Tagged N (x.1*x.2) := by
  obtain ⟨hm,hq⟩ := mem_product.mp (mem_filter.mp hx).1
  obtain ⟨r,hr⟩ := hs.tag x.1 hm
  refine ⟨r,fun p hp hd => hr p hp ?_⟩
  have hpr : p.Prime := Sift.is_prime N _ p hp
  rcases hpr.dvd_mul.mp hd with h|h
  · exact h
  obtain ⟨hq',_,_⟩ := hb.point x.2 hq
  have e := (Nat.prime_dvd_prime_iff_eq hpr hq').mp h
  subst p
  have hl := (mem_filter.mp hp).2.1
  have hl0 : 0 < log N := by linarith only [Grid80.tall hn]
  exact ((div_lt_iff₀ hl0).mp hl).not_ge (hcut x.2 hq) |>.elim

#print axioms erase_exact
#print axioms single_cost
#print axioms product_tag

section Average
variable (S B : Finset ℕ)
def full (N q : ℕ) := ((region S B N).card + ∑ p ∈ atMod (Q N) q, proj S B N p) / (q.totient:ℝ)

theorem full_eq (N q : ℕ) :
    full S B N q = ∑ x ∈ region S B N, total N (x.1*x.2) q / (q.totient:ℝ) := by
  simp_rw [full,Shift89.atom_eq,total]
  rw [sum_comm (s:=atMod (Q N) q),← sum_div,sum_add_distrib,sum_const,nsmul_eq_mul,mul_one]

/-- The tag can vary over the actual region. Neither coordinate is singled out. -/
def TaggedRegion (N : ℕ) : Prop :=
  ∀ x ∈ region S B N, Tagged N (x.1*x.2)

/-- An absolute error before combining the signed weights. -/
theorem absolute_defect (hn : threshold ≤ N) (hb : PrimeBand B N)
    (hr : S ⊆ Ioc (w N) N) (ht : TaggedRegion S B N) :
    ∑ q ∈ moduli N, |weight N q| * |full S B N q - ((onAP S B N q).card:ℝ)| ≤
      H N / 10^130 := by
  simp_rw [Shift89.test_eq,full_eq,← sum_sub_distrib,← abs_mul,mul_sum]
  refine (sum_le_sum (s:=moduli N) (fun q _ ↦ abs_sum_le_sum_abs _ _)).trans ?_
  rw [sum_comm]
  exact (sum_le_sum (fun x hx ↦ single_cost hn (mem_filter.mp hx).2 (ht x hx))).trans
    (Shift89.moment_cost hb hn hr)

theorem unit_loss (hn : threshold ≤ N) (hb : PrimeBand B N) (hs : Admissible S N)
    (hcut : ∀ t ∈ B, 0.166666 * log N ≤ log t) :
    (∑ q ∈ moduli N, weight N q * ((onAP S B N q).card:ℝ)) -
      (∑ q ∈ moduli N, weight N q * full S B N q) ≤ H N / 10^130 := by
  rw [← sum_sub_distrib]
  refine le_trans ?_ (absolute_defect S B hn hb hs.range (fun _ hx ↦ product_tag hn hb hs hcut hx))
  refine sum_le_sum fun q _ ↦ ?_
  rw [← mul_sub,← abs_mul,← neg_sub, mul_neg]
  exact neg_le_abs _

#print axioms absolute_defect
#print axioms unit_loss

open B89N05 (conductors low_eq weights mass_bound)
open B89N05.Flex (high ordinary_cost collect exceptional_cost dominates prime_eq)
open private Article169.A86N20.log_large from A86N20
open private Article169.B89N05.Flex.small_pairs from B89N05
open C86N05 (rem)
open GoldbachBelowTwo.Sieve GoldbachBelowTwo.Sieve.Linear
  GoldbachBelowTwo.Lower170 GoldbachBelowTwo.Lower170.Wire

/-- Estimate the uncut projection first, without assuming any coprimality of the inputs. -/
theorem discrepancy (hn : threshold ≤ N) (hq : q ∈ moduli N) :
    |full S B N q - A88N05.corrected S B N (exceptionSet N) q| ≤
      (q.totient:ℝ)⁻¹ * ∑ p ∈ atMod (Q N) q, B89N05.Flex.fee S B N p := by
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
  · simpa [B89N05.Flex.fee,A88N05.ordinary,h] using he
  by_cases ht : p ∈ exceptionSet N
  · simp [B89N05.Flex.fee,A88N05.ordinary,h,ht]
  simpa [B89N05.Flex.fee,A88N05.ordinary,h,ht] using he

theorem distribution (hn : threshold ≤ N) (hb : PrimeBand B N) (hr : S ⊆ Ioc (w N) N) (he : Even N) :
    ∑ q ∈ moduli N, |weight N q| * |full S B N q - A88N05.corrected S B N (exceptionSet N) q| ≤ H N / 10^241 := by
  have hf : ∀ p, 0 ≤ B89N05.Flex.fee S B N p := by
    intro p
    exact add_nonneg (by split <;> positivity) (A88N05.ordinary_nn S B _ _ _)
  have hL := Article169.A86N20.log_large hn
  have hl : 0 < log N := by linarith only [hL]
  refine (sum_le_sum (g:=fun q : ℕ => (q.totient:ℝ)⁻¹ * ∑ p ∈ atMod (Q N) q, B89N05.Flex.fee S B N p) ?_).trans
    ((weights hn he _ hf).trans (le_trans ?_ (A86N20.error_H hn)))
  · intro q hq
    by_cases hw : weight N q = 0
    · rw [hw,abs_zero,zero_mul]
      exact mul_nonneg (by positivity) (sum_nonneg fun _ _ => hf _)
    exact (mul_le_of_le_one_left (abs_nonneg _) (B89N05.unit N q)).trans (discrepancy S B hn hq)
  simp only [B89N05.Flex.fee,add_div,sum_add_distrib]
  refine (mul_le_mul_of_nonneg_left (add_le_add (high S B hn hb hr) (ordinary_cost S B hn hb hr he)) hl.le).trans ?_
  unfold U
  field_simp
  linarith only [mul_le_mul_of_nonneg_right hL (Nat.cast_nonneg (α:=ℝ) N),
    Nat.cast_nonneg (α:=ℝ) N]

/-- The full error in absolute value, with the two sources kept separate. -/
theorem absolute_error (hn : threshold ≤ N) (hb : PrimeBand B N) (he : Even N)
    (hr : S ⊆ Ioc (w N) N) (ht : TaggedRegion S B N) :
    ∑ q ∈ moduli N, |weight N q| *
        |((onAP S B N q).card:ℝ) - A88N05.corrected S B N (exceptionSet N) q| ≤
      H N / 10^130 + H N / 10^241 := by
  refine le_trans ?_ (add_le_add (absolute_defect S B hn hb hr ht) (distribution S B hn hb hr he))
  rw [← sum_add_distrib]
  refine sum_le_sum fun q _ ↦ ?_
  rw [← mul_add, abs_sub_comm (full S B N q) ((onAP S B N q).card:ℝ)]
  exact mul_le_mul_of_nonneg_left (abs_sub_le _ _ _) (abs_nonneg _)

#print axioms absolute_error

/-- The total error includes the one-prime defect and the analytic distribution error. -/
theorem weighted_loss (hn : threshold ≤ N) (hb : PrimeBand B N) (he : Even N)
    (hr : S ⊆ Ioc (w N) N) (ht : TaggedRegion S B N) :
    (∑ q ∈ moduli N, weight N q * ((onAP S B N q).card:ℝ)) -
      (∑ q ∈ moduli N, weight N q * A88N05.corrected S B N (exceptionSet N) q) ≤
        H N / 10^125 := by
  rw [← sum_sub_distrib]
  have h := absolute_error S B hn hb he hr ht
  refine le_trans ?_ (h.trans (by linarith only [P13.hpos (above hn)]))
  refine sum_le_sum fun q _ ↦ ?_
  rw [← mul_sub, ← abs_mul]
  exact le_abs_self _

theorem switched (hn : threshold ≤ N) (he : Even N) (hb : PrimeBand B N)
    (hr : S ⊆ Ioc (w N) N) (ht : TaggedRegion S B N) :
    (∑ p ∈ region S B N, payment N (weight N) p) ≤
      ((8.000033195 + 8.000033195 * (1/10^40)) * CN N / log N) * (region S B N).card +
      H N / 10^125 := by
  have h := sub_le_iff_le_add'.mp (weighted_loss S B hn hb he hr ht)
  rw [collect] at h
  unfold payment
  rw [sum_comm]
  refine le_trans (le_of_eq ?_) (h.trans (add_le_add ?_ le_rfl))
  · refine sum_congr rfl fun q _ ↦ ?_
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
    rfl
  rw [add_mul,add_div,add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_right (mass_bound hn he) (Nat.cast_nonneg _))
    (exceptional_cost S B hn he)

#print axioms distribution
#print axioms switched

/-- Each product may contain one distinct sieve prime with arbitrary
multiplicity. This counts surviving pairs before identifying equal outputs. -/
theorem switch_pairs_of_products (hn : threshold ≤ N) (he : Even N) (hb : PrimeBand B N)
    (hr : S ⊆ Ioc (w N) N) (ht : TaggedRegion S B N) :
    ((A88N05.survivors S B N).card:ℝ) ≤
      ((8.000033195 + 8.000033195 * (1/10^40)) * CN N / log N) * (A88N05.region S B N).card + H N / 10^99 := by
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

  linarith only [Article169.B89N05.Flex.small_pairs S B hn hr hb,hg,
    switched S B hn he hb hr ht,P13.hpos (above hn)]

#print axioms switch_pairs_of_products

theorem switch_pairs_sharp (hn : threshold ≤ N) (he : Even N) (hb : PrimeBand B N)
    (hs : Admissible S N) (hcut : ∀ t ∈ B, 0.166666 * log N ≤ log t) :
    ((A88N05.survivors S B N).card:ℝ) ≤
      ((8.000033195 + 8.000033195 * (1/10^40)) * CN N / log N) * (A88N05.region S B N).card + H N / 10^99 := by
  exact switch_pairs_of_products S B hn he hb hs.range (fun _ hx ↦ product_tag hn hb hs hcut hx)

theorem switch_pairs (hn : threshold ≤ N) (he : Even N) (hb : PrimeBand B N)
    (hs : Admissible S N) (hcut : ∀ t ∈ B, 0.166666 * log N ≤ log t) :
    ((A88N05.survivors S B N).card:ℝ) ≤
      (8.000033196 * CN N / log N) * (region S B N).card + H N / 10^99 := by
  have hc : 0 ≤ CN N := by linarith only [Sector.cn N]
  refine (switch_pairs_sharp S B hn he hb hs hcut).trans (add_le_add ?_ le_rfl)
  exact mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) hc)
      (log_natCast_nonneg N)) (Nat.cast_nonneg _)

theorem outputs_le_pairs (N : ℕ) :
    (outputs S B N).card ≤ (A88N05.survivors S B N).card := by
  refine le_trans (card_le_card ?_) (card_image_le (f := rem N))
  intro p hp
  obtain ⟨hp,hp'⟩ := mem_filter.mp hp
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
  exact mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,hp'⟩,rfl⟩

theorem switch_count (hn : threshold ≤ N) (he : Even N) (hb : PrimeBand B N)
    (hs : Admissible S N) (hcut : ∀ t ∈ B, 0.166666 * log N ≤ log t) :
    ((outputs S B N).card:ℝ) ≤
      (8.000033196 * CN N / log N) * (region S B N).card + H N / 10^99 :=
  (Nat.cast_le.mpr (outputs_le_pairs S B N)).trans (switch_pairs S B hn he hb hs hcut)

#print axioms switch_pairs_sharp
#print axioms switch_count
end Average

section Triple
open V04 (size)
open Shift89 (third third_band side_large)

/-- The old tag only covered sizes below 0.166633. At 0.166666 the second
factor still lies strictly above the support, including the endpoint 1/3. -/
theorem side_tag (hn : threshold ≤ N) {s : ℕ} (pr : r.Prime) (ps : s.Prime)
    (hr : 0.087 ≤ size N r) (hs : 1/3 ≤ size N s) : Tagged N (r*s) := by
  refine ⟨r,fun p hp hd => ?_⟩
  have pp := Sift.is_prime N _ p hp
  rcases pp.dvd_mul.mp hd with h|h
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq pp pr).mp h
    exact ⟨rfl,side_large hn pr hr⟩
  have ht : size N p < 0.166666 := (mem_filter.mp hp).2.1
  rw [(Nat.prime_dvd_prime_iff_eq pp ps).mp h] at ht
  linarith only [ht,hs]

/-- The entire ordered domain is admissible at the larger cutoff. -/
theorem admissible (hn : threshold ≤ N) : Admissible (C89N04.S N) N := by
  have h : ∀ m ∈ C89N04.S N, m ∈ Ioc (w N) N ∧ Tagged N m := by
    intro m hm
    obtain ⟨r,s,hr,hs,ha,_,hc,_,hN,rfl⟩ := C89N04.mem_S.mp hm
    have pr := (mem_filter.mp hr).2
    have ps := (mem_filter.mp hs).2
    have hl : 0 < log N := by linarith only [Grid80.tall hn]
    have hw := (B89N05.Flex.eligible hn ps
      ((le_div_iff₀ hl).mp (show 0.166666 ≤ size N s by linarith only [hc]))).1
    exact ⟨mem_Ioc.mpr ⟨hw.trans_le (Nat.le_mul_of_pos_left _ pr.pos),hN⟩,
      side_tag hn pr ps (by linarith only [ha]) hc⟩
  exact ⟨fun _ hm ↦ (h _ hm).1,fun _ hm ↦ (h _ hm).2⟩

theorem third_cut (hn : threshold ≤ N) :
    ∀ t ∈ third N, 0.166666 * log N ≤ log t := by
  intro t ht
  have hN := zero_lt_one.trans (show (1:ℝ) < N by exact_mod_cast (above hn))
  have h := log_lt_log (rpow_pos_of_pos hN _) (mem_filter.mp ht).2.2
  rw [log_rpow hN] at h
  exact (mul_le_mul_of_nonneg_right (by norm_num) (log_natCast_nonneg N)).trans h.le

theorem embedded (hn : threshold ≤ N) :
    C89N03.T N ⊆ outputs (C89N04.S N) (third N) N := by
  have hsub : Shift89.restrict (C89N04.S N) N ⊆ C89N04.S N :=
    Subset.trans (filter_subset _ _) inter_subset_left
  refine (Shift89.embedded hn).trans ?_
  exact filter_subset_filter _ (image_mono _
    (filter_subset_filter _ (product_subset_product hsub (Subset.refl _))))

/-- Preserve the signed exceptional-character allowance before rounding the rate. -/
theorem bounded (hn : threshold ≤ N) (he : Even N) {a : ℝ}
    (hv : ((region (C89N04.S N) (third N) N).card:ℝ) ≤ a * (N:ℝ)/log N) :
    ((C89N03.T N).card:ℝ) ≤
      ((8.000033195 + 8.000033195 * (1/10^40)) * a + 1/10^99) * H N := by
  have hc : 0 ≤ CN N := by linarith only [Sector.cn N]
  have hl := log_natCast_nonneg N
  have hs := (card_le_card (embedded hn)).trans (outputs_le_pairs _ _ _)
  refine (Nat.cast_le.mpr hs).trans
    ((switch_pairs_sharp _ _ hn he (third_band hn) (admissible hn) (third_cut hn)).trans ?_)
  exact (add_le_add (mul_le_mul_of_nonneg_left hv (by positivity)) (le_refl _)).trans_eq
    (by unfold H; ring)

theorem triples_sharp (hn : threshold ≤ N) (he : Even N) :
    ((C89N03.T N).card:ℝ) ≤
      ((8.000033195 + 8.000033195 * (1/10^40)) * 0.574109394762 + 1/10^99) * H N :=
  bounded hn he (D89N04.region_count_grid hn)

/-- Requested R90.05 bound for the unmodified Chen triple correction. -/
theorem triples (hn : threshold ≤ N) (he : Even N) :
    ((C89N03.T N).card:ℝ) ≤ (8.000033196 * 0.574109394762 + 1/10^99) * H N :=
  (triples_sharp hn he).trans
    (mul_le_mul_of_nonneg_right (by norm_num) (P13.hpos (above hn)).le)

theorem chen_grid (hn : threshold ≤ N) (he : Even N) :
    0.7144412533656862877049999999999999999997 * H N < (D12 N:ℝ) := by
  have hm := D89N01.joint_lower hn he
  change 6.0217767223887317 * H N <
    2 * ((V20.survivors N).card:ℝ) - C89N03.M N at hm
  linarith only [triples_sharp hn he,hm,C89N03.chen_sharp hn,P13.hpos (above hn)]

#print axioms admissible
#print axioms embedded
#print axioms bounded
#print axioms triples_sharp
#print axioms triples
#print axioms chen_grid
end Triple

section Consequences
open A88N05 (abovePrimes survivors)
open Fine89 (prime_cut)

def rate : ℝ := 8.000033195 + 8.000033195 * (1/10^40)

theorem rate_pos : 0 < rate := by norm_num [rate]

/-- The same unrounded coefficient is available for the discarded semiprimes. -/
theorem prime_admissible (hn : threshold ≤ N) {a : ℝ} (ha : 0.41175 ≤ a) :
    Admissible (abovePrimes N a) N := by
  have hp := zero_lt_one.trans (show (1:ℝ) < N by exact_mod_cast (above hn))
  have hl : 0 < log N := by linarith only [Grid80.tall hn]
  have lower (t : ℕ) (ht : t ∈ abovePrimes N a) : 0.166666 * log N ≤ log t := by
    have h := log_le_log (rpow_pos_of_pos hp _) (prime_cut hn ha ht)
    rwa [log_rpow hp] at h
  constructor
  · intro m hm
    have hu := Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hm).1)
    exact mem_Ioc.mpr
      ⟨(B89N05.Flex.eligible hn (mem_filter.mp hm).2.1 (lower m hm)).1,hu⟩
  intro m hm
  refine ⟨m,fun p hp hd ↦ ?_⟩
  obtain rfl := (Nat.prime_dvd_prime_iff_eq (Sift.is_prime N _ p hp)
    (mem_filter.mp hm).2.1).mp hd
  exact False.elim (((div_lt_iff₀ hl).mp (mem_filter.mp hp).2.1).not_ge (lower p hm))

theorem pairs (hn : threshold ≤ N) (he : Even N) {a : ℝ} (ha : 0.41175 ≤ a) (hb : a ≤ 0.5) :
    ((survivors (abovePrimes N a) (abovePrimes N a) N).card:ℝ) ≤
      (rate * (2 * log ((1-a)/a) + 90/log N) + 1/10^99) * H N := by
  have hl : (1:ℝ) < N := by exact_mod_cast (above hn)
  have hr := rate_pos
  have hc : 0 ≤ CN N := by linarith only [Sector.cn N]
  have hL := log_pos hl
  have ht : ∀ t ∈ abovePrimes N a, 0.166666 * log N ≤ log t := by
    intro t ht
    have hN := zero_lt_one.trans hl
    have h := log_le_log (rpow_pos_of_pos hN _) (prime_cut hn ha ht)
    rwa [log_rpow hN] at h
  refine (switch_pairs_sharp _ _ hn he
    (A88N05.band_above hn (by linarith only [ha])) (prime_admissible hn ha) ht).trans ?_
  refine (add_le_add (mul_le_mul_of_nonneg_left (C89N05.region_card hn ha hb)
    (by positivity : 0 ≤ rate * CN N / log N)) (le_refl (H N / 10^99))).trans_eq ?_
  unfold H
  ring

theorem excluded (hn : threshold ≤ N) (he : Even N) {a b c : ℝ}
    (hb : 0 ≤ b) (ha : 0.41175 ≤ a) (ha' : a ≤ 0.5)
    (hcut : (1+b) * a ≤ b * (1 - 1 / 10^236))
    (hc : log ((1-a)/a) ≤ c) :
    (Article169.B b N:ℝ) ≤ (rate * c + 1/10^37) * H N := by
  have hu : 90 / log N ≤ 90 / 10^40 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (Grid80.tall hn)
  have hr := rate_pos
  have hp := P13.hpos (above hn)
  have h0 : rate ≤ 9 := by norm_num [rate]
  have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc hr.le) hp.le
  have h2 := mul_le_mul_of_nonneg_right (mul_le_mul h0 hu (by positivity) (by norm_num)) hp.le
  linarith only [D89N06.bridge_finer hn hb hcut,pairs hn he ha ha',hp,h1,h2]

#print axioms pairs
#print axioms excluded
end Consequences

/-! A second improvement. Integrate the quartic row majorant in D89N04
exactly in the outer variable. Partial fractions give three logs and a
cubic in 1/(1-x). This removes the outer left-rectangle error. -/
namespace Integral
open V04 (size)
open C86N05 (strip W)
open A88N10 (W_nn eps)
open private Article169.C89N04.strip_mass_low Article169.C89N04.ys
  Article169.C89N04.count Article169.C89N04.row from C89N04
open private Article169.D89N04.T Article169.D89N04.d Article169.D89N04.den
  Article169.D89N04.Q Article169.D89N04.area Article169.D89N04.d_lower
  Article169.D89N04.pointwise Article169.D89N04.inner Article169.D89N04.reduction from D89N04
variable {a b u v y z : ℝ}

-- A88N10.fall with the lower endpoint supplied by the low strip estimate.
lemma mass (hn : threshold ≤ N) {S : Finset ℕ} (ha : 0.087 ≤ a) (hab : a ≤ b)
    (hs : S ⊆ strip N a b) : ∑ r ∈ S, W N r ≤ b-a+eps :=
  (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => W_nn _ _)).trans (Article169.C89N04.strip_mass_low hn ha hab)

lemma fall (hn : threshold ≤ N) (ha : 0.087 ≤ a) (hab : a ≤ b)
    (f F : ℝ → ℝ) (h0 : 0 ≤ f b)
    (ht : ∀ u v, a ≤ u → u ≤ v → v ≤ b →
      f v ≤ f u ∧ (v-u)*f v ≤ F v-F u) :
    (∑ r ∈ strip N a b, W N r * f (size N r)) ≤ F b-F a+eps*f a := by
  suffices ∀ S : Finset ℕ, ∀ l, a ≤ l → l ≤ b → S ⊆ strip N a l →
      (∑ r ∈ S, W N r * f (size N r)) + (l-a+eps-∑ r ∈ S, W N r)*f l ≤ F l-F a+eps*f a by
    exact (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr (mass hn ha hab (Subset.refl _))) h0)).trans
      (this _ b hab le_rfl (Subset.refl _))
  intro S
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro l hl hb hs
    rcases S.eq_empty_or_nonempty with rfl|hne
    · rw [sum_empty,sum_empty]
      have hh := ht a l le_rfl hl hb
      linarith only [hh.2,mul_le_mul_of_nonneg_left hh.1 (by norm_num [eps] : 0 ≤ eps)]
    obtain ⟨p,hp,hmax⟩ := S.exists_max_image (size N) hne
    obtain ⟨_,hlp,hpb⟩ := mem_filter.mp (hs hp)
    have sub : S ⊆ strip N a (size N p) := by
      intro r hr
      obtain ⟨hm,hu,_⟩ := mem_filter.mp (hs hr)
      exact mem_filter.mpr ⟨hm,hu,hmax r hr⟩
    have hi := ih (S.erase p) (erase_ssubset hp) _ hlp (hpb.trans hb) ((erase_subset p S).trans sub)
    have hh := ht (size N p) l hlp hpb hb
    have hd := mul_nonneg (sub_nonneg.mpr (mass hn ha hlp sub)) (sub_nonneg.mpr hh.1)
    rw [← add_sum_erase S (W N) hp] at hd ⊢
    rw [← add_sum_erase S (fun r => W N r * f (size N r)) hp]
    linarith only [hd,hi,hh.2]

def g (y : ℝ) := 44/81*y - 536/405*y^2 + 112/405*y^3 - 32/405*y^4
def G (y : ℝ) := 44/81*log y - 536/405*y + 56/405*y^2 - 32/1215*y^3

def integrand (x : ℝ) :=
  1123/1620/x - 9/20/(2-3*x) + g (1/(1-x)) + 1/10^10
def primitive (x : ℝ) :=
  1123/1620*log x + 3/20*log (2-3*x) + G (1/(1-x)) + x/10^10

lemma rational_part (hy : 1 ≤ y) (hyz : y ≤ z) (hz : z ≤ 3/2) :
    g z ≤ g y ∧ (z-y)/(y*z)*g z ≤ G z-G y := by
  have hy0 : 0 < y := by linarith only [hy]
  have hz0 : 0 < z := hy0.trans_le hyz
  have hd := sub_nonneg.mpr hyz
  constructor
  · have h1 : z^2+z*y+y^2 ≤ 27/4 := by
      linarith only [pow_le_pow_left₀ hz0.le hz 2,
        pow_le_pow_left₀ hy0.le (hyz.trans hz) 2,mul_le_mul hz (hyz.trans hz) hy0.le (by norm_num)]
    have h2 : 44/81 - 536/405*(z+y) + 112/405*(z^2+z*y+y^2) ≤ 0 := by
      linarith only [hy,hyz,h1]
    unfold g
    linarith only [mul_nonpos_of_nonneg_of_nonpos hd h2,pow_le_pow_left₀ hy0.le hyz 4]
  have hl : (z-y)/z ≤ log z-log y := by
    have h := log_le_sub_one_of_pos (div_pos hy0 hz0)
    rw [log_div hy0.ne' hz0.ne'] at h
    rw [sub_div,div_self hz0.ne']
    linarith only [h]
  have h1 : 0 ≤ -44/81 + 536/405*z - 56/405*z*(2*z+y) := by
    linarith only [hy,hyz,mul_le_mul_of_nonneg_left
      (show 2*z+y ≤ 9/2 by linarith only [hz,hyz]) hz0.le]
  have h2 : 0 ≤ -44/81 + 536/405*z - 56/405*z*(2*z+y) +
      32/1215*z*(3*z^2+2*z*y+y^2) := add_nonneg h1 (by positivity)
  have h3 := mul_nonneg (sq_nonneg (z-y)) h2
  have h4 := (div_le_iff₀ hz0).mp hl
  unfold g G
  rw [div_mul_eq_mul_div,div_le_iff₀ (mul_pos hy0 hz0)]
  linarith only [h3,mul_le_mul_of_nonneg_right h4 hy0.le]

lemma increment (hu : 100/1149 ≤ u) (huv : u ≤ v) (hv : v ≤ 1/3) :
    integrand v ≤ integrand u ∧ (v-u)*integrand v ≤ primitive v-primitive u := by
  have hu0 : 0 < u := by linarith only [hu]
  have hv0 := hu0.trans_le huv
  have hu1 : 0 < 1-u := by linarith only [huv,hv]
  have hv1 : 0 < 1-v := by linarith only [hv]
  have hu2 : 0 < 2-3*u := by linarith only [huv,hv]
  have hv2 : 0 < 2-3*v := by linarith only [hv]
  have h := rational_part (y:=1/(1-u)) (z:=1/(1-v))
    (by rw [le_div_iff₀ hu1]; linarith only [hu0])
    (one_div_le_one_div_of_le hv1 (sub_le_sub_left huv _))
    (by rw [div_le_iff₀ hv1]; linarith only [hv])
  have e : (1/(1-v)-1/(1-u))/(1/(1-u)*(1/(1-v))) = v-u := by field_simp; ring
  rw [e] at h
  unfold integrand primitive
  constructor
  · exact add_le_add (add_le_add
      (sub_le_sub (div_le_div_of_nonneg_left (by norm_num) hu0 huv)
        (div_le_div_of_nonneg_left (by norm_num) hv2 (by linarith only [huv]))) h.1) le_rfl
  have h1 := log_le_sub_one_of_pos (div_pos hu0 hv0)
  have h2 := log_le_sub_one_of_pos (div_pos hu2 hv2)
  rw [log_div hu0.ne' hv0.ne'] at h1
  rw [log_div hu2.ne' hv2.ne'] at h2
  have hu' : (v-u)/v ≤ log v-log u := by
    rw [sub_div,div_self hv0.ne']
    linarith only [h1]
  have hv' : -3*(v-u)/(2-3*v) ≤ log (2-3*v)-log (2-3*u) := by
    rw [show -3*(v-u) = (2-3*v)-(2-3*u) by ring,sub_div,div_self hv2.ne']
    linarith only [h2]
  simp only [div_eq_mul_inv] at hu' hv' h ⊢
  linarith only [hu',hv',h.2]

#print axioms increment

lemma log_first : log (383/100) ≤ 1.34286480319256 := by
  have h := Real.sum_range_sub_log_div_le (x:=283/483) (by norm_num) 32
  norm_num [sum_range_succ] at h ⊢
  linarith only [(abs_le.mp h).2]

lemma log_second : log (1049/766) ≤ 0.31441043865571 := by
  have h := Real.sum_range_sub_log_div_le (x:=283/1815) (by norm_num) 11
  norm_num [sum_range_succ] at h ⊢
  linarith only [(abs_le.mp h).2]

lemma log_third : 0.55325468135974 ≤ log (666/383) := by
  have h := Real.sum_range_sub_log_div_le (x:=283/1049) (by norm_num) 14
  norm_num [sum_range_succ] at h ⊢
  linarith only [(abs_le.mp h).1]

lemma integral_price :
    primitive (1/3)-primitive (100/1149) + eps*integrand (100/1149) ≤
      0.574067023508 := by
  have h1 : log (1/3)-log (100/1149) ≤ 1.34286480319256 := by
    rw [← log_div (by norm_num) (by norm_num),show (1/3:ℝ)/(100/1149) = 383/100 by norm_num]
    exact log_first
  have h2 : log (1/(1-1/3))-log (1/(1-100/1149)) ≤ 0.31441043865571 := by
    rw [← log_div (by norm_num) (by norm_num),
      show (1/(1-1/3):ℝ)/(1/(1-100/1149)) = 1049/766 by norm_num]
    exact log_second
  have h3 : 0.55325468135974 ≤ log (2-3*(100/1149))-log (2-3*(1/3)) := by
    rw [← log_div (by norm_num) (by norm_num),
      show (2-3*(100/1149):ℝ)/(2-3*(1/3)) = 666/383 by norm_num]
    exact log_third
  unfold primitive integrand eps g G
  linarith only [h1,h2,h3]

lemma sum_price (hn : threshold ≤ N) :
    (∑ r ∈ strip N (100/1149) (1/3), W N r * integrand (size N r)) ≤
      0.574067023508 := by
  refine le_trans (fall hn (by norm_num) (by norm_num) integrand primitive
    (by norm_num [integrand,g]) (fun _ _ ↦ increment)) integral_price

lemma compare (ha : 100/1149 ≤ a) (hu : a ≤ 1/3) :
    Article169.D89N04.area a + eps ≤ Article169.D89N04.den a * integrand a := by
  have hp : 0 < a := by linarith only [ha]
  have hv : 0 < 1-a := by linarith only [hu]
  have he : 0 < 2-3*a := by linarith only [hu]
  have hd : 1/10000 ≤ Article169.D89N04.den a := by
    have ht : 1/3 ≤ Article169.D89N04.T a := by unfold Article169.D89N04.T; linarith only [hu]
    exact le_trans (by norm_num : (1:ℝ)/10000 ≤ 100/1149 * (1/3)^4 * (1/9))
      (mul_le_mul (mul_le_mul ha (pow_le_pow_left₀ (by norm_num) ht 4) (by norm_num) hp.le)
        (Article169.D89N04.d_lower hu) (by norm_num) (mul_nonneg hp.le (by positivity)))
  unfold integrand
  rw [mul_add]
  refine add_le_add (le_of_eq ?_) ?_
  · unfold Article169.D89N04.area Article169.D89N04.den Article169.D89N04.d Article169.D89N04.T g
    have e : (2-3*a) * (9/20/(2-3*a)) = 9/20 := mul_div_cancel₀ _ he.ne'
    generalize 9/20/(2-3*a) = c at e ⊢
    have e' : (2/3-a)/3 * c = 1/20 := by linarith only [e]
    conv_rhs => rw [mul_add, mul_sub _ (1123/1620/a) c, mul_assoc _ _ c, e']
    field_simp
    ring
  · unfold eps
    linarith only [hd]

#print axioms sum_price
#print axioms compare

section PrimeCount
open scoped LSeries.notation
open ArithmeticFunction hiding log id
/- Refine the split in A86N16.prime_count using the same psi estimate.
   The logarithmic scale is already at least 10^38. -/
theorem prime_count {x : ℝ} (hx : 2 ≤ x) (hl : 10^38 ≤ log x)
    (s : Finset ℕ) (hs : ∀ t ∈ s, t.Prime ∧ (t:ℝ) ≤ x) :
    (s.card:ℝ) * log x ≤ 1.000000000002 * x := by
  have hx0 : 0 < x := by linarith only [hx]
  have hl0 : 0 < log x := by linarith only [hl]
  let y := x / (10^13 * log x)
  have hy : 0 < y := by unfold y; positivity
  have hy' : log x ≤ 1.000000000001 * log y := by
    have h := log_le_sub_one_of_pos (div_pos hl0 (by norm_num : (0:ℝ) < 10^13))
    rw [log_div hl0.ne' (by norm_num),log_pow] at h
    unfold y
    rw [log_div hx0.ne' (by positivity),log_mul (by norm_num) hl0.ne',log_pow]
    norm_num only [Nat.cast_ofNat] at h ⊢
    linarith only [h,hl,log_le_sub_one_of_pos (show (0:ℝ)<10 by norm_num)]
  have hs1 : (∑ t ∈ s, Λ t) ≤ 1.0000000000001 * x := by
    have sub : s ⊆ Ioc 0 ⌊x⌋₊ := fun t ht =>
      mem_Ioc.mpr ⟨(hs t ht).1.pos,Nat.le_floor (hs t ht).2⟩
    have hv := (le_abs_self _).trans (A81N11.psi_fourteen hx hl)
    have hp : (10:ℝ)^13 ≤ log x ^ 14 :=
      le_trans (by norm_num : (10:ℝ)^13 ≤ 10^14)
        (pow_le_pow_left₀ (by norm_num) (by linarith only [hl] : (10:ℝ) ≤ log x) _)
    have h := div_le_div_of_nonneg_left hx0.le (by norm_num : (0:ℝ) < 10^13) hp
    refine (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => vonMangoldt_nonneg)).trans ?_
    change Chebyshev.psi x ≤ _
    linarith only [hv,h]
  have hs2 : (∑ t ∈ s, if (t:ℝ) ≤ y then log x else 0) ≤ x / 10^13 := by
    have sub : s.filter (fun t : ℕ => (t:ℝ) ≤ y) ⊆ Ioc 0 ⌊y⌋₊ := by
      intro t ht
      exact mem_Ioc.mpr ⟨(hs t (mem_filter.mp ht).1).1.pos,Nat.le_floor (mem_filter.mp ht).2⟩
    have h := card_le_card sub
    rw [Nat.card_Ioc,Nat.sub_zero] at h
    rw [←sum_filter,sum_const,nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr h).trans (Nat.floor_le hy.le)) hl0.le).trans_eq ?_
    unfold y
    field_simp
  have hs3 : ∑ _ ∈ s, log x ≤ ∑ t ∈ s, (1.000000000001 * Λ t + if (t:ℝ) ≤ y then log x else 0) := by
    refine sum_le_sum fun t ht => ?_
    split
    · exact le_add_of_nonneg_left (mul_nonneg (by norm_num) vonMangoldt_nonneg)
    · rename_i h
      rw [add_zero,vonMangoldt_apply_prime (hs t ht).1]
      exact hy'.trans (mul_le_mul_of_nonneg_left (log_le_log hy ((lt_of_not_ge h).le)) (by norm_num))
  rw [sum_const,nsmul_eq_mul,sum_add_distrib,←mul_sum] at hs3
  linarith only [hs1,hs2,hs3,hx0]

end PrimeCount
variable {s : ℕ}
open C86N10 (partners)
lemma per_row (hn : threshold ≤ N) {r s : ℕ} (pr : r.Prime) (ps : s.Prime)
    (h0 : 0 < 1-size N r-size N s) :
    ((partners N (r*s)).card:ℝ) ≤
      1.000000000002 * (N:ℝ) / (r*s:ℕ) / ((1-size N r-size N s) * log N) := by
  have hL : 0 < log N := by linarith only [Grid80.tall hn]
  have hN : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by have := above hn; omega)
  have hr0 : 0 < (r:ℝ) := Nat.cast_pos.mpr pr.pos
  have hs0 : 0 < (s:ℝ) := Nat.cast_pos.mpr ps.pos
  have hn0 : 0 < ((r*s:ℕ):ℝ) := Nat.cast_pos.mpr (Nat.mul_pos pr.pos ps.pos)
  have eq : (1-size N r-size N s) * log N = log ((N:ℝ)/(r*s:ℕ)) := by
    rw [log_div hN.ne' hn0.ne',Nat.cast_mul,log_mul hr0.ne' hs0.ne',size,size,
      sub_mul,sub_mul,one_mul,div_mul_cancel₀ _ hL.ne',div_mul_cancel₀ _ hL.ne']
    ring
  rcases (partners N (r*s)).eq_empty_or_nonempty with hh|⟨t,ht⟩
  · rw [hh,card_empty,Nat.cast_zero]; positivity
  obtain ⟨hb,hb'⟩ := mem_filter.mp ht
  have ht0 : 0 < (t:ℝ) := Nat.cast_pos.mpr (mem_filter.mp (mem_filter.mp hb).1).2.pos
  have hlog : 0.33333329 * log N < log ((N:ℝ)/(r*s:ℕ)) :=
    (mem_filter.mp hb).2.trans_le (log_le_log ht0
      ((le_div_iff₀ hn0).mpr (by rw [mul_comm]; exact_mod_cast hb')))
  have hlt := Grid80.tall hn
  rw [le_div_iff₀ (mul_pos h0 hL),eq,mul_div_assoc]
  apply prime_count
    (by linarith only [hlt,hlog,log_le_sub_one_of_pos (div_pos hN hn0)])
    (by linarith only [hlt,hlog])
  intro i hi
  obtain ⟨hi,hri⟩ := mem_filter.mp hi
  refine ⟨(mem_filter.mp (mem_filter.mp hi).1).2,(le_div_iff₀ hn0).mpr ?_⟩
  rw [mul_comm]
  exact_mod_cast hri

private lemma per_product (hn : threshold ≤ N) (pr : r.Prime) (ps : s.Prime)
    (hz : 0 < 1 - size N r - size N s) :
    Article169.C89N04.count N (r*s) ≤ 1.000000000002 * (N:ℝ) / (r*s:ℕ) /
      ((1-size N r-size N s) * log N) := by
  refine le_trans ?_ (per_row hn pr ps hz)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro t ht
  obtain ⟨ht,hprod⟩ := mem_filter.mp ht
  obtain ⟨_,pt,htop⟩ := mem_filter.mp ht
  have hN := zero_lt_one.trans (show (1:ℝ) < N by exact_mod_cast (above hn))
  have hl := log_lt_log (rpow_pos_of_pos hN _) htop
  rw [log_rpow hN] at hl
  have hm : 1 < r*s := pr.one_lt.trans_le (Nat.le_mul_of_pos_right _ ps.pos)
  have hlt : t < N := by
    have h := Nat.mul_lt_mul_of_pos_right hm pt.pos
    rw [one_mul] at h
    exact h.trans_le hprod
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr hlt,pt⟩,?_⟩,hprod⟩
  linarith only [hl,log_pos (show (1:ℝ) < N by exact_mod_cast (above hn))]

#print axioms prime_count
#print axioms per_product

open private Article169.D89N04.kernel_bound Article169.D89N04.den_pos from D89N04
set_option maxHeartbeats 900000 in
private lemma pointwise (hn : threshold ≤ N) (ha : 0.087 ≤ a) (hu : b ≤ 1/3)
    (hr : r ∈ strip N a b) (hs : s ∈ Article169.C89N04.ys N r) :
    Article169.D89N04.den a * Article169.C89N04.count N (r*s) ≤
      (1.000000000002 * (N:ℝ) / log N) * (W N r * (W N s * Article169.D89N04.Q a (size N s))) := by
  obtain ⟨hr,hl,hb⟩ := mem_filter.mp hr
  obtain ⟨hs,hy,ht⟩ := mem_filter.mp hs
  have pr := (mem_filter.mp hr).2
  have ps := (mem_filter.mp hs).2
  have hz : 0 < 1-size N r-size N s := by linarith only [hb,hu,ht]
  have hd := Article169.D89N04.kernel_bound ha hl (hb.trans hu) hy ht
  have hL : 0 < log N := by linarith only [K15.huge hn]
  have hr0 : 0 < (r:ℝ) := Nat.cast_pos.mpr pr.pos
  have hs0 : 0 < (s:ℝ) := Nat.cast_pos.mpr ps.pos
  refine (mul_le_mul_of_nonneg_right hd (show 0 ≤ Article169.C89N04.count N (r*s)
    from Nat.cast_nonneg _)).trans ?_
  have hd0 := (Article169.D89N04.den_pos ha (hl.trans (hb.trans hu))).le.trans hd
  refine (mul_le_mul_of_nonneg_left (per_product hn pr ps hz) hd0).trans_eq ?_
  rw [Nat.cast_mul,W,W]
  field_simp

/-- Pay the endpoint error once per outer prime and evaluate the kernel at
its actual logarithmic size, without rounding that size to a mesh. -/
lemma row_bound (hn : threshold ≤ N) (hr : r ∈ strip N (100/1149) (1/3)) :
    Article169.C89N04.row N r ≤ (1.000000000002 * (N:ℝ) / log N) *
      (W N r * integrand (size N r)) := by
  obtain ⟨hp,ha,hu⟩ := mem_filter.mp hr
  have hlo : 0.087 ≤ size N r := le_trans (by norm_num) ha
  have hrr : r ∈ strip N (size N r) (1/3) := mem_filter.mpr ⟨hp,le_rfl,hu⟩
  have hL := log_natCast_nonneg N
  apply le_of_mul_le_mul_left _ (Article169.D89N04.den_pos hlo hu)
  unfold Article169.C89N04.row
  rw [mul_sum]
  refine (sum_le_sum (s:=Article169.C89N04.ys N r) fun s hs ↦
    pointwise hn hlo (b:=1/3) le_rfl hrr hs).trans ?_
  rw [← mul_sum,← mul_sum]
  have h := (Article169.D89N04.inner hn hlo hu (le_refl (size N r))).trans (compare ha hu)
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (W_nn N r))
    (by positivity : 0 ≤ 1.000000000002 * (N:ℝ)/log N)).trans_eq (by ring)

set_option maxHeartbeats 900000 in
theorem region_count (hn : threshold ≤ N) :
    ((region (C89N04.S N) (Shift89.third N) N).card:ℝ) ≤
      0.57406702351 * (N:ℝ) / log N := by
  refine (Article169.D89N04.reduction N).trans
    ((sum_le_sum fun r hr ↦ row_bound hn hr).trans ?_)
  rw [← mul_sum]
  have hL := log_natCast_nonneg N
  refine (mul_le_mul_of_nonneg_left (sum_price hn) (by positivity :
    0 ≤ 1.000000000002 * (N:ℝ)/log N)).trans ?_
  rw [div_mul_eq_mul_div,mul_right_comm (1.000000000002:ℝ) (N:ℝ)]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num)
    (Nat.cast_nonneg _)) hL

#print axioms row_bound
#print axioms region_count
end Integral

theorem triples_integral (hn : threshold ≤ N) (he : Even N) :
    ((C89N03.T N).card:ℝ) ≤ (rate * 0.57406702351 + 1/10^99) * H N :=
  bounded hn he (Integral.region_count hn)

theorem chen (hn : threshold ≤ N) (he : Even N) :
    0.71461073907694314277499 * H N < (D12 N:ℝ) := by
  have hm := D89N01.joint_lower hn he
  change 6.0217767223887317 * H N <
    2 * ((V20.survivors N).card:ℝ) - C89N03.M N at hm
  have ht := triples_integral hn he
  unfold rate at ht
  linarith only [ht,hm,C89N03.chen_sharp hn,P13.hpos (above hn)]

#print axioms triples_integral
#print axioms chen

theorem balance (hn : threshold ≤ N) (he : Even N) {a b c : ℝ}
    (hb : 0 ≤ b) (ha : 0.41175 ≤ a) (ha' : a ≤ 0.5)
    (hcut : (1+b) * a ≤ b * (1 - 1 / 10^236))
    (hc : log ((1-a)/a) ≤ c) :
    (0.71461073907694314277499 - rate*c - 1/10^37) * H N <
      (D b N:ℝ) := by
  have h := chen hn he
  rw [P01.split b, Nat.cast_add] at h
  linarith only [h,excluded hn he hb ha ha' hcut hc]

/-- The article count follows if the discarded pairs do not consume this budget. -/
theorem obstruction (hn : threshold ≤ N) (he : Even N)
    (hd : (D b170 N:ℝ) ≤ (3439258:ℝ)/10^12 * H N) :
    0.71460729981894314277499 * H N < (Article169.B b170 N:ℝ) := by
  have h := chen hn he
  rw [P01.split b170, Nat.cast_add] at h
  linarith only [h,hd]

theorem log_cut :
    log ((1-0.47768345131166544025)/0.47768345131166544025) ≤
      0.089325541832196576 := by
  have h := Real.sum_range_sub_log_div_le (x := 1-2*0.47768345131166544025) (by norm_num) 9
  norm_num [sum_range_succ] at h ⊢
  linarith only [(abs_le.mp h).2]

theorem count (hn : threshold ≤ N) (he : Even N) :
    0.0000034392580094 * H N < (D 0.91454780154151 N:ℝ) := by
  apply lt_of_le_of_lt _ (balance hn he (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) log_cut)
  exact mul_le_mul_of_nonneg_right (by norm_num [rate]) (P13.hpos (above hn)).le

theorem explicit_count (N : ℕ) (he : Even N) (hn : GoldbachBelowTwo.E 7 14000 ≤ N) :
    (3439258:ℝ)/10^12 * GoldbachBelowTwo.H N <
      (GoldbachBelowTwo.D 0.91454780154151 N:ℝ) := by
  rw [← Nero.e] at hn
  rw [← Nero.d,← Nero.h]
  linarith only [count hn he,P13.hpos (above hn)]

theorem one_plus_1p91454780154151 (N : ℕ) (he : Even N)
    (hn : GoldbachBelowTwo.E 7 14000 ≤ N) : GoldbachBelowTwo.LiLiu 0.91454780154151 N := by
  rw [← Nero.e] at hn
  exact Chen89.standard hn (by norm_num) (count hn he)

theorem count_pos (hn : threshold ≤ N) (he : Even N) :
    0.0000000000000482 * H N < (D 0.91454740837250 N:ℝ) := by
  have hlog : log ((1-0.47768334404940624710)/0.47768334404940624710) ≤
      0.089325971737657887 := by
    have h := Real.sum_range_sub_log_div_le (x := 1-2*0.47768334404940624710) (by norm_num) 9
    norm_num [sum_range_succ] at h ⊢
    linarith only [(abs_le.mp h).2]
  apply lt_of_le_of_lt _ (balance hn he (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hlog)
  exact mul_le_mul_of_nonneg_right (by norm_num [rate]) (P13.hpos (above hn)).le

theorem one_plus_1p91454740837250 (N : ℕ) (he : Even N)
    (hn : GoldbachBelowTwo.E 7 14000 ≤ N) : GoldbachBelowTwo.LiLiu 0.91454740837250 N := by
  rw [← Nero.e] at hn
  exact Chen89.standard hn (by norm_num) (count_pos hn he)

#print axioms obstruction
#print axioms balance
#print axioms count
#print axioms explicit_count
#print axioms one_plus_1p91454780154151
#print axioms count_pos
#print axioms one_plus_1p91454740837250


/-! Quantify the remaining gap at the article exponent. The lower bound
below is on the coefficient charged by the method, not on the actual
discarded count. It rules out optimizing the two parameters of balance alone. -/
theorem loss_floor {a c : ℝ} (ha : 0.41175 ≤ a)
    (hcut : (1+b170) * a ≤ b170 * (1 - 1 / 10^236))
    (hc : log ((1-a)/a) ≤ c) : 2.85343424860497 ≤ rate * c := by
  have ha0 : 0 < a := by linarith only [ha]
  have hratio : 1/0.699998 ≤ (1-a)/a := by
    rw [div_le_div_iff₀ (by norm_num) ha0]
    unfold b170 at hcut
    linarith only [hcut]
  have hlog : 0.356677801085671 ≤ log (1/0.699998) := by
    have h := Real.sum_range_sub_log_div_le (x:=(1-0.699998)/(1+0.699998)) (by norm_num) 13
    norm_num [sum_range_succ] at h ⊢
    linarith only [(abs_le.mp h).1]
  exact le_trans (by norm_num [rate] : (2.85343424860497:ℝ) ≤ rate * 0.356677801085671)
    (mul_le_mul_of_nonneg_left (hlog.trans ((log_le_log (by norm_num) hratio).trans hc))
      rate_pos.le)

theorem discarded (hn : threshold ≤ N) (he : Even N) :
    (Article169.B b170 N:ℝ) ≤ 2.85343424860498 * H N := by
  have hlog : log ((1-0.4117640138400162823)/0.4117640138400162823) ≤
      0.356677801085671163 := by
    have h := Real.sum_range_sub_log_div_le (x:=1-2*0.4117640138400162823) (by norm_num) 14
    norm_num [sum_range_succ] at h ⊢
    linarith only [(abs_le.mp h).2]
  exact (excluded hn he (b:=b170) (by norm_num [b170]) (by norm_num) (by norm_num)
    (by norm_num [b170]) hlog).trans
    (mul_le_mul_of_nonneg_right (by norm_num [rate]) (P13.hpos (above hn)).le)

/-- Either the article count already holds or the discarded sector is in
this interval. Only the upper endpoint comes from the general pair estimate. -/
theorem alternative (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) ∨
      (0.71460729981894314277499 * H N < (Article169.B b170 N:ℝ) ∧
       (Article169.B b170 N:ℝ) ≤ 2.85343424860498 * H N) := by
  rcases lt_or_ge ((3439258:ℝ)/10^12 * H N) (D b170 N:ℝ) with h|h
  · exact Or.inl h
  exact Or.inr ⟨obstruction hn he h,discarded hn he⟩

#print axioms loss_floor
#print axioms discarded
#print axioms alternative
end Article169.A90N05
