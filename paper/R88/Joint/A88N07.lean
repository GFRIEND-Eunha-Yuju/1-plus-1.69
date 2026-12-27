import Close87
import C86N16
import C86N05
import Mathlib.NumberTheory.ArithmeticFunction.Moebius

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 4500000
open scoped Classical
namespace Article169.A88N07
open Finset Real Wider51 LeanLab.PNTPort BV
open A80N05 (Pair atMod low)
open Product85 (w U)
open Product86 (primePrefix exceptionSet)
open A86N09 (weight cutPrimes)
open C86N05 (region onAP proj raw twist ordinary fee corrected)
open private Article169.A86N20.combine from A86N20
open private Article169.A77N12.cn from A77N12
variable (S : Finset ℕ) {N q d : ℕ}
def units (q : ℕ) := S.filter fun m => m.Coprime q
def fiber (d : ℕ) := S.filter fun m => d ∣ m
def bad (q : ℕ) := S \ units S q
def induced (N q : ℕ) := corrected (units S q) N (exceptionSet N) q

def omitted (N : ℕ) (p : Pair) : ℝ :=
  if U N < p.1 then proj S N p else if p ∈ exceptionSet N then 0 else proj S N p

def normRow (N q : ℕ) :=
  (q.totient:ℝ)⁻¹ * ∑ p ∈ atMod (capN N) q, |omitted S N p|

theorem norm_nn (N q : ℕ) : 0 ≤ normRow S N q :=
  mul_nonneg (by positivity) (sum_nonneg fun _ _ => abs_nonneg _)

theorem ap_units (hq : q ∈ Product85.moduli N) :
    onAP (units S q) N q = onAP S N q := by
  have ha := (mem_filter.mp (mem_filter.mp hq).1).2.symm
  ext x
  simp only [onAP,region,units,mem_filter,mem_product]
  refine ⟨fun h => ⟨⟨⟨h.1.1.1.1,h.1.1.2⟩,h.1.2⟩,h.2⟩,fun h => ?_⟩
  have hx : IsUnit ((x.1*x.2:ℕ):ZMod q) := h.2 ▸ (ZMod.isUnit_iff_coprime N q).mpr ha
  have hu := (ZMod.isUnit_iff_coprime _ _).mp hx
  exact ⟨⟨⟨⟨h.1.1.1,Nat.Coprime.of_dvd_left (dvd_mul_right _ _) hu⟩,h.1.1.2⟩,h.1.2⟩,h.2⟩

theorem induced_exact (hq : q ∈ Product85.moduli N) :
    ((onAP S N q).card:ℝ) - induced S N q =
      (q.totient:ℝ)⁻¹ * ∑ p ∈ atMod (capN N) q, omitted (units S q) N p := by
  have hs := (mem_filter.mp hq).1
  have hm : q ∈ C86N05.moduli (units S q) N :=
    mem_filter.mpr ⟨hs,(mem_filter.mp hq).2,fun _ h => (mem_filter.mp h).2⟩
  have hp := Nat.cast_pos (α:=ℝ) |>.mpr (Nat.totient_pos.mpr (mem_Icc.mp (mem_filter.mp hs).1).1)
  rw [← ap_units S hq,induced,corrected,C86N05.row_eq _ hs,
    ← mul_div_cancel_right₀ ((onAP (units S q) N q).card:ℝ) hp.ne',← sub_div,
    C86N05.projection _ hm,add_sub_add_left_eq_sub,← sum_sub_distrib,inv_mul_eq_div]
  exact congrArg (· / (q.totient:ℝ)) (sum_congr rfl fun p _ => by
    unfold omitted
    split_ifs <;> ring)


theorem norm_total (hn : threshold ≤ N) (he : Even N) (hs : S ⊆ Ioc (w N) N) :
    ∑ q ∈ slice N, normRow S N q ≤ (N:ℝ) / (10^102 * log N ^ 3) := by
  have h := add_le_add (C86N05.prime_tail S hn hs he)
    (C86N05.ordinary_sharp S hn he (C86N05.character S hn hs))
  refine le_trans ?_ (h.trans (Article169.A86N20.combine hn))
  rw [Product85.largeMod,← sum_add_distrib]
  refine sum_le_sum fun q _ => ?_
  rw [normRow,C86N05.fee,← mul_add,← sum_add_distrib]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun p _ => ?_) (by positivity)
  have hp : |proj S N p| ≤ ‖twist S N p.2‖ := by
    unfold proj raw
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul,Complex.norm_conj]
    exact mul_le_of_le_one_left (norm_nonneg _) (p.2.norm_le_one _)
  unfold ordinary omitted
  split_ifs <;> simp [hp]

def divisors (N q : ℕ) := (slice N).filter fun d => d ∣ q

private theorem mobius_indicator (hq : q ∈ slice N) (m : ℕ) :
    (∑ d ∈ divisors N q with d ∣ m, (ArithmeticFunction.moebius d:ℝ)) =
      if m.Coprime q then 1 else 0 := by
  have h0 : 0 < q := (mem_Icc.mp (mem_filter.mp hq).1).1
  have heq : (divisors N q).filter (fun d => d ∣ m) = (m.gcd q).divisors := by
    ext d
    rw [mem_filter,divisors,mem_filter,Nat.mem_divisors,Nat.dvd_gcd_iff]
    exact ⟨fun h => ⟨⟨h.2,h.1.2⟩,(Nat.gcd_pos_of_pos_right m h0).ne'⟩,
      fun h => ⟨⟨A76N12.down hq h.1.2,h.1.2⟩,h.1.1⟩⟩
  rw [heq,← Int.cast_sum,← ArithmeticFunction.coe_zeta_mul_apply,mul_comm,
    ArithmeticFunction.moebius_mul_coe_zeta,ArithmeticFunction.one_apply]
  simp [Nat.coprime_iff_gcd_eq_one]

theorem restrict_eq (hq : q ∈ slice N) (f : ℕ → ℝ) :
    (∑ m ∈ units S q, f m) =
    ∑ d ∈ divisors N q, (ArithmeticFunction.moebius d:ℝ) * ∑ m ∈ fiber S d, f m := by
  simp only [units,fiber,sum_filter,mul_sum]
  rw [sum_comm (s:=divisors N q)]
  refine sum_congr rfl fun m _ => ?_
  simp only [mul_ite,mul_zero]
  rw [← sum_filter,← sum_mul,mobius_indicator hq]
  split <;> ring

def summand (N : ℕ) (p : Pair) (m : ℕ) :=
  ((starRingEnd ℂ) (p.2 N) * (p.2 m * primePrefix N p.2 (N/m))).re

theorem proj_eq (hs : S ⊆ Ioc (w N) N) (p : Pair) :
    proj S N p = ∑ m ∈ S, summand N p m := by
  rw [proj,raw,C86N05.decompose S N hs,mul_sum,Complex.re_sum]
  rfl

theorem omitted_eq (hs : S ⊆ Ioc (w N) N) (hq : q ∈ slice N) (p : Pair) :
    omitted (units S q) N p =
      ∑ d ∈ divisors N q, (ArithmeticFunction.moebius d:ℝ) * omitted (fiber S d) N p := by
  have hh : proj (units S q) N p =
      ∑ d ∈ divisors N q, (ArithmeticFunction.moebius d:ℝ) * proj (fiber S d) N p := by
    rw [proj_eq (units S q) ((filter_subset _ _).trans hs),restrict_eq S hq]
    exact sum_congr rfl fun d _ => congrArg ((ArithmeticFunction.moebius d:ℝ) * ·)
      (proj_eq (fiber S d) ((filter_subset _ _).trans hs) p).symm
  unfold omitted
  by_cases hu : U N < p.1
  · simpa only [hu,ite_true] using hh
  by_cases he : p ∈ exceptionSet N
  · simp [hu,he]
  simpa only [ite_eq_right hu,ite_eq_right he] using hh

theorem killed (hs : S ⊆ Ioc (w N) N) (p : Pair) (h : ¬ p.1.Coprime d) :
    omitted (fiber S d) N p = 0 := by
  have hz : proj (fiber S d) N p = 0 := by
    rw [proj_eq (fiber S d) ((filter_subset _ _).trans hs)]
    refine sum_eq_zero fun m hm => ?_
    have hnu : ¬ IsUnit (m : ZMod p.1) := fun hu =>
      h (Nat.Coprime.of_dvd_left (mem_filter.mp hm).2 ((ZMod.isUnit_iff_coprime _ _).mp hu)).symm
    simp [summand,MulChar.map_nonunit p.2 hnu]
  simp [omitted,hz]

/-- Once a common divisor d is forced into the first coordinate, a
nonzero primitive projection must already occur at modulus q/d. -/
theorem collapse (hs : S ⊆ Ioc (w N) N) (hd : d ∣ q) :
    ∑ p ∈ atMod (capN N) q, |omitted (fiber S d) N p| =
    ∑ p ∈ atMod (capN N) (q/d), |omitted (fiber S d) N p| := by
  have hsub : atMod (capN N) (q/d) ⊆ atMod (capN N) q := fun p hp =>
    mem_filter.mpr ⟨(mem_filter.mp hp).1,dvd_trans (mem_filter.mp hp).2 (Nat.div_dvd_of_dvd hd)⟩
  symm
  refine sum_subset hsub fun p hp h => ?_
  have hn : ¬ p.1.Coprime d := fun hc =>
    h (mem_filter.mpr ⟨(mem_filter.mp hp).1,hc.dvd_of_dvd_mul_right
      ((Nat.div_mul_cancel hd).symm ▸ (mem_filter.mp hp).2 : p.1 ∣ q/d*d)⟩)
  rw [killed S hs p hn,abs_zero]

theorem divisor_bound (hs : S ⊆ Ioc (w N) N) (hq : q ∈ slice N) :
    normRow (units S q) N q ≤
      ∑ d ∈ divisors N q, (d.totient:ℝ)⁻¹ * normRow (fiber S d) N (q/d) := by
  have h (p : Pair) : |omitted (units S q) N p| ≤
      ∑ d ∈ divisors N q, |omitted (fiber S d) N p| := by
    rw [omitted_eq S hs hq]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun d _ => ?_)
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (by
      exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n:=d)))
  rw [normRow]
  refine (mul_le_mul_of_nonneg_left (sum_le_sum (fun p _ => h p)) (by positivity)).trans ?_
  rw [sum_comm,mul_sum]
  refine sum_le_sum fun d hd => ?_
  have hdq := (mem_filter.mp hd).2
  have h0 := (mem_Icc.mp (mem_filter.mp hq).1).1
  have hd0 := Nat.pos_of_dvd_of_pos hdq h0
  have hr0 := Nat.div_pos (Nat.le_of_dvd h0 hdq) hd0
  have hh := Nat.totient_super_multiplicative (q/d) d
  rw [Nat.div_mul_cancel hdq,mul_comm] at hh
  rw [collapse S hs hdq,normRow,← mul_assoc,← mul_inv,← Nat.cast_mul]
  apply mul_le_mul_of_nonneg_right _ (sum_nonneg fun _ _ => abs_nonneg _)
  exact inv_anti₀ (Nat.cast_pos.mpr (Nat.mul_pos (Nat.totient_pos.mpr hd0)
    (Nat.totient_pos.mpr hr0))) (Nat.cast_le.mpr hh)

theorem fiber_sum (N d : ℕ) :
    (∑ q ∈ A76N12.multiples N d, normRow (fiber S d) N (q/d)) ≤
      ∑ r ∈ slice N, normRow (fiber S d) N r := by
  let t := A76N12.multiples N d
  have recov {q : ℕ} (h : q ∈ t) : q/d*d = q := Nat.div_mul_cancel (mem_filter.mp h).2
  have inj : Set.InjOn (fun q : ℕ => q/d) ↑t := by
    intro a ha b hb eq
    exact (recov ha).symm.trans ((congrArg (· * d) eq).trans (recov hb))
  have sub : t.image (fun q => q/d) ⊆ slice N := by
    intro r hr
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hr
    exact A76N12.down (mem_filter.mp hq).1 (Nat.div_dvd_of_dvd (mem_filter.mp hq).2)
  rw [← sum_image inj]
  exact sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => norm_nn _ _ _

theorem mean (hn : threshold ≤ N) (he : Even N) (hs : S ⊆ Ioc (w N) N) :
    ∑ q ∈ slice N, normRow (units S q) N q ≤
      0.324021 * log N * ((N:ℝ) / (10^102 * log N ^ 3)) := by
  refine (sum_le_sum (fun q hq => divisor_bound S hs hq)).trans ?_
  simp only [divisors,sum_filter]
  rw [sum_comm]
  have hl := log_natCast_nonneg N
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (A77N12.phi_sum hn he) (by positivity))
  rw [sum_mul]
  refine sum_le_sum fun d _ => ?_
  rw [← sum_filter,← mul_sum]
  exact mul_le_mul_of_nonneg_left ((fiber_sum S N d).trans
    (norm_total (fiber S d) hn he ((filter_subset _ _).trans hs))) (by positivity)

/-- Full induced model. No unit condition on the first factor, and
no exclusion of multiples of small primes from the moduli. -/
theorem distribution (hn : threshold ≤ N) (he : Even N) (hs : S ⊆ Ioc (w N) N) :
    ∑ q ∈ Product85.moduli N, |((onAP S N q).card:ℝ) - induced S N q| ≤
      H N / 10^102 := by
  have ha : ∑ q ∈ Product85.moduli N, |((onAP S N q).card:ℝ) - induced S N q| ≤
      ∑ q ∈ slice N, normRow (units S q) N q := by
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (show Product85.moduli N ⊆ slice N from filter_subset _ _)
      (fun q _ _ => norm_nn (units S q) N q))
    refine sum_le_sum fun q hq => ?_
    rw [induced_exact S hq,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (q.totient:ℝ)⁻¹)]
    exact mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity)
  refine (ha.trans (mean S hn he hs)).trans ?_
  have hl : 0 < log N := by linarith only [K15.huge hn]
  unfold H
  field_simp
  linarith only [mul_le_mul_of_nonneg_right (Article169.A77N12.cn N) (Nat.cast_nonneg (α:=ℝ) N),
    Nat.cast_nonneg (α:=ℝ) N]

theorem bad_eq (N q : ℕ) :
    region (bad S q) N = region S N \ region (units S q) N := by
  ext x
  simp only [region,bad,mem_filter,mem_product,mem_sdiff]
  tauto

theorem corrected_split (hs : S ⊆ Ioc (w N) N) (q : ℕ) :
    corrected S N (exceptionSet N) q =
      corrected (bad S q) N (exceptionSet N) q + induced S N q := by
  have sub : units S q ⊆ S := filter_subset _ _
  have sub' : region (units S q) N ⊆ region S N :=
    filter_subset_filter _ (product_subset_product sub (Subset.refl _))
  have h1 := congrArg (Nat.cast (R:=ℝ)) (card_sdiff_add_card_eq_card sub')
  rw [← bad_eq,Nat.cast_add] at h1
  have h2 : C86N05.row (bad S q) N (exceptionSet N) q +
      C86N05.row (units S q) N (exceptionSet N) q = C86N05.row S N (exceptionSet N) q := by
    unfold C86N05.row
    rw [← sum_add_distrib]
    refine sum_congr rfl fun p _ => ?_
    split
    · rw [proj_eq (bad S q) (sdiff_subset.trans hs),proj_eq (units S q) (sub.trans hs),
        proj_eq S hs,bad,sum_sdiff sub]
    · simp
  unfold induced corrected
  rw [← h1,← h2]
  ring

theorem corrected_abs (hn : threshold ≤ N) (q : ℕ) :
    |corrected S N (exceptionSet N) q| ≤ 2 * ((region S N).card:ℝ) * (q.totient:ℝ)⁻¹ := by
  have hb : |C86N05.row S N (exceptionSet N) q| ≤ (region S N).card := by
    rcases (exceptionSet N).eq_empty_or_nonempty with h|⟨p,h⟩
    · simp [C86N05.row,h]
    obtain ⟨hp,ρ,hρ⟩ := mem_filter.mp h
    rw [C86N05.row,Product86.single hn hρ,inter_eq_right.mpr (singleton_subset_iff.mpr hp),
      sum_singleton]
    split
    · exact C86N05.proj_le S N p
    · simp
  rw [corrected,abs_div,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) q.totient),div_eq_mul_inv]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  linarith only [hb,abs_add_le ((region S N).card:ℝ) (C86N05.row S N (exceptionSet N) q),
    abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) (region S N).card)]

def shared (N m : ℕ) := m.primeFactors ∩ cutPrimes N
def primeLoss (N m : ℕ) := ∑ r ∈ shared N m, (r.totient:ℝ)⁻¹
def cost (N : ℕ) := 0.648042 * log N * ∑ x ∈ region S N, primeLoss N x.1

private theorem count_bad (hn : threshold ≤ N) (hs : S ⊆ Ioc (w N) N)
    (hw : weight N q ≠ 0) :
    ((region (bad S q) N).card:ℝ) ≤
      ∑ x ∈ region S N, ∑ r ∈ shared N x.1, if r ∣ q then (1:ℝ) else 0 := by
  have hsub : region (bad S q) N ⊆ region S N := by rw [bad_eq]; exact sdiff_subset
  rw [← mul_one ((region (bad S q) N).card:ℝ),← nsmul_eq_mul,← sum_const]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub
    (fun x _ _ => sum_nonneg fun r _ => by split <;> norm_num))
  refine sum_le_sum fun x hx => ?_
  obtain ⟨hm,hu⟩ := mem_sdiff.mp (mem_product.mp (mem_filter.mp hx).1).1
  have hnc : ¬ x.1.Coprime q := fun h => hu (mem_filter.mpr ⟨hm,h⟩)
  obtain ⟨r,pr,hr,hd⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnc
  have h0 : 0 < x.1 := (Nat.zero_le _).trans_lt (mem_Ioc.mp (hs hm)).1
  obtain ⟨hq,_,hf,_⟩ := A86N09.support hn hw
  have hq0 : 0 < q := (mem_Icc.mp (mem_filter.mp (mem_filter.mp hq).1).1).1
  have hj : r ∈ shared N x.1 := mem_inter.mpr ⟨Nat.mem_primeFactors.mpr ⟨pr,hr,h0.ne'⟩,
    hf (Nat.mem_primeFactors.mpr ⟨pr,hd,hq0.ne'⟩)⟩
  exact le_trans (le_of_eq (ite_eq_left hd).symm) (single_le_sum
    (f:=fun r => if r ∣ q then (1:ℝ) else 0) (fun _ _ => by split <;> norm_num) hj)

theorem paid_bad (hn : threshold ≤ N) (he : Even N) (hs : S ⊆ Ioc (w N) N) :
    (∑ q ∈ Product85.moduli N,
      |weight N q * corrected (bad S q) N (exceptionSet N) q|) ≤ cost S N := by
  let F := fun q r : ℕ => if r ∣ q then (q.totient:ℝ)⁻¹ else 0
  have hf (r : ℕ) (hr : 0 < r) : (∑ q ∈ Product85.moduli N, F q r) ≤
      0.324021 * log N * (r.totient:ℝ)⁻¹ := by
    unfold F
    rw [← sum_filter]
    refine le_trans ?_ (A78N12.multiple_phi hn he hr)
    exact sum_le_sum_of_subset_of_nonneg
      (fun _ h => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp h).1).1,(mem_filter.mp h).2⟩)
      (fun _ _ _ => by positivity)
  refine le_trans (b:=∑ q ∈ Product85.moduli N,
      2 * (∑ x ∈ region S N, ∑ r ∈ shared N x.1, F q r)) ?_ ?_
  · refine sum_le_sum fun q _ => ?_
    by_cases hw : weight N q = 0
    · rw [hw,zero_mul,abs_zero]
      exact mul_nonneg (by norm_num) (sum_nonneg fun _ _ => sum_nonneg fun _ _ => by
        unfold F; split <;> positivity)
    rw [abs_mul]
    refine (mul_le_of_le_one_left (abs_nonneg _) (A86N09.unit N q)).trans
      ((corrected_abs (bad S q) hn q).trans ?_)
    have hc := mul_le_mul_of_nonneg_right (count_bad S hn hs hw)
      (by positivity : 0 ≤ (q.totient:ℝ)⁻¹)
    simp only [sum_mul,ite_mul,one_mul,zero_mul] at hc
    unfold F
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hc (by norm_num)
  rw [← mul_sum,sum_comm]
  unfold cost primeLoss
  rw [show (0.648042:ℝ) = 2 * 0.324021 by norm_num,mul_assoc,mul_assoc,← mul_assoc (0.324021:ℝ)]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  rw [mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [sum_comm,mul_sum]
  exact sum_le_sum fun r hr => hf r (Nat.prime_of_mem_primeFactors (mem_inter.mp hr).1).pos

#print axioms distribution
#print axioms paid_bad

open A86N20 (coefficient)
open C86N05 (outputs rem pay_prime)
open A86N09 (z)
open A86N16 (divisorSum)

theorem switched_average (hn : threshold ≤ N) (he : Even N) (hs : S ⊆ Ioc (w N) N) :
    (∑ q ∈ Product85.moduli N, weight N q * ((onAP S N q).card:ℝ)) ≤
      (8.001617522 * CN N / log N) * (region S N).card + cost S N + H N / 10^102 := by
  have h : (∑ q ∈ Product85.moduli N, weight N q * ((onAP S N q).card:ℝ)) -
      (∑ q ∈ Product85.moduli N, weight N q * corrected S N (exceptionSet N) q) ≤
        H N / 10^102 + cost S N := by
    refine le_trans ?_ (add_le_add (distribution S hn he hs) (paid_bad S hn he hs))
    rw [← sum_sub_distrib,← sum_add_distrib]
    refine sum_le_sum fun q _ => ?_
    rw [corrected_split S hs q,show weight N q * ((onAP S N q).card:ℝ) -
        weight N q * (corrected (bad S q) N (exceptionSet N) q + induced S N q) =
      weight N q * (((onAP S N q).card:ℝ) - induced S N q) +
        -(weight N q * corrected (bad S q) N (exceptionSet N) q) by ring]
    exact add_le_add ((le_abs_self _).trans (by
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (A86N09.unit N q))) (neg_le_abs _)
  rw [C86N05.collect S,show coefficient N (weight N) 1 = A86N09.mass N from by
    simp [coefficient,A86N09.mass]] at h
  have hc : 0 ≤ CN N := by linarith only [Sector.cn N]
  have hl := log_natCast_nonneg N
  have hc' : 8.001617521 * CN N / log N + 8.001617521 * (1/10^40) * CN N / log N ≤
      8.001617522 * CN N / log N := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by linarith only [hc]) hl
  have h1 := mul_le_mul_of_nonneg_right ((add_le_add (A86N09.mass_bound hn he)
    (le_refl _)).trans hc') (Nat.cast_nonneg (α:=ℝ) (region S N).card)
  linarith only [h,h1,C86N05.exception_cost S hn he]

theorem switch_count_cost (hn : threshold ≤ N) (he : Even N) (hs : S ⊆ Ioc (w N) N) :
    ((outputs S N).card:ℝ) ≤ (8.001617522 * CN N / log N) * (region S N).card +
      cost S N + 3 * (H N / 10^100) := by
  let good := (region S N).filter fun x => (rem N x).Prime ∧ z N < rem N x
  have sub : outputs S N ⊆ range (z N+1) ∪ good.image (rem N) := by
    intro p hp
    obtain ⟨h,hp'⟩ := mem_filter.mp hp
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    rcases le_or_gt (rem N x) (z N) with hle|hlt
    · exact mem_union_left _ (mem_range.mpr (Nat.lt_succ_of_le hle))
    exact mem_union_right _ (mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,hp',hlt⟩,rfl⟩)
  have hcard := (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))
  rw [card_range] at hcard
  have hc := Nat.cast_le (α:=ℝ) |>.mpr hcard
  simp only [Nat.cast_add,Nat.cast_one] at hc
  have hg : (good.card:ℝ) ≤ ∑ x ∈ region S N, divisorSum N (weight N) (rem N x) := by
    rw [← mul_one (good.card:ℝ),← nsmul_eq_mul,← sum_const]
    refine (sum_le_sum (g:=fun x => divisorSum N (weight N) (rem N x)) ?_).trans
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => Product86.nonnegative hn _)
    intro x hx
    exact (pay_prime hn (mem_filter.mp hx).2.1 (mem_filter.mp hx).2.2).ge
  rw [C86N05.switch] at hg
  linarith only [hc,hg,switched_average S hn he hs,Product86.cutoff_small hn,P13.hpos (above hn)]

#print axioms switch_count_cost

open C86N05 (partners)
variable {m r : ℕ}

theorem region_card (hs : S ⊆ Ioc (w N) N) :
    ((region S N).card:ℝ) ≤ N * (1 + log N) := by
  have heq : (region S N).card = ∑ m ∈ S, (partners N m).card := by
    unfold region partners
    simp only [card_filter,sum_product]
  rw [heq,Nat.cast_sum]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (C86N05.reciprocal S N hs) (Nat.cast_nonneg _))
  rw [mul_sum]
  refine sum_le_sum fun m hm => ?_
  have hm0 : 0 < m := (Nat.zero_le _).trans_lt (mem_Ioc.mp (hs hm)).1
  have hsub : partners N m ⊆ Icc 1 (N/m) := by
    intro t ht
    obtain ⟨ht,h⟩ := mem_filter.mp ht
    exact mem_Icc.mpr ⟨(mem_filter.mp (mem_filter.mp ht).1).2.pos,
      (Nat.le_div_iff_mul_le hm0).mpr (by rwa [mul_comm])⟩
  have hc := card_le_card hsub
  rw [Nat.card_Icc] at hc
  rw [← div_eq_mul_inv,le_div_iff₀ (Nat.cast_pos.mpr hm0)]
  exact_mod_cast (Nat.le_div_iff_mul_le hm0).mp
    (show (partners N m).card ≤ N/m by simpa using hc)

private theorem shared_card (hm : m ∈ Ioc (w N) N) :
    ((shared N m).card:ℝ) ≤ 2 * log N := by
  have hm0 : 0 < m := (Nat.zero_le _).trans_lt (mem_Ioc.mp hm).1
  have h (r : ℕ) (hr : r ∈ shared N m) : r.Prime :=
    Nat.prime_of_mem_primeFactors (mem_inter.mp hr).1
  have h1 : (∏ r ∈ shared N m, r) ∣ m :=
    dvd_trans (prod_dvd_prod_of_subset _ _ _ inter_subset_left) (Nat.prod_primeFactors_dvd m)
  have h2 : (0:ℝ) < ∏ r ∈ shared N m, (r:ℝ) :=
    prod_pos (fun r hr => Nat.cast_pos.mpr (h r hr).pos)
  have h3 : ∑ r ∈ shared N m, log r ≤ log N := by
    rw [← log_prod (fun r hr => (Nat.cast_pos (α:=ℝ) |>.mpr (h r hr).pos).ne')]
    apply log_le_log h2
    rw [← Nat.cast_prod]
    exact Nat.cast_le.mpr ((Nat.le_of_dvd hm0 h1).trans (mem_Ioc.mp hm).2)
  have h4 : (∑ _r ∈ shared N m, (0.5:ℝ)) ≤ ∑ r ∈ shared N m, log r := by
    refine sum_le_sum fun r hr => ?_
    have h5 : (2:ℝ) ≤ r := by exact_mod_cast (h r hr).two_le
    linarith only [log_le_log (by norm_num : (0:ℝ) < 2) h5,log_two_gt_d9]
  rw [sum_const,nsmul_eq_mul] at h4
  linarith only [h3,h4]

theorem loss_le (hn : threshold ≤ N) (hm : m ∈ Ioc (w N) N)
    (hr : ∀ r ∈ shared N m, w N < r) :
    primeLoss N m ≤ 2 * log N * ((log N)^6)⁻¹ := by
  have hl : 1 ≤ log N := by linarith only [K15.huge hn]
  have hL : 0 < log N := by linarith only [hl]
  have hw : log N ^ 6 ≤ (w N:ℝ) := by
    refine le_trans ?_ (Nat.le_ceil _)
    unfold U
    calc
      log N ^ 6 ≤ log N ^ 16 := pow_le_pow_right₀ hl (by decide)
      _ ≤ (log N * (10^30 * log N ^ 7))^2 := by nlinarith only [pow_nonneg hL.le 16]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (shared_card hm) (by positivity))
  rw [← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun r h => inv_anti₀ (by positivity) ?_
  rw [Nat.totient_prime (Nat.prime_of_mem_primeFactors (mem_inter.mp h).1)]
  exact hw.trans (Nat.cast_le.mpr (by have := hr r h; omega))

theorem cost_small (hn : threshold ≤ N) (hs : S ⊆ Ioc (w N) N)
    (hr : ∀ m ∈ S, ∀ r ∈ shared N m, w N < r) :
    cost S N ≤ H N / 10^100 := by
  have hl : 0 < log N := by linarith only [K15.huge hn]
  have h := sum_le_sum (s := region S N) fun x hx =>
    loss_le hn (hs (mem_product.mp (mem_filter.mp hx).1).1)
      (hr x.1 (mem_product.mp (mem_filter.mp hx).1).1)
  rw [sum_const,nsmul_eq_mul] at h
  refine (mul_le_mul_of_nonneg_left (h.trans
    (mul_le_mul_of_nonneg_right (region_card S hs) (by positivity)))
    (by positivity : 0 ≤ 0.648042 * log N)).trans ?_
  have hm : 1.296084 * 10^100 * (1 + log N) ≤ CN N * log N ^ 2 := by
    have h1 : 10^240 * log N ≤ log N ^ 2 := by
      rw [sq]; exact mul_le_mul_of_nonneg_right (K15.huge hn) hl.le
    linarith only [h1,K15.huge hn,mul_le_mul_of_nonneg_right (Article169.A77N12.cn N)
      (sq_nonneg (log N))]
  unfold H
  field_simp
  linarith only [mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg (α:=ℝ) N)]

theorem switch_count (hn : threshold ≤ N) (he : Even N) (hs : S ⊆ Ioc (w N) N)
    (hr : ∀ m ∈ S, ∀ r ∈ shared N m, w N < r) :
    ((outputs S N).card:ℝ) ≤ (8.001617522 * CN N / log N) * (region S N).card +
      H N / 10^99 := by
  linarith only [switch_count_cost S hn he hs,cost_small S hn hs hr,P13.hpos (above hn)]

#print axioms cost_small
#print axioms switch_count

open V04 (size)
open private Article169.A81N07.stage_eq from A81N07

theorem large_side (hn : threshold ≤ N) {r : ℕ} (pr : r.Prime)
    (hr : 0.105 ≤ size N r) : w N < r := by
  by_contra! he
  have h := log_le_log (Nat.cast_pos.mpr pr.pos) (Nat.cast_le.mpr he)
  have hl : 0 < log N := by linarith only [K15.huge hn]
  linarith only [h,hl,(le_div_iff₀ hl).mp hr,Product85.w_upper hn]

/-- Any product from an actual free row has the necessary lower cutoff. -/
theorem free_factors (hn : threshold ≤ N) {p : ℕ} (hp : p ∈ Unified77.free N)
    (hd : m ∣ N-p) (r : ℕ) (hr : r ∈ shared N m) : w N < r := by
  have hv := (mem_inter.mp (Support77.clean hn hp)).1
  have ha : p ∈ A81N07.stage N := mem_filter.mpr ⟨hv,(mem_filter.mp hp).2⟩
  rw [Article169.A81N07.stage_eq,A78N02.stage] at ha
  obtain ⟨hr,hq⟩ := mem_inter.mp hr
  have hpr := Nat.prime_of_mem_primeFactors hr
  apply large_side hn hpr
  apply le_of_not_gt
  intro h
  exact (mem_filter.mp ha).2 r
    (mem_filter.mpr ⟨(mem_filter.mp hq).1,h,(mem_filter.mp hq).2.2⟩)
    (dvd_trans (Nat.dvd_of_mem_primeFactors hr) hd)

theorem switch_free (hn : threshold ≤ N) (he : Even N) (hs : S ⊆ Ioc (w N) N)
    (hf : ∀ m ∈ S, ∃ p ∈ Unified77.free N, m ∣ N-p) :
    ((outputs S N).card:ℝ) ≤ (8.001617522 * CN N / log N) * (region S N).card +
      H N / 10^99 := by
  apply switch_count S hn he hs
  intro m hm
  obtain ⟨p,hp,hd⟩ := hf m hm
  exact free_factors hn hp hd

#print axioms switch_free

section Boxes
open C86N05 (strip W strip_mass)
open private Article169.C86N05.image_le Article169.C86N05.tiny
  Article169.C86N05.thin_facts from C86N05
open private Article169.BG06.large from Route57.G06
open private Article169.C86N16.raw Article169.C86N16.peel_side
  Article169.C86N16.marked Article169.C86N16.split_pair Article169.C86N16.room from C86N16
open private Article169.A86N11.off_sub from A86N11
open B86N11 (thin)
open A85N11 (adjusted)
open A79N07 (others)
open Cut87 (bill)
variable {a b c e : ℝ} {s t p : ℕ}

/-- Rectangles for the two least primes. The lower prime may be below
the cutoff; the outer prime is treated by the asymmetric switch. -/
def box (N : ℕ) (a b c e : ℝ) :=
  (strip N a b ×ˢ strip N c e).filter fun x => x.1*x.2 ≤ N
def pairSet (N : ℕ) (a b c e : ℝ) :=
  (box N a b c e).image (fun x => x.1*x.2)
def area (a b c e : ℝ) := (b-a+1/10^14) * (e-c+1/10^14)

private theorem in_box {x : ℕ × ℕ} (hx : x ∈ box N a b c e) :
    x.1.Prime ∧ x.2.Prime ∧ a ≤ size N x.1 ∧ c ≤ size N x.2 ∧
      size N x.1 + size N x.2 ≤ b+e ∧ x.1*x.2 ≤ N := by
  obtain ⟨h,hN⟩ := mem_filter.mp hx
  obtain ⟨hr,hs⟩ := mem_product.mp h
  obtain ⟨hr,hl,hu⟩ := mem_filter.mp hr
  obtain ⟨hs,hl',hu'⟩ := mem_filter.mp hs
  exact ⟨(mem_filter.mp hr).2,(mem_filter.mp hs).2,hl,hl',add_le_add hu hu',hN⟩

theorem pair_range (hn : threshold ≤ N) (ha : 0.105 ≤ a) :
    pairSet N a b c e ⊆ Ioc (w N) N := by
  intro m hm
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hm
  obtain ⟨pr,ps,hr,_,_,hu⟩ := in_box hx
  exact mem_Ioc.mpr ⟨(large_side hn pr (ha.trans hr)).trans_le
    (Nat.le_mul_of_pos_right _ ps.pos),hu⟩

theorem pair_switch (hn : threshold ≤ N) (he : Even N) (ha : 0.105 ≤ a) (hc : 0.105 ≤ c) :
    ((outputs (pairSet N a b c e) N).card:ℝ) ≤
      (8.001617522 * CN N / log N) * (region (pairSet N a b c e) N).card + H N / 10^99 := by
  apply switch_count _ hn he (pair_range hn ha)
  intro m hm q hq
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hm
  obtain ⟨pr,ps,hr,hs,_⟩ := in_box hx
  obtain ⟨pq,hd,_⟩ := Nat.mem_primeFactors.mp (mem_inter.mp hq).1
  rcases pq.dvd_mul.mp hd with h|h
  · rw [(Nat.prime_dvd_prime_iff_eq pq pr).mp h]
    exact large_side hn pr (ha.trans hr)
  rw [(Nat.prime_dvd_prime_iff_eq pq ps).mp h]
  exact large_side hn ps (hc.trans hs)

theorem pair_mass (hn : threshold ≤ N) (ha : 0.105 ≤ a) (hab : a ≤ b)
    (hc : 0.105 ≤ c) (hce : c ≤ e) :
    a*c * (∑ m ∈ pairSet N a b c e, (m:ℝ)⁻¹) ≤ area a b c e := by
  have ha0 : 0 ≤ a := by linarith only [ha]
  have hc0 : 0 ≤ c := by linarith only [hc]
  refine le_trans (mul_le_mul_of_nonneg_left
    (Article169.C86N05.image_le (box N a b c e) (fun x => x.1*x.2)) (by positivity)) ?_
  rw [mul_sum]
  refine le_trans (b:=∑ x ∈ box N a b c e, W N x.1 * W N x.2) (sum_le_sum ?_) ?_
  · intro x hx
    obtain ⟨pr,ps,hr,hs,_⟩ := in_box hx
    rw [Nat.cast_mul,W,W,div_mul_div_comm,← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right (mul_le_mul hr hs hc0 (ha0.trans hr)) (by positivity)
  have hw (r : ℕ) : 0 ≤ W N r :=
    div_nonneg (div_nonneg (log_natCast_nonneg _) (log_natCast_nonneg _)) (Nat.cast_nonneg _)
  refine le_trans (sum_le_sum_of_subset_of_nonneg (show box N a b c e ⊆
    strip N a b ×ˢ strip N c e from filter_subset _ _) (fun x _ _ => mul_nonneg (hw _) (hw _))) ?_
  rw [sum_product]
  simp only [← mul_sum,← sum_mul]
  exact mul_le_mul (strip_mass hn (by linarith only [ha]) hab)
    (strip_mass hn (by linarith only [hc]) hce) (sum_nonneg fun _ _ => hw _)
    (by linarith only [hab])

private theorem partners_bound (hn : threshold ≤ N) (ha : 0.105 ≤ a) (hb : b+e ≤ 0.5882)
    (hm : m ∈ pairSet N a b c e) :
    ((partners N m).card:ℝ) ≤ (1.00002/(1-(b+e))) * ((N:ℝ)/log N) * (m:ℝ)⁻¹ := by
  have hN := lt_trans zero_lt_one (Article169.BG06.large hn)
  have hL := log_pos (Article169.BG06.large hn)
  have hm0 := (Nat.zero_le _).trans_lt (mem_Ioc.mp ((pair_range hn ha) hm)).1
  have hm' : 0 < (m:ℝ) := Nat.cast_pos.mpr hm0
  have he : log m ≤ (b+e) * log N := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hm
    obtain ⟨pr,ps,_,_,h,_⟩ := in_box hx
    rw [Nat.cast_mul,log_mul (Nat.cast_pos.mpr pr.pos).ne' (Nat.cast_pos.mpr ps.pos).ne']
    unfold size at h
    rw [← add_div] at h
    exact (div_le_iff₀ hL).mp h
  have ht : (1-(b+e)) * log N ≤ log ((N:ℝ)/m) := by
    rw [log_div hN.ne' hm'.ne']; linarith only [he]
  have hy : 10^38 ≤ log ((N:ℝ)/m) := by
    linarith only [K15.huge hn,ht,mul_le_mul_of_nonneg_right hb hL.le]
  have h2 : 2 ≤ (N:ℝ)/m := by
    linarith only [hy,log_le_sub_one_of_pos (div_pos hN hm')]
  have hp := A86N16.prime_count h2 hy (partners N m) (fun t ht => by
    obtain ⟨h,h'⟩ := mem_filter.mp ht
    refine ⟨(mem_filter.mp (mem_filter.mp h).1).2,(le_div_iff₀ hm').mpr ?_⟩
    rw [mul_comm]; exact_mod_cast h')
  have hpos : 0 < 1-(b+e) := by linarith only [hb]
  rw [show (1.00002/(1-(b+e))) * ((N:ℝ)/log N) * (m:ℝ)⁻¹ = ((1.00002/(1-(b+e)))*((N:ℝ)/m))/log N by ring,le_div_iff₀ hL,div_mul_eq_mul_div,le_div_iff₀ hpos]
  linarith only [mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α:=ℝ) (partners N m).card),
    hp,div_pos hN hm']

def density (a b c e : ℝ) := (8.001617522 * 1.00002) / ((1-(b+e))*a*c)

theorem pair_count (hn : threshold ≤ N) (he : Even N) (ha : 0.105 ≤ a)
    (hab : a ≤ b) (hl : 0.105 ≤ c) (hce : c ≤ e) (hb : b+e ≤ 0.5882) :
    ((outputs (pairSet N a b c e) N).card:ℝ) ≤
      (density a b c e * area a b c e + 1/10^99) * H N := by
  have ha0 : 0 < a := by linarith only [ha]
  have hc0 : 0 < c := by linarith only [hl]
  have hpos : 0 < 1-(b+e) := by linarith only [hb]
  have hd : 0 ≤ density a b c e := by unfold density; positivity
  have hc1 : 8.001617522 * 1.00002 = density a b c e * ((1-(b+e))*a*c) :=
    (div_mul_cancel₀ _ (by positivity : (1-(b+e))*a*c ≠ 0)).symm
  have hc : 0 ≤ CN N := by linarith only [Sector.cn N]
  have hL := log_pos (Article169.BG06.large hn)
  have heq : (region (pairSet N a b c e) N).card =
      ∑ m ∈ pairSet N a b c e, (partners N m).card := by
    unfold region partners
    simp only [card_filter,sum_product]
  have ht := sum_le_sum (s:=pairSet N a b c e) (fun _ hm => partners_bound hn ha hb hm)
  rw [← mul_sum,← Nat.cast_sum,← heq] at ht
  have h0 := mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 8.001617522 * CN N / log N)
  have h1 := pair_mass hn ha hab hl hce
  have h2 : 0 ≤ ∑ m ∈ pairSet N a b c e, (m:ℝ)⁻¹ := sum_nonneg (fun _ _ => by positivity)
  have hk : (8.001617522 * (1.00002/(1-(b+e)))) * (∑ m ∈ pairSet N a b c e, (m:ℝ)⁻¹) ≤ density a b c e * area a b c e := by
    have hpos : 0 < 1-(b+e) := by linarith only [hb]
    have hcoeff : 8.001617522 * (1.00002/(1-(b+e))) ≤ density a b c e * (a * c) := by
      rw [← mul_div_assoc,div_le_iff₀ hpos]
      linarith only [hc1]
    linarith only [mul_le_mul_of_nonneg_right hcoeff h2,mul_le_mul_of_nonneg_left h1 hd]
  have h3 : 8.001617522 * CN N / log N *
      ((region (pairSet N a b c e) N).card:ℝ) ≤ density a b c e * area a b c e * H N := by
    refine h0.trans (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hk (P13.hpos (above hn)).le))
    unfold H; ring
  linarith only [pair_switch (b:=b) (e:=e) hn he ha hl,h3]

def band (N : ℕ) (a b c e : ℝ) := (thin N).filter fun p =>
  ∃ r ∈ strip N a b, ∃ s ∈ strip N c e, ∃ t ∈ primes N, N-p = r*s*t

def quote (a b c e : ℝ) := (e-0.1165) * (density a b c e * area a b c e + 1/10^98)

theorem band_quote (hn : threshold ≤ N) (he : Even N) (ha : 0.105 ≤ a)
    (hab : a ≤ b) (hl : 0.16675 ≤ c) (hce : c ≤ e) (hb : b+e ≤ 0.5882) :
    bill N (band N a b c e) ≤ quote a b c e * H N := by
  let T := (Icc 1 ⌊Sector.tiny N⌋₊).image (fun n => N-n)
  have ht : (T.card:ℝ) ≤ H N / 10^150 := by
    have h : T.card ≤ ⌊Sector.tiny N⌋₊ := card_image_le.trans (by rw [Nat.card_Icc]; omega)
    exact (Nat.cast_le.mpr h).trans ((Nat.floor_le (by unfold Sector.tiny; positivity)).trans
      (Sector.tiny_bound hn))
  have hsub : band N a b c e ⊆ outputs (pairSet N a b c e) N ∪ T := by
    intro p hp
    obtain ⟨hp,r,hr,s,hs,t,ht',heq⟩ := mem_filter.mp hp
    have hp' := (Article169.C86N05.thin_facts hn hp).1
    have hpn := mem_range.mp (mem_filter.mp hp').1
    have hu := (add_le_add (mem_filter.mp hr).2.2 (mem_filter.mp hs).2.2).trans hb
    have pr := (mem_filter.mp (mem_filter.mp hr).1).2
    have ps := (mem_filter.mp (mem_filter.mp hs).1).2
    have pt := (mem_filter.mp ht').2
    rcases le_or_gt (log t) (0.41175 * log N) with h|h
    · have hlt : ((N-p:ℕ):ℝ) ≤ Sector.tiny N := by
        rw [heq]; exact Article169.C86N05.tiny hn pr ps pt hu h
      exact mem_union_right _ (mem_image.mpr ⟨N-p,mem_Icc.mpr ⟨Nat.sub_pos_of_lt hpn,
        Nat.le_floor hlt⟩,Nat.sub_sub_self hpn.le⟩)
    have hprod : r*s*t ≤ N := heq ▸ Nat.sub_le N p
    have hm : r*s ∈ pairSet N a b c e :=
      mem_image.mpr ⟨(r,s),mem_filter.mpr ⟨mem_product.mpr ⟨hr,hs⟩,
        (Nat.le_mul_of_pos_right _ pt.pos).trans hprod⟩,rfl⟩
    have hout : t ∈ OffDiagonal.outer N := mem_filter.mpr ⟨ht',h⟩
    exact mem_union_left _ (mem_filter.mpr ⟨mem_image.mpr
      ⟨(r*s,t),mem_filter.mpr ⟨mem_product.mpr ⟨hm,hout⟩,hprod⟩,by
        change N-r*s*t = p
        rw [← heq,Nat.sub_sub_self hpn.le]⟩,(mem_filter.mp hp').2⟩)
  have hcount : ((band N a b c e).card:ℝ) ≤
      (density a b c e * area a b c e + 1/10^98) * H N := by
    have hx := Nat.cast_le (α:=ℝ) |>.mpr ((card_le_card hsub).trans (card_union_le _ _))
    rw [Nat.cast_add] at hx
    linarith only [ht,hx,pair_count hn he ha hab (by linarith only [hl] : 0.105 ≤ c) hce hb,
      P13.hpos (above hn)]
  have hcost : bill N (band N a b c e) ≤ (e-0.1165) * (band N a b c e).card := by
    rw [bill,mul_comm,← nsmul_eq_mul,← sum_const]
    refine sum_le_sum fun p hp => ?_
    obtain ⟨hp,r,hr,s,hs,t,ht',heq⟩ := mem_filter.mp hp
    have ps := (mem_filter.mp (mem_filter.mp hs).1).2
    have pr := (mem_filter.mp (mem_filter.mp hr).1).2
    have pt := (mem_filter.mp ht').2
    have hq : s ∈ others N p := by
      refine mem_sdiff.mpr ⟨?_,fun h => ?_⟩
      · rw [heq]
        exact Nat.mem_primeFactors.mpr ⟨ps,dvd_mul_of_dvd_left (dvd_mul_left _ _) _,
          (Nat.mul_pos (Nat.mul_pos pr.pos ps.pos) pt.pos).ne'⟩
      linarith only [BQ03.off_size h,hl,(mem_filter.mp hs).2.1]
    have hpay := single_le_sum (f:=Base57.pay N) (fun _ _ => le_max_left _ _) hq
    have hmin : 0.2945 - size N s ≤ Base57.pay N s := le_max_right _ _
    linarith only [Article169.C86N16.raw hn hp,hpay,hmin,(mem_filter.mp hs).2.2]
  unfold quote
  rw [mul_assoc]
  exact hcost.trans (mul_le_mul_of_nonneg_left hcount (by linarith only [hl,hce]))

#print axioms pair_count
#print axioms band_quote

private theorem bill_mono {A B : Finset ℕ} (hs : A ⊆ B) (hb : B ⊆ thin N) :
    bill N A ≤ bill N B :=
  sum_le_sum_of_subset_of_nonneg hs (fun _ hp _ => (mem_filter.mp (mem_filter.mp (hb hp)).1).2.le)

private theorem split_left (N : ℕ) (a b c e x : ℝ) :
    bill N (band N a b c e) ≤ bill N (band N a x c e) + bill N (band N x b c e) := by
  refine (Cut87.cut N _ _ (show band N x b c e ⊆ thin N from filter_subset _ _)).trans
    (add_le_add (bill_mono ?_ (filter_subset _ _)) le_rfl)
  intro p hp
  obtain ⟨hp,hno⟩ := mem_sdiff.mp hp
  obtain ⟨hp,r,hr,hs⟩ := mem_filter.mp hp
  obtain ⟨hr,ha,hb⟩ := mem_filter.mp hr
  have hx : size N r ≤ x := le_of_not_gt fun h =>
    hno (mem_filter.mpr ⟨hp,r,mem_filter.mpr ⟨hr,h.le,hb⟩,hs⟩)
  exact mem_filter.mpr ⟨hp,r,mem_filter.mpr ⟨hr,ha,hx⟩,hs⟩

private theorem split_right (N : ℕ) (a b c e x : ℝ) :
    bill N (band N a b c e) ≤ bill N (band N a b c x) + bill N (band N a b x e) := by
  refine (Cut87.cut N _ _ (show band N a b x e ⊆ thin N from filter_subset _ _)).trans
    (add_le_add (bill_mono ?_ (filter_subset _ _)) le_rfl)
  intro p hp
  obtain ⟨hp,hno⟩ := mem_sdiff.mp hp
  obtain ⟨hp,r,hr,s,hs,ht⟩ := mem_filter.mp hp
  obtain ⟨hs,hc,he⟩ := mem_filter.mp hs
  have hx : size N s ≤ x := le_of_not_gt fun h =>
    hno (mem_filter.mpr ⟨hp,r,hr,s,mem_filter.mpr ⟨hs,h.le,he⟩,ht⟩)
  exact mem_filter.mpr ⟨hp,r,hr,s,mem_filter.mpr ⟨hs,hc,hx⟩,ht⟩

def mesh (f : ℝ → ℝ → ℝ) : ℕ → ℝ → ℝ → ℝ
  | 0, a, b => f a b
  | i+1, a, b => mesh f i a ((a+b)/2) + mesh f i ((a+b)/2) b

private theorem subdivide (F f : ℝ → ℝ → ℝ) (h : ∀ a b x, F a b ≤ F a x + F x b)
    (hab : a ≤ b) (h0 : ∀ x y, a ≤ x → x ≤ y → y ≤ b → F x y ≤ f x y * H N)
    (i : ℕ) : F a b ≤ mesh f i a b * H N := by
  induction i generalizing a b with
  | zero => exact h0 a b le_rfl hab le_rfl
  | succ i ih =>
    rw [mesh,add_mul]
    refine (h a b ((a+b)/2)).trans (add_le_add (ih (by linarith only [hab]) ?_)
      (ih (by linarith only [hab]) ?_))
    · exact fun x y hx hxy hy => h0 x y hx hxy (by linarith only [hy,hab])
    exact fun x y hx hxy hy => h0 x y (by linarith only [hx,hab]) hxy hy

def grid (i j : ℕ) (a b c e : ℝ) := mesh (fun x y => mesh (quote x y) j c e) i a b

theorem grid_bound (hn : threshold ≤ N) (he : Even N) (ha : 0.105 ≤ a)
    (hab : a ≤ b) (hl : 0.16675 ≤ c) (hce : c ≤ e) (hb : b+e ≤ 0.5882) (i j : ℕ) :
    bill N (band N a b c e) ≤ grid i j a b c e * H N := by
  refine subdivide (fun x y => bill N (band N x y c e))
    (fun x y => mesh (quote x y) j c e) (fun x y => split_left N x y c e) hab ?_ i
  intro x y hx hxy hy
  refine subdivide (fun u v => bill N (band N x y u v))
    (quote x y) (split_right N x y) hce ?_ j
  exact fun u v hu huv hv => band_quote hn he (ha.trans hx) hxy (hl.trans hu) huv
    ((add_le_add hy hv).trans hb)

set_option maxHeartbeats 36000000 in
theorem grid_price : grid 3 4 0.105 0.1345 0.16675 0.222 ≤ 0.066845193 := by
  norm_num [grid,mesh,quote,area,density]

#print axioms grid_bound
#print axioms grid_price

/-- The actual rank-three rows with one low label, selected by the
smaller of the other two prime factors. -/
def sector (N : ℕ) (e : ℝ) := (thin N).filter fun p =>
  Base60.b N p = 1 ∧ (N-p).primeFactorsList.length = 3 ∧
    ∃ q ∈ others N p, size N q ≤ e

theorem sector_sub (hn : threshold ≤ N) (e : ℝ) :
    sector N e ⊆ band N 0.105 0.1345 0.16675 e := by
  intro p hp
  obtain ⟨hp,hb,h3,q,hq,hq'⟩ := mem_filter.mp hp
  obtain ⟨r,hr0,hr,hprod,_⟩ := Article169.C86N16.peel_side hn hp
  obtain ⟨hr,hl,hu⟩ := hr.resolve_left (fun h => Nat.one_ne_zero (hb.symm.trans (hr0.mp h)))
  have hlive := (mem_filter.mp hp).1
  have hc := Support77.clean hn (mem_filter.mp hlive).1
  have hsub := Article169.A86N11.off_sub hn hlive
  have hcard : (others N p).card = 2 := by
    have hi := BQ01.card (mem_inter.mp hc).1
    rw [others,card_sdiff_of_subset hsub,(BG19.clean_sizes hc).1]
    omega
  obtain ⟨s,t,hst,heq⟩ := Article169.C86N16.split_pair hcard
  have hs : s ∈ others N p := by rw [heq]; simp
  have ht : t ∈ others N p := by rw [heq]; simp
  obtain ⟨hs',_,hslo⟩ := Article169.C86N16.marked hn hp hs
  have ht' := (Article169.C86N16.marked hn hp ht).1
  have hsq : s ≤ q := by
    rw [heq] at hq
    rcases mem_insert.mp hq with h|h
    · exact h.ge
    exact hst.le.trans (mem_singleton.mp h).ge
  have hs1 : size N s ≤ e :=
    (div_le_div_of_nonneg_right (log_le_log (Nat.cast_pos.mpr (mem_filter.mp hs').2.pos)
      (Nat.cast_le.mpr hsq)) (log_natCast_nonneg N)).trans hq'
  refine mem_filter.mpr ⟨hp,r,mem_filter.mpr ⟨hr,hl,hu.le⟩,
    s,mem_filter.mpr ⟨hs',hslo hb,hs1⟩,t,ht',?_⟩
  have hsf := (Cover78.geometry hn (Article169.C86N16.room hn hp)).2.1
  have h := prod_sdiff (f:=fun z : ℕ => z) hsub
  rw [Nat.prod_primeFactors_of_squarefree hsf,hprod] at h
  change (∏ z ∈ others N p, z) * r = N-p at h
  rw [heq,prod_pair hst.ne] at h
  rw [← h]
  ring

theorem sector_bound (hn : threshold ≤ N) (he : Even N) :
    bill N (sector N 0.222) ≤ 0.066845193 * H N := by
  refine (bill_mono (sector_sub hn 0.222) (filter_subset _ _)).trans ?_
  exact (grid_bound hn he le_rfl (by norm_num) le_rfl (by norm_num)
    (by norm_num) 3 4).trans (mul_le_mul_of_nonneg_right grid_price (P13.hpos (above hn)).le)

def paidRows (N : ℕ) := Panel87.remaining N ∩ sector N 0.222
def rest (N : ℕ) := Panel87.remaining N \ paidRows N
def saving (N : ℕ) := 0.066845193 * H N - bill N (paidRows N)

theorem saving_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ saving N :=
  sub_nonneg.mpr ((bill_mono inter_subset_right (filter_subset _ _)).trans (sector_bound hn he))

theorem panel (hn : threshold ≤ N) (he : Even N) :
    0.153974566868324178 * H N + Panel87.credit N + saving N <
      bill N (rest N) + 0.178 * Close86.gap N := by
  have h := Panel87.bound hn he
  unfold saving rest bill
  unfold bill at h
  rw [sum_sdiff_eq_sub (show paidRows N ⊆ Panel87.remaining N from inter_subset_left)]
  linarith only [h]

theorem remainder_shape (hn : threshold ≤ N) (hp : p ∈ rest N)
    (hb : Base60.b N p = 1) (h3 : (N-p).primeFactorsList.length = 3) :
    ∀ q ∈ others N p, 0.222 < size N q := by
  obtain ⟨hp,hnp⟩ := mem_sdiff.mp hp
  obtain ⟨hl,hu,_⟩ := Panel87.shape hn hp
  have ht : p ∈ thin N := mem_filter.mpr ⟨hl,by omega⟩
  intro q hq
  exact lt_of_not_ge fun hx =>
    hnp (mem_inter.mpr ⟨hp,mem_filter.mpr ⟨ht,hb,h3,q,hq,hx⟩⟩)

#print axioms sector_sub
#print axioms sector_bound
#print axioms saving_nn
#print axioms panel
#print axioms remainder_shape
end Boxes
end Article169.A88N07
