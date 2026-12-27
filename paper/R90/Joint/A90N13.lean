import B89N07
import B89N17
import B89N19
import Tight89
import Fine89
import B89N13

/-! Keep the exact off-diagonal count through both signed row estimates. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000
open scoped Classical
namespace Article169.A90N13
open Finset Real
open Reduce88 (survivor)
open A88N04 (three)
open B89N05 (composites waste)
open B89N13 (units)
open Close86 (gap)
open Tight89 (extra)
variable {N p : ℕ}

def badRows (N : ℕ) := (primes N).filter fun p => Bad b170 (N-p)
def compositeRows (N : ℕ) := (composites N).image fun x => N - x.1 * x.2

theorem composite_nonprime (hp : p ∈ compositeRows N) : ¬ p.Prime := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
  obtain ⟨hr,hs⟩ := mem_sdiff.mp (mem_filter.mp hx).1
  exact fun h => hs (mem_filter.mpr ⟨hr,h⟩)

theorem disjoint_bad (N : ℕ) : Disjoint (compositeRows N) (badRows N) := by
  exact disjoint_left.mpr fun _ h k => composite_nonprime h (mem_filter.mp (mem_filter.mp k).1).2

def bonus (N : ℕ) := units N + (500/89) * (extra N + A88N02.markedLate N +
    A88N14.unusedError N) + (Band59.short N).card + A88N14.saved N + A79N13.anchorErr N +
    (500/89)*0.990218174059049758*(H N / log N)

theorem bonus_ge (hn : threshold ≤ N) (he : Even N) :
    500 * extra N / 89 + 2 * A78N17.plus00 N ≤ bonus N := by
  have hm : 0 ≤ A88N02.markedLate N :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => BG01.pay_nonneg _ _
  have hc : 0 ≤ A88N02.mixedPairs N := sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hs : 0 ≤ B89N13.sideExcess N := sum_nonneg fun _ _ => Nat.cast_nonneg _
  unfold bonus units
  linarith only [hm,hc,hs,Nat.cast_nonneg (α:=ℝ) (B89N13.light N).card,
    A88N14.unused_nn N,A88N14.saved_nn hn he,A79N13.anchorErr_nonneg N,
    Nat.cast_nonneg (α:=ℝ) (Band59.short N).card,
    div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)]


open Cut87 (bill)
open B89N17 (fringe)
open private Article169.C86N02.rate_nn from C86N02

/-- The fringe is charged only after the long-product cut. The peak is
absorbed by the same quartic estimate, without a second peak budget. -/
theorem triples (hn : threshold ≤ N) (he : Even N) :
    0.1733974342736 * H N + extra N < Bill88.net N (three N) + 0.178 * gap N := by
  have hs : fringe N ⊆ B86N11.thin N :=
    fun _ hp => (mem_filter.mp (mem_filter.mp (mem_inter.mp hp).2).1).1
  have hx : bill N (Cut87.tailRows N 39000) ≤ bill N (Panel87.middle N) + bill N (fringe N) := by
    have h := Cut87.cut N (Cut87.tailRows N 39000) _ hs
    rw [show Cut87.tailRows N 39000 \ fringe N = Panel87.middle N by
      ext p; simp [fringe,Panel87.middle]] at h
    exact h
  have hi : bill N (Panel87.middle N) ≤ bill N (Panel87.remaining N) +
      bill N (C86N10.core N 0.2945) := Cut87.cut N _ _ (filter_subset _ _)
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
  have hl := Tight89.lower hn he
  unfold Close87.left at hl
  unfold Bill88.net Bill88.reserve
  linarith only [hl,B89N17.fringe_bill hn he,h2,hx,hi,hr,hp',B89N05.Triangle.central hn he,
    B89N17.separate hn,A88N04.quartic hn he]

def prefixRefund (N : ℕ) := (500/89) * B89N07.surplus N (Prefix88.active N 350000)

theorem prefix_nn (hn : threshold ≤ N) : 0 ≤ prefixRefund N :=
  mul_nonneg (by norm_num) ((B89N07.rebate_nn N _).trans (B89N07.rebate_le hn _))

theorem core_price (hn : threshold ≤ N) (he : Even N) :
    0.096318130382213939 * H N + extra N + 0.178 * prefixRefund N <
      Bill88.net N (survivor N) + 0.178 * gap N := by
  have hs : Prefix88.cut N 350000 ⊆ B86N11.thin N :=
    Subset.trans (filter_subset _ _) (filter_subset _ _)
  have h : bill N (three N) ≤ bill N (survivor N) + bill N (Prefix88.cut N 350000) :=
    Cut87.cut N _ _ hs
  have ht := triples hn he
  unfold Bill88.net at ht ⊢
  unfold prefixRefund
  linarith only [h,ht,B89N07.prepaid hn he]

theorem surplus (N : ℕ) :
    A88N02.markedLate N + 0.178 * A88N02.mixedPairs N + 0.178 * B89N13.sideExcess N ≤
      B89N19.surplus N := by
  rw [A88N02.markedLate,A88N02.mixedPairs,B89N13.sideExcess,B89N19.surplus,
    sum_filter,sum_filter,sum_filter,mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun p _ => ?_
  unfold B89N19.extra
  by_cases hu : A81N07.u N p = 0
  · rw [ite_eq_left hu,ite_eq_left hu,ite_eq_right (show ¬1 ≤ A81N07.u N p by omega),
      ite_eq_right (show ¬1 ≤ A81N07.u N p by omega)]
    by_cases hb : 1 ≤ (Base60.b N p).choose 2
    · rw [Nat.cast_sub hb,Nat.cast_one]
      refine le_trans ?_ (le_max_left _ _)
      have hL : 0 ≤ C86N02.latePay N p := sum_nonneg fun _ _ => BG01.pay_nonneg _ _
      linarith only [hL]
    rw [Nat.sub_eq_zero_of_le (by omega : (Base60.b N p).choose 2 ≤ 1),Nat.cast_zero,
      mul_zero,zero_add,zero_add]
    exact le_max_right _ _
  rw [ite_eq_right hu,ite_eq_right hu,ite_eq_left (show 1 ≤ A81N07.u N p by omega),
    ite_eq_left (show 1 ≤ A81N07.u N p by omega),mul_zero,add_zero,sub_zero]
  exact le_max_left _ _

def sideReturn (N : ℕ) :=
  B89N19.stagePairs N + (500/89) * (B89N19.surplus N - A88N02.markedLate N -
    0.178 * (A88N02.mixedPairs N + B89N13.sideExcess N) + 0.0115 * Fine66.cube N 2)

theorem side_nn (N : ℕ) : 0 ≤ sideReturn N := by
  have hs : 0 ≤ B89N19.stagePairs N := sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hc : 0 ≤ Fine66.cube N 2 := sum_nonneg fun _ _ => Nat.cast_nonneg _
  unfold sideReturn
  linarith only [hs,hc,surplus N]

def earned (N : ℕ) := bonus N + sideReturn N

theorem reserve (hn : threshold ≤ N) (he : Even N) :
    (0.00038848955233160 + 0.00013898422389 + 0.178 * 2.854462295816931) * H N +
    0.178 * earned N < Bill88.reserve N + extra N + 0.178 * (OffDiagonal.count N:ℝ) := by
  have h := A88N14.credit hn
  unfold A88N14.reserve Balance87.productSlack at h
  have hf := B89N19.refund hn he
  unfold B89N19.kept A88N19.exterior at hf
  have hd : 0 ≤ ∑ p ∈ A81N07.stage N \ Unified77.free N, C86N02.debit N p :=
    sum_nonneg fun _ _ => sum_nonneg fun _ hq => Article169.C86N02.rate_nn hn (mem_filter.mp hq).1
  unfold earned bonus units sideReturn Bill88.reserve Panel87.credit
  linarith only [h,hf,hd,B89N13.earned_lower hn he,
    div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)]

theorem joint (hn : threshold ≤ N) (he : Even N) :
    3.398538723673310432 * H N + earned N + prefixRefund N <
      ((survivor N).card:ℝ) + OffDiagonal.count N + gap N ∧
    3.831568520815928752 * H N + earned N <
      ((three N).card:ℝ) + OffDiagonal.count N + gap N := by
  have hs : three N ⊆ Panel87.remaining N := filter_subset _ _
  have ht : survivor N ⊆ Panel87.remaining N := Subset.trans sdiff_subset hs
  have h := triples hn he
  have h' := core_price hn he
  unfold Bill88.net at h h'
  constructor
  · linarith only [h',reserve hn he,Reduce88.subset_price hn ht,P13.hpos (above hn)]
  · linarith only [h,reserve hn he,Reduce88.subset_price hn hs,P13.hpos (above hn)]


theorem density (hn : threshold ≤ N) (he : Even N) :
    0.544641612673310432 * H N + earned N + waste N / 2 <
      ((survivor N).card:ℝ) + gap N ∧
    0.977671409815928752 * H N + earned N + waste N / 2 <
      ((three N).card:ℝ) + gap N := by
  obtain ⟨hs,ht⟩ := joint hn he
  have h := B89N05.off_with_refund hn he
  constructor <;> linarith only [hs,ht,h,prefix_nn hn]

theorem obstruction (hn : threshold ≤ N) (he : Even N)
    (hd : (D b170 N:ℝ) ≤ (3439258:ℝ)/10^12 * H N) :
    0.544641612673310432 * H N + Tight89.due N < ((survivor N).card:ℝ) ∧
    0.977671409815928752 * H N + Tight89.due N < ((three N).card:ℝ) := by
  have hg : gap N ≤ 0 := sub_nonpos.mpr hd
  obtain ⟨hs,ht⟩ := density hn he
  unfold Tight89.due
  unfold earned at hs ht
  constructor <;> linarith only [hs,ht,hg,bonus_ge hn he,side_nn N,B89N05.paid_composites hn]

#print axioms obstruction
#print axioms joint
#print axioms disjoint_bad

/-- Structural rows are distinct prime values, even before any averaging. -/
theorem three_prime (hn : threshold ≤ N) (ht : p ∈ three N) : p.Prime := by
  have hl := (Panel87.shape hn (mem_filter.mp ht).1).1
  obtain ⟨hv,hc⟩ := mem_inter.mp (Support77.clean hn (mem_filter.mp hl).1)
  exact (Exceptions.conditions hc (mem_filter.mp hv).2).1

theorem disjoint_three (N : ℕ) : Disjoint (three N) (badRows N) := by
  apply disjoint_left.mpr
  intro p ht hp
  have h3 : (N-p).primeFactorsList.length = 3 := (mem_filter.mp ht).2
  obtain ⟨_,r,q,hr,hq,_,e,_⟩ := mem_filter.mp hp
  rw [e,(Nat.perm_primeFactorsList_mul hr.ne_zero hq.ne_zero).length_eq] at h3
  simp [Nat.primeFactorsList_prime hr,Nat.primeFactorsList_prime hq] at h3

private theorem ordered_unique {r q s t : ℕ} (hr : r.Prime) (hq : q.Prime)
    (hs : s.Prime) (ht : t.Prime) (hrq : r ≤ q) (hst : s ≤ t)
    (e : r*q = s*t) : (r,q) = (s,t) := by
  have hrs : r = s := by
    apply le_antisymm
    · have hd : s ∣ r*q := e.symm ▸ dvd_mul_right s t
      rcases hs.dvd_mul.mp hd with h|h
      · exact ((Nat.prime_dvd_prime_iff_eq hs hr).mp h).symm.le
      exact hrq.trans ((Nat.prime_dvd_prime_iff_eq hs hq).mp h).symm.le
    have hd : r ∣ s*t := e ▸ dvd_mul_right r q
    rcases hr.dvd_mul.mp hd with h|h
    · exact ((Nat.prime_dvd_prime_iff_eq hr hs).mp h).symm.le
    exact hst.trans ((Nat.prime_dvd_prime_iff_eq hr ht).mp h).symm.le
  subst s
  exact Prod.ext rfl (Nat.mul_left_cancel hr.pos e)

def highPairs (N : ℕ) := (Q02.pairs N).filter fun x => x.1 < x.2
def high (N : ℕ) := (highPairs N).image (C86N05.rem N)

theorem high_card (N : ℕ) : (high N).card = OffDiagonal.count N := by
  refine Eq.trans (card_image_of_injOn ?_) (Q16.offDiag_card N)
  rintro ⟨r,q⟩ hx ⟨s,t⟩ hy e
  obtain ⟨hx,hrq,hu,_⟩ := mem_filter.mp (mem_filter.mp hx).1
  obtain ⟨hy,hst,hv,_⟩ := mem_filter.mp (mem_filter.mp hy).1
  obtain ⟨hr,hq⟩ := mem_product.mp hx
  obtain ⟨hs,ht⟩ := mem_product.mp hy
  change N-r*q = N-s*t at e
  change r*q < N at hu
  change s*t < N at hv
  exact ordered_unique (mem_filter.mp hr).2 (mem_filter.mp hq).2 (mem_filter.mp hs).2
    (mem_filter.mp ht).2 hrq hst (by omega)

theorem high_sub (N : ℕ) : high N ⊆ badRows N := by
  intro p hp
  obtain ⟨⟨r,q⟩,hx,rfl⟩ := mem_image.mp hp
  obtain ⟨hx,hrq,hu,pr,hbad,_⟩ := mem_filter.mp (mem_filter.mp hx).1
  obtain ⟨hr,hq⟩ := mem_product.mp hx
  have hr' : r.Prime := (mem_filter.mp hr).2
  have hq' : q.Prime := (mem_filter.mp hq).2
  change r*q < N at hu
  have hlo := Nat.mul_pos hr'.pos hq'.pos
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (show N-r*q < N by omega),pr⟩,
    r,q,hr',hq',hrq,?_,hbad⟩
  exact Nat.sub_sub_self hu.le

theorem off_le (N : ℕ) : OffDiagonal.count N ≤ B b170 N :=
  (high_card N).symm.trans_le (card_le_card (high_sub N))

def kernel (N : ℕ) := survivor N ∪ high N
def fullKernel (N : ℕ) := three N ∪ high N

theorem kernel_card (N : ℕ) :
    (kernel N).card = (survivor N).card + OffDiagonal.count N ∧
    (fullKernel N).card = (three N).card + OffDiagonal.count N := by
  have ht := (disjoint_three N).mono_right (high_sub N)
  have hs : survivor N ⊆ three N := sdiff_subset
  rw [kernel,fullKernel,card_union_of_disjoint (ht.mono_left hs),card_union_of_disjoint ht,
    high_card]
  exact ⟨rfl,rfl⟩

theorem disjoint_kernel (hn : threshold ≤ N) : Disjoint (compositeRows N) (fullKernel N) := by
  apply disjoint_left.mpr
  intro p hc hk
  rcases mem_union.mp hk with ht|hh
  · exact composite_nonprime hc (three_prime hn ht)
  exact disjoint_left.mp (disjoint_bad N) hc (high_sub N hh)

theorem kernel_density (hn : threshold ≤ N) (he : Even N) :
    3.398538723673310432 * H N + earned N + prefixRefund N < ((kernel N).card:ℝ) + gap N ∧
    3.831568520815928752 * H N + earned N < ((fullKernel N).card:ℝ) + gap N := by
  rw [(kernel_card N).1,(kernel_card N).2,Nat.cast_add,Nat.cast_add]
  exact joint hn he

theorem log_bad :
    log ((1-0.41176401384)/0.41176401384) ≤ 0.356677801085739 := by
  have h := Real.sum_range_sub_log_div_le (x := 1-2*0.41176401384) (by norm_num) 12
  norm_num [sum_range_succ] at h ⊢
  linarith only [(abs_le.mp h).2]

#print axioms high_card
#print axioms disjoint_kernel
#print axioms kernel_density


open A88N05 (abovePrimes region survivors)
open B89N05 (payment weight z cutPrimes)
open B89N05.Flex (eligible Compatible)
open C86N05 (rem)
open GoldbachBelowTwo.Sieve GoldbachBelowTwo.Sieve.Linear GoldbachBelowTwo.Lower170
  GoldbachBelowTwo.Lower170.Wire
open private Article169.B89N05.Flex.small_pairs from B89N05

def inner (N : ℕ) (a : ℝ) := composites N ∩ region (abovePrimes N a) (abovePrimes N a) N

/-- Use the paired Euler estimate at the exact exponent 0.499998.
The modulus family stays that of B89N05 throughout. -/
theorem mass_bound (hn : threshold ≤ N) (he : Even N) :
    B89N05.mass N ≤ 8.00003200012800053 * CN N / log N := by
  have hN : (1:ℝ) < N := by exact_mod_cast (above hn)
  have hp := zero_lt_one.trans hN
  have hl := log_pos hN
  have heq : log (Kernel53.level N 0.166666 (B89N05.radius N)) /
      log (Core53.z N 0.166666) = 0.499998/0.166666 := by
    rw [B89N05.level_eq hn,B89N05.radius,Core53.z,log_rpow hp,log_rpow hp,
      mul_div_mul_right _ _ hl.ne']
  have hf : Kernel53.factor true N 0.166666 (B89N05.radius N) * 0.499998 ≤
      cBuchstab * 0.166666 + 1 / 10^22 := by
    have hε := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 10^22)
      (pow_le_pow_right₀ (by norm_num) (by decide : 22 ≤ 9995))
    simp only [Kernel53.factor,ite_true,heq]
    rw [buchstabF_on_zero_three _ (by norm_num) (by norm_num), S12.preGen_error,
      add_mul,div_div_eq_mul_div,div_mul_cancel₀ _ (by norm_num : (0.499998:ℝ) ≠ 0)]
    exact add_le_add le_rfl ((mul_le_mul_of_nonneg_right hε (by norm_num : (0:ℝ) ≤ 0.499998)).trans (by norm_num))
  have hc : 0 ≤ CN N := by linarith only [Sector.cn N]
  have hd := (BD10.density_upper hn he (by norm_num : (0.01:ℝ) ≤ 0.166666) (by norm_num)).trans
    (mul_le_mul_of_nonneg_right (by norm_num : (1.12291902:ℝ)/0.166666 ≤ 113) hc)
  have hs := A86N10.paired_density hn he (by norm_num : (0.01:ℝ) ≤ 0.166666) (by norm_num)
  have ht := mul_le_mul_of_nonneg_left hf (Sift.positive_density he 0.166666).le
  rw [B89N05.mass_eq hn]
  refine (BL05.upper_density hn he (by norm_num : (0:ℝ) < 0.166666) (B89N05.radius N)).2.trans ?_
  apply (le_div_iff₀ hl).mpr
  linarith only [mul_le_mul_of_nonneg_right ht hl.le,hd,hs,hc]

theorem switched (S : Finset ℕ) (hn : threshold ≤ N) (he : Even N)
    (hb : A88N05.PrimeBand S N) (hr : S ⊆ Ioc (Product85.w N) N) (hc : Compatible S S N) :
    (∑ p ∈ region S S N, payment N (weight N) p) ≤
      ((8.00003200012800053 + 8.000033195 * (1/10^40)) * CN N / log N) *
        (region S S N).card + H N / 10^241 := by
  have h : (∑ p ∈ region S S N, payment N (weight N) p) ≤
      (∑ q ∈ B89N05.moduli N, weight N q * A88N05.corrected S S N (Product86.exceptionSet N) q) +
      H N / 10^241 := by
    unfold payment
    rw [sum_comm]
    refine le_trans ?_ (add_le_add le_rfl (B89N05.Flex.distribution S S hn hb hr hc he))
    rw [← sum_add_distrib]
    refine sum_le_sum fun q _ => ?_
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    change ((A88N05.onAP S S N q).card:ℝ) * weight N q ≤ _
    rw [← abs_mul]
    linarith only [le_abs_self (weight N q * (((A88N05.onAP S S N q).card:ℝ) -
      A88N05.corrected S S N (Product86.exceptionSet N) q))]
  rw [B89N05.Flex.collect] at h
  refine h.trans (add_le_add ?_ le_rfl)
  rw [add_mul,add_div,add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_right (mass_bound hn he) (Nat.cast_nonneg _))
    (B89N05.Flex.exceptional_cost S S hn he)

#print axioms mass_bound

/-- Retain the part of the composite refund actually inside the smaller box.
The original switch and this one are alternatives. -/
theorem switch_refund (hn : threshold ≤ N) (he : Even N)
    {a : ℝ} (ha : 0.41175 ≤ a) (hu : a ≤ 0.5) :
    ((survivors (abovePrimes N a) (abovePrimes N a) N).card:ℝ) + (inner N a).card ≤
      ((8.00003200012800053 + 8.000033195 * (1/10^40)) *
      (2 * log ((1-a)/a) + 90 / log N) + 1/10^99) * H N := by
  let S := abovePrimes N a
  have hb : A88N05.PrimeBand S N := A88N05.band_above hn (by linarith only [ha])
  have hx : ∀ t ∈ S, Product85.w N < t ∧ ∀ q, weight N q ≠ 0 → t.Coprime q := by
    intro t ht
    have hN := zero_lt_one.trans (show (1:ℝ) < N by exact_mod_cast (above hn))
    have h := log_le_log (rpow_pos_of_pos hN _) (Fine89.prime_cut hn ha ht)
    rw [log_rpow hN] at h
    exact eligible hn (hb.point t ht).1 h
  have hr : S ⊆ Ioc (Product85.w N) N := fun t ht =>
    mem_Ioc.mpr ⟨(hx t ht).1,(hb.point t ht).2.1⟩
  have hc : Compatible S S N := fun q hq =>
    ⟨fun m hm => (hx m hm).2 q hq,fun t ht => (hx t ht).2 q hq⟩
  let good := (survivors S S N).filter fun x => ¬ rem N x ≤ z N
  have hd : Disjoint good (inner N a) := by
    apply disjoint_left.mpr
    intro x hg hi
    have h := (mem_inter.mp hi).1
    have hy : rem N x ∈ compositeRows N := mem_image.mpr ⟨x,h,rfl⟩
    exact composite_nonprime hy (mem_filter.mp (mem_filter.mp hg).1).2
  have hsub : good ∪ inner N a ⊆ region S S N := union_subset
    (Subset.trans (filter_subset _ _) (filter_subset _ _)) inter_subset_right
  have hg : ((good ∪ inner N a).card:ℝ) ≤ ∑ x ∈ region S S N, payment N (weight N) x := by
    rw [← mul_one ((good ∪ inner N a).card:ℝ),← nsmul_eq_mul,← sum_const]
    refine (sum_le_sum (g:=payment N (weight N)) ?_).trans
      (sum_le_sum_of_subset_of_nonneg hsub fun _ hh _ =>
        le_trans (by unfold siftInd; split <;> norm_num) (B89N05.Flex.dominates S S hn hh))
    intro x hh
    rcases mem_union.mp hh with h|h
    · obtain ⟨h,hz⟩ := mem_filter.mp h
      exact (B89N05.Flex.prime_eq S S hn h (lt_of_not_ge hz)).ge
    have hq := (mem_filter.mp (mem_inter.mp h).1).2.2
    refine le_trans ?_ (B89N05.Flex.dominates S S hn (mem_inter.mp h).2)
    unfold siftInd
    split
    · exact le_rfl
    · rename_i hnot; exact False.elim (hnot hq)
  rw [card_union_of_disjoint hd,Nat.cast_add] at hg
  have eq := card_filter_add_card_filter_not (s := survivors S S N) (fun x => rem N x ≤ z N)
  change ((survivors S S N).card:ℝ) + (inner N a).card ≤ _
  rw [← eq,Nat.cast_add]
  change _ + (good.card:ℝ) + _ ≤ _
  have hC : 0 ≤ CN N := by linarith only [Sector.cn N]
  have hL := log_natCast_nonneg N
  have hv : ((8.00003200012800053 + 8.000033195 * (1/10^40)) * CN N / log N) * (region S S N).card ≤
      (8.00003200012800053 + 8.000033195 * (1/10^40)) * (2*log ((1-a)/a) + 90/log N) * H N := by
    refine (mul_le_mul_of_nonneg_left (C89N05.region_card hn ha hu) (by positivity)).trans_eq ?_
    unfold H
    ring
  linarith only [Article169.B89N05.Flex.small_pairs S S hn hr hb,hg,
    switched S hn he hb hr hc,hv,P13.hpos (above hn)]

theorem excluded_refund (hn : threshold ≤ N) (he : Even N) {a b c : ℝ}
    (hb : 0 ≤ b) (ha : 0.41175 ≤ a) (ha' : a ≤ 0.5)
    (hcut : (1+b) * a ≤ b * (1 - 1 / 10^236))
    (hc : log ((1-a)/a) ≤ c) (hc' : c ≤ 1) :
    (B b N:ℝ) + ((inner N a).card:ℝ)/2 ≤ (8.00003200012800053 * c + 1/10^37) * H N := by
  have hu : 90 / log N ≤ 90 / 10^40 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (Grid80.tall hn)
  have hp := P13.hpos (above hn)
  linarith only [D89N06.bridge_finer hn hb hcut,switch_refund hn he ha ha',hp,
    mul_le_mul_of_nonneg_right hu hp.le,mul_le_mul_of_nonneg_right hc hp.le,
    mul_le_mul_of_nonneg_right hc' hp.le]

#print axioms switch_refund
#print axioms excluded_refund

theorem log_next :
    log ((1-0.4777029176449901)/0.4777029176449901) ≤ 0.0892475212085053 := by
  have h := Real.sum_range_sub_log_div_le (x := 1-2*0.4777029176449901) (by norm_num) 9
  norm_num [sum_range_succ] at h ⊢
  linarith only [(abs_le.mp h).2]

theorem count (hn : threshold ≤ N) (he : Even N) :
    0.00000343925800393 * H N + ((inner N 0.4777029176449901).card:ℝ)/2 <
      (D 0.91461915791498 N:ℝ) := by
  have h := Fine89.chen hn he
  rw [P01.split 0.91461915791498, Nat.cast_add] at h
  have h' := excluded_refund hn he (b:=0.91461915791498) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) log_next (by norm_num)
  linarith only [h,h',P13.hpos (above hn)]

theorem one_plus_1p91461915791498 (N : ℕ) (he : Even N)
    (hn : GoldbachBelowTwo.E 7 14000 ≤ N) : GoldbachBelowTwo.LiLiu 0.91461915791498 N := by
  rw [← Nero.e] at hn
  have h : 0.00000343925800393 * H N < (D 0.91461915791498 N:ℝ) :=
    lt_of_le_of_lt (le_add_of_nonneg_right (by positivity)) (count hn he)
  exact Chen89.standard hn (by norm_num) h

theorem explicit_count (N : ℕ) (he : Even N) (hn : GoldbachBelowTwo.E 7 14000 ≤ N) :
    (3439258:ℝ)/10^12 * GoldbachBelowTwo.H N <
      (GoldbachBelowTwo.D 0.91461915791498 N:ℝ) := by
  rw [← Nero.e] at hn
  rw [← Nero.d,← Nero.h]
  linarith only [count hn he,P13.hpos (above hn),
    Nat.cast_nonneg (α:=ℝ) (inner N 0.4777029176449901).card]

#print axioms explicit_count
#print axioms count
#print axioms one_plus_1p91461915791498

theorem sharp_bad (hn : threshold ≤ N) (he : Even N) :
    (B b170 N:ℝ) + ((inner N 0.41176401384).card:ℝ)/2 ≤ 2.853433822421202 * H N := by
  have h := excluded_refund hn he (b:=b170) (by norm_num [b170]) (by norm_num)
    (by norm_num) (by norm_num [b170]) log_bad (by norm_num)
  linarith only [h,P13.hpos (above hn)]

def leftover (N : ℕ) := badRows N \ high N

theorem bad_split (N : ℕ) : (leftover N).card + OffDiagonal.count N = B b170 N := by
  rw [← high_card, leftover,card_sdiff_add_card_eq_card (high_sub N)]
  rfl

/-- The two estimates spend the same off-diagonal allowance. Keep their
maximum, with the full Rosser waste on one branch and only the inner
composites plus the bad rows missed by the off-diagonal on the other. -/
def refund (N : ℕ) := max (waste N / 2 - 0.000463288578798 * H N)
  (((inner N 0.41176401384).card:ℝ)/2 + (leftover N).card)

theorem refund_bound (hn : threshold ≤ N) (he : Even N) :
    (OffDiagonal.count N:ℝ) + refund N ≤ 2.853433822421202 * H N := by
  have hs := congrArg (Nat.cast (R:=ℝ)) (bad_split N)
  rw [Nat.cast_add] at hs
  rw [refund,add_max,max_le_iff]
  constructor
  · linarith only [B89N05.off_with_refund hn he]
  linarith only [sharp_bad hn he,hs]

theorem sharp_density (hn : threshold ≤ N) (he : Even N) :
    0.545104901252108432 * H N + earned N + refund N + prefixRefund N <
      ((survivor N).card:ℝ) + gap N ∧
    0.978134698394726752 * H N + earned N + refund N <
      ((three N).card:ℝ) + gap N := by
  obtain ⟨hs,ht⟩ := joint hn he
  constructor <;> linarith only [hs,ht,refund_bound hn he]

#print axioms sharp_density
#print axioms sharp_bad

theorem earned_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ earned N := by
  unfold earned
  linarith only [bonus_ge hn he, Tight89.extra_nn N, A78N17.plus_nonneg N,side_nn N]

theorem refund_nn (N : ℕ) : 0 ≤ refund N := by
  unfold refund
  refine le_trans ?_ (le_max_right _ _)
  positivity

theorem forced (hn : threshold ≤ N) (he : Even N)
    (hd : (D b170 N:ℝ) ≤ (3439258:ℝ)/10^12 * H N) :
    0.545104901252108432 * H N + earned N + refund N + prefixRefund N <
      ((survivor N).card:ℝ) ∧
    0.978134698394726752 * H N + earned N + refund N < ((three N).card:ℝ) ∧
    0.713983025600148740117 * H N < ((badRows N).card:ℝ) := by
  have hg : gap N ≤ 0 := sub_nonpos.mpr hd
  obtain ⟨hs,ht⟩ := sharp_density hn he
  have h := Fine89.chen hn he
  rw [P01.split b170,Nat.cast_add] at h
  refine ⟨hs.trans_le (add_le_of_nonpos_right hg),ht.trans_le (add_le_of_nonpos_right hg),?_⟩
  change _ < (B b170 N:ℝ)
  linarith only [hd,h]

#print axioms forced

end Article169.A90N13
