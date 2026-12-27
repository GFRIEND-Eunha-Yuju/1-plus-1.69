import Side75A07
import Side75A20
import Side75A14
import Moment75

/-! Accounting for the signed objective before any numerical relaxation. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536
open scoped Classical
namespace Article169.Next75A20
open Finset Filter Anchor57 Base59 Side75A20 Charge55
variable {N p : ℕ}

def cleanNet (N : ℕ) := ∑ p ∈ Base57.clean N, R66A11.net N p
def exc (N : ℕ) := 0.6 * (Base58.triples N - BP14.cleanTriples N)

theorem exc_bounds (hn : threshold ≤ N) : 0 ≤ exc N ∧ exc N ≤ 198 * (H N / 10^150) := by
  have h : BP14.cleanTriples N ≤ Base58.triples N :=
    sum_le_sum_of_subset_of_nonneg (show Base57.clean N ⊆ V20.survivors N from inter_subset_left)
      (fun _ _ _ => Nat.cast_nonneg _)
  unfold exc
  constructor <;> linarith only [h,Coupled69.clean hn]

theorem short_unit (hn : threshold ≤ N) (hp : p ∈ Band59.short N) :
    R66A11.net N p = 1 := by
  obtain ⟨r,q,_,_,_,hr,ha,_,_,hw⟩ := Band59.structure_short hn hp
  have hv := (mem_inter.mp (mem_filter.mp (mem_filter.mp hp).1).1).1
  rw [R66A11.singleton hn hv hr,hw,div_self (by linarith only [ha])]

theorem single_net (hn : threshold ≤ N) :
    (∑ p ∈ single N, R66A11.net N p) = (Band59.short N).card + signedCost N := by
  have h : single N \ higher N = Band59.short N := by
    apply Finset.ext
    intro p
    rw [Finset.mem_sdiff,higher,Band59.short,mem_filter,mem_filter]
    exact ⟨fun h => ⟨h.1,lt_of_not_ge (fun hk => h.2 ⟨h.1,hk⟩)⟩,fun h => ⟨h.1,fun m => h.2.not_ge m.2⟩⟩
  have hs := sum_sdiff_eq_sub (f := R66A11.net N) (show higher N ⊆ single N from filter_subset _ _)
  rw [h,sum_congr rfl (fun _ hp => short_unit hn hp),sum_const,nsmul_eq_mul,mul_one] at hs
  have ht : (∑ p ∈ higher N, R66A11.net N p) = signedCost N := by
    refine sum_congr rfl fun p hp => ?_
    obtain ⟨hc,hk⟩ := mem_filter.mp (mem_filter.mp hp).1
    obtain ⟨r,hr⟩ := card_eq_one.mp hk
    rw [R66A11.singleton hn (mem_inter.mp hc).1 hr,R66A11.cap,hr,sum_singleton]
  rw [ht] at hs
  linarith only [hs]

theorem outside_net (N : ℕ) :
    rebate N = (∑ p ∈ single N, R66A11.net N p) - cleanNet N + exc N := by
  have hs : single N ⊆ Base57.clean N := filter_subset _ _
  have hw : (∑ p ∈ single N, ((start N p).card.choose 3 : ℝ)) = 0 := by
    refine sum_eq_zero fun p hp => ?_
    simp [(mem_filter.mp hp).2,Nat.choose]
  have hr (p : ℕ) (hp : p ∈ Base57.clean N \ single N) :
      Recovery67.extra N p = -R66A11.net N p - 0.6 * ((start N p).card.choose 3 : ℝ) := by
    have h : p ∉ BQ19.positive N := fun h => (mem_sdiff.mp hp).2 (mem_filter.mp h).1
    rw [Recovery67.extra,R66A11.slack,ite_eq_right h,zero_sub]
  rw [rebate,R70A15.outside,sum_congr rfl hr,sum_sub_distrib,sum_neg_distrib,← mul_sum,
    sum_sdiff_eq_sub hs,sum_sdiff_eq_sub hs,hw,cleanNet,exc,BP14.cleanTriples]
  ring

/-- The signed joint budget still contains precisely the short count. -/
theorem exact_balance (hn : threshold ≤ N) :
    signedCost N - rebate N = cleanNet N - (Band59.short N).card - exc N := by
  rw [outside_net,single_net hn]
  ring

theorem budget_iff (hn : threshold ≤ N) (u : ℝ) :
    signedCost N - rebate N ≤ u ↔ cleanNet N - exc N - u ≤ (Band59.short N).card := by
  rw [exact_balance hn]
  constructor <;> intro h <;> linarith only [h]

/-- Consequence of the previous proposed test for the much narrower
first-band count. Uses the new normalized bound, not the D estimate. -/
theorem necessary_short : ∀ᶠ N : ℕ in atTop, Even N →
    signedCost N - rebate N ≤ 0.604142354765197 * H N →
    0.000008440383667 * H N < ((Band59.short N).card:ℝ) := by
  filter_upwards [Prefix54.eventual, eventually_ge_atTop threshold] with N hb hn he h
  have hp := P13.hpos (above hn)
  have hq := div_nonneg hp.le (Real.log_natCast_nonneg N)
  have hc := Side75A14.normalized_lower hn he
  rw [budget_iff hn] at h
  unfold cleanNet at h
  linarith only [h,hp,hq,hc,(exc_bounds hn).2,Band55.small_error hn hb]

/- Finite exponent model only. All five rows are strictly sorted,
sum to 1000 and have the same complete list below 0.2945.
The observable includes every sublist with total exponent < 0.599,
even after conditioning on that low list. -/
namespace Model

abbrev Row := List ℕ
def S : Row := [100,900]
def F : Row := [100,299,300,301]
def U : Row := [100,299,601]
def V : Row := [100,300,600]
def W : Row := [100,301,599]

def low (r : Row) := r.filter (· ≤ 294)
def visible (r : Row) := r.sublists.filter (fun t => t.sum < 599)
def score (f : Row → Row → ℝ) (r : Row) := ((visible r).map (f (low r))).sum

theorem supported : ∀ r ∈ [S,F,U,V,W], r.sum = 1000 ∧
    r.Pairwise (· < ·) ∧ low r = [100] := by decide +kernel

private theorem views :
    visible S = [[],[100]] ∧
    visible F = [[],[100],[299],[100,299],[300],[100,300],[301],[100,301]] ∧
    visible U = [[],[100],[299],[100,299]] ∧
    visible V = [[],[100],[300],[100,300]] ∧
    visible W = [[],[100],[301],[100,301]] := by decide +kernel

theorem parity_trade (f : Row → Row → ℝ) :
    2 * score f S + score f F = score f U + score f V + score f W := by
  obtain ⟨hs,hf,hu,hv,hw⟩ := views
  simp only [score,hs,hf,hu,hv,hw,(supported S (by decide)).2.2,
    (supported F (by decide)).2.2,(supported U (by decide)).2.2,
    (supported V (by decide)).2.2,(supported W (by decide)).2.2,
    List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  ring

/-- A majorant of the unit signed charge on the odd rows necessarily
overpays the even sample by at least two units. -/
theorem dual_gap (f : Row → Row → ℝ)
    (hu : 1 ≤ score f U) (hv : 1 ≤ score f V) (hw : 1 ≤ score f W) :
    2 ≤ 2 * score f S + score f F - 1 := by
  linarith only [parity_trade f,hu,hv,hw]

end Model
/-- The conditional sample is observable from the low factors alone. -/
def unitRows (N : ℕ) := (single N).filter fun p => BM19.boosted N p = R66A11.cap N p

/-- Window threshold is anchor exponent + side exponent < .411. -/
def window (N p : ℕ) := (rest N p).filter fun q =>
  R66A11.cap N p + V04.size N q < 0.589

def windowMass (N : ℕ) := ∑ p ∈ unitRows N, ((window N p).card : ℝ)
def oddLoss (N : ℕ) := ∑ p ∈ Side75A07.full N, (3 - ((window N p).card : ℝ))

private theorem cap_pos (hp : p ∈ single N) : 0 < R66A11.cap N p := by
  obtain ⟨r,hr⟩ := card_eq_one.mp (mem_filter.mp hp).2
  have hl := (BM19.start_size (show r ∈ start N p by simp [hr])).1
  unfold Sift.ordinary at hl
  rw [R66A11.cap,hr,sum_singleton]
  linarith only [hl]

theorem four_window (hp : p ∈ active N 4)
    (hc : BM19.boosted N p = R66A11.cap N p) : (window N p).card = 3 := by
  obtain ⟨r,s,t,u,hr,hs,hst,htu,_⟩ := BP01.ordered_factorization hp
  obtain ⟨_,hst',htu',hb⟩ := BP02.pointwise hp hr hs hst htu
  rw [R66A11.cap,hr,sum_singleton] at hc
  have hl : 0.2945 ≤ V04.size N s := by
    have h : 0.2945 - V04.size N s ≤ Base57.pay N s := le_max_right _ _
    linarith only [hb,hc,h,BG01.pay_nonneg N t,BG01.pay_nonneg N u]
  have hm := BP02.sum_sizes hp hr hs hst htu
  have h1 := BP19.size_lt_one (mem_filter.mp (R64A06.active_positive hp)).1
  have hq : window N p = rest N p := by
    refine filter_true_of_mem ?_
    intro q hq
    rw [R66A11.cap,hr,sum_singleton]
    simp only [hs,mem_insert,mem_singleton] at hq
    rcases hq with rfl|rfl|rfl <;> linarith only [hm,h1,hl,hst',htu']
  rw [hq,BP01.rest_card hp]

theorem short_window (hn : threshold ≤ N) (hp : p ∈ Band59.short N) :
    (window N p).card = 0 := by
  obtain ⟨r,q,pr,pq,he,hr,ha,_,hq,_⟩ := Band59.structure_short hn hp
  refine card_eq_zero.mpr (eq_empty_of_forall_notMem fun t ht => ?_)
  obtain ⟨hm,hlt⟩ := mem_filter.mp ht
  have pt := BP01.prime_of_mem_rest hm
  have hd := Nat.dvd_of_mem_primeFactors (mem_sdiff.mp hm).1
  rw [he] at hd
  rcases pt.dvd_mul.mp hd with h|h
  · exact (mem_sdiff.mp hm).2 (by rw [hr,mem_singleton]; exact (Nat.prime_dvd_prime_iff_eq pt pr).mp h)
  · rw [(Nat.prime_dvd_prime_iff_eq pt pq).mp h,R66A11.cap,hr,sum_singleton] at hlt
    linarith only [ha,hq,hlt]

theorem conditional_identity (hn : threshold ≤ N) :
    3 * ((unitRows N).card : ℝ) - windowMass N - oddLoss N =
      3 * ((Band59.short N).card : ℝ) := by
  have hs : (unitRows N).filter (fun p => (N-p).primeFactorsList.length < 3) = Band59.short N := by
    apply Finset.ext
    intro p
    rw [mem_filter]
    constructor
    · exact fun h => mem_filter.mpr ⟨(mem_filter.mp h.1).1,h.2⟩
    · intro h
      obtain ⟨r,_,_,_,_,hr,_,_,_,hw⟩ := Band59.structure_short hn h
      exact ⟨mem_filter.mpr ⟨(mem_filter.mp h).1,by rw [R66A11.cap,hr,sum_singleton,hw]⟩,(mem_filter.mp h).2⟩
  have ho : (unitRows N).filter (fun p => (N-p).primeFactorsList.length = 3) = Side75A07.full N := by
    apply Finset.ext
    intro p
    rw [mem_filter,Side75A07.full,mem_filter]
    constructor
    · rintro ⟨h,hk⟩
      obtain ⟨hm,hc⟩ := mem_filter.mp h
      have hd := cap_pos hm
      refine ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr
        ⟨(mem_filter.mp hm).1,hc.symm ▸ hd⟩,hk.ge⟩,(mem_filter.mp hm).2⟩,hk⟩,?_⟩
      rw [hc,div_self hd.ne']
    · rintro ⟨hp,h⟩
      have hm := (mem_filter.mp (R64A06.active_positive hp)).1
      exact ⟨mem_filter.mpr ⟨hm,(div_eq_one_iff_eq (cap_pos hm).ne').mp h⟩,(mem_filter.mp hp).2⟩
  have h (p : ℕ) (hp : p ∈ unitRows N) :
      3 - ((window N p).card : ℝ) -
        (if (N-p).primeFactorsList.length = 3 then 3 - ((window N p).card : ℝ) else 0) =
        (if (N-p).primeFactorsList.length < 3 then 3 else 0) := by
    by_cases hl : (N-p).primeFactorsList.length < 3
    · rw [ite_eq_left hl,ite_eq_right hl.ne,short_window hn (show p ∈ Band59.short N by
        rw [← hs]; exact mem_filter.mpr ⟨hp,hl⟩)]
      norm_num
    rw [ite_eq_right hl]
    obtain ⟨hm,hc⟩ := mem_filter.mp hp
    have ht : 0 < BM19.boosted N p := hc.symm ▸ cap_pos hm
    have hu : p ∈ Single58.once N := mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr
      ⟨(mem_filter.mp hm).1,ht⟩,le_of_not_gt hl⟩,(mem_filter.mp hm).2⟩
    rcases Single58.ranks hn hu with hk|hk
    · rw [ite_eq_left hk,sub_self]
    · rw [four_window (mem_filter.mpr ⟨hu,hk⟩) hc,hk]
      norm_num
  have H0 := sum_congr (s₁ := unitRows N) rfl h
  rw [sum_sub_distrib,sum_sub_distrib,← sum_filter,← sum_filter,hs,ho,sum_const,sum_const,
    nsmul_eq_mul,nsmul_eq_mul] at H0
  unfold windowMass oddLoss
  linarith only [H0]

open private Article169.BP03.shape from Route59.P03

def oddPanel (N : ℕ) := (R70A01.panel N).filter fun x => 0.2945 ≤ V04.size N x.2

def tariff (N : ℕ) (x : ℕ × ℕ) : ℝ :=
  if R70A01.level N x < 0.411 then 2 else 3

def oddUpper (N : ℕ) :=
  ∑ x ∈ oddPanel N, tariff N x * BP03.orderedActual N x

/-- Only unit-price rank-three rows survive. An ordered hit in the window
costs two rather than three. -/
theorem ordered_odd (hn : threshold ≤ N) : oddLoss N ≤ oddUpper N := by
  have pos (x : ℕ × ℕ) : 0 ≤ tariff N x := by unfold tariff; split <;> norm_num
  have h (p : ℕ) (hp : p ∈ Side75A07.full N) :
      3 - ((window N p).card : ℝ) ≤
        ∑ x ∈ oddPanel N, if p ∈ BP03.orderedHits N x then tariff N x else 0 := by
    obtain ⟨ha,h1⟩ := mem_filter.mp hp
    obtain ⟨x,hx,ho,hw,_⟩ := R70A01.witness hn ha
    have ht : x ∈ oddPanel N := mem_filter.mpr ⟨hx,(Side75A07.cutoff hx).mp (hw.symm.trans h1)⟩
    have hl := single_le_sum (s := oddPanel N)
      (f := fun y => if p ∈ BP03.orderedHits N y then tariff N y else 0)
      (fun y _ => ite_nonneg (pos y) le_rfl) ht
    rw [ite_eq_left ho] at hl
    refine le_trans ?_ hl
    unfold tariff
    split
    next hlt =>
      obtain ⟨hf,hr⟩ := Article169.BP03.shape (mem_filter.mp hx).1 ho
      have hne : x.1 ≠ x.2 := (mem_filter.mp (mem_filter.mp hx).1).2
      have hs : x.2 ∈ rest N p := by
        rw [rest,Finset.mem_sdiff,hr,Finset.mem_singleton,Nat.mem_primeFactors_iff_mem_primeFactorsList,hf]
        exact ⟨by simp,hne.symm⟩
      have hm : x.2 ∈ window N p := by
        refine mem_filter.mpr ⟨hs,?_⟩
        rw [R66A11.cap,hr,sum_singleton]
        unfold R70A01.level at hlt
        linarith only [hlt]
      have hb : (1:ℝ) ≤ (window N p).card := by
        exact_mod_cast (show 1 ≤ (window N p).card from card_pos.mpr ⟨_,hm⟩)
      linarith only [hb]
    next => exact sub_le_self _ (Nat.cast_nonneg _)
  have hh := sum_le_sum h
  rw [sum_comm] at hh
  refine hh.trans (sum_le_sum fun x _ => ?_)
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
  exact mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (card_le_card (fun _ hp => (mem_filter.mp hp).2))) (pos x)

theorem conditional_floor (hn : threshold ≤ N) {b : ℝ} (hb : Band59.index ≤ b) :
    3 * ((unitRows N).card : ℝ) - windowMass N - oddUpper N ≤ 3 * (D b N : ℝ) := by
  have h : ((Band59.short N).card : ℝ) ≤ D b N := Nat.cast_le.mpr (Band59.lower_count hn hb)
  linarith only [h,conditional_identity hn,ordered_odd hn]

#print axioms exact_balance
#print axioms necessary_short
#print axioms Model.parity_trade
#print axioms Model.dual_gap
#print axioms conditional_identity
#print axioms ordered_odd
#print axioms conditional_floor
end Article169.Next75A20
