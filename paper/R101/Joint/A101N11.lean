import Joint100
import A97N13

/-! Charge a squarefree rough remainder through prime divisor progressions.
A composite cofactor supplies a second, different prime below the square root.
The upper bounds allow a partial sieve, without testing primality of the remainder. -/
noncomputable section
set_option autoImplicit false
set_option exponentiation.threshold 512
set_option maxRecDepth 65536
set_option maxHeartbeats 6000000
open scoped Classical
namespace Article169.A101N11
open Finset Real
open A88N05 (region)
open Annulus94 (small tall)
open C86N05 (rem)
open A94N19 (back screened)
open A90N09.Joint (cutPrimes)
open Composite94 (wide saved)
open A100N10 (clean)
open Centered100 (credit score debit)
open Extent94 (box)
variable {N m p : ℕ} {x : ℕ × ℕ} {S L : Finset ℕ}


/-- Candidate divisors are independent of the residue and the two coordinates. -/
def divisors (N : ℕ) := (range (N+1)).filter fun p ↦
  Nat.Prime p ∧ Square94.cut N ≤ p ∧ ¬p ∣ N ∧ p^2 < N

/-- Only test a progression, a size bound and the chosen sieve on the cofactor. -/
def pass (L : Finset ℕ) (p m : ℕ) : Prop :=
  p ∣ m ∧ p^2 < m ∧ ∀ t ∈ L, ¬t ∣ m / p

/-- A prime cofactor costs one. For composite cofactors the two options
are the cubic cutoff and half weight up to the square root. -/
def tariff (half : Bool) (p m : ℕ) : ℝ :=
  if (m / p).Prime then 1 else if half then 1/2 else if p^3 < m then 1 else 0

def term (L : Finset ℕ) (half : Bool) (p m : ℕ) : ℝ :=
  if pass L p m then tariff half p m else 0

theorem term_nn (L : Finset ℕ) (half : Bool) (p m : ℕ) :
    0 ≤ term L half p m := by
  unfold term tariff
  split_ifs <;> norm_num

/-- The least two primes of a squarefree composite with composite
cofactor are distinct. The second is still below the square root. -/
theorem two_primes (hm : 1 < m) (hc : ¬m.Prime) (hs : Squarefree m) :
    let p := m.minFac
    let u := m / p
    p^2 < m ∧ (¬u.Prime → p^3 < m ∧ p < u.minFac ∧ u.minFac^2 < m) := by
  let p := m.minFac
  let u := m / p
  have hd : p ∣ m := Nat.minFac_dvd _
  have pp : Nat.Prime p := Nat.minFac_prime hm.ne'
  have he : p * u = m := Nat.mul_div_cancel' hd
  have hp : ¬p ∣ u := by
    intro h
    exact pp.ne_one (Nat.isUnit_iff.mp (hs p ((Nat.dvd_div_iff_mul_dvd hd).mp h)))
  have hpu : p < u := lt_of_le_of_ne (Nat.minFac_le_div (zero_lt_one.trans hm) hc)
    (fun h ↦ hp (dvd_of_eq h))
  refine ⟨?_,fun hu ↦ ?_⟩
  · exact (show p^2 < p * u by rw [sq]; exact Nat.mul_lt_mul_of_pos_left hpu pp.pos).trans_eq he
  have h1 : 1 < u := pp.one_lt.trans hpu
  have hq := Nat.minFac_prime h1.ne'
  have dq := Nat.minFac_dvd u
  have hs' : p < u.minFac := lt_of_le_of_ne
    (Nat.minFac_le_of_dvd hq.two_le (dq.trans (Nat.div_dvd_of_dvd hd)))
    (fun h ↦ hp ((dvd_of_eq h).trans dq))
  have hsq := Nat.minFac_sq_le_self (zero_lt_one.trans h1) hu
  refine ⟨?_,hs',hsq.trans_lt (Nat.div_lt_self (zero_lt_one.trans hm) pp.one_lt)⟩
  change p^3 < m
  rw [pow_succ',← he]
  exact Nat.mul_lt_mul_of_pos_left ((Nat.pow_lt_pow_left hs' (by decide : 2 ≠ 0)).trans_le hsq)
    pp.pos

theorem place (hn : threshold ≤ N) (hL : L ⊆ cutPrimes N) (hx : x ∈ clean N)
    (hp : Nat.Prime p) (hd : p ∣ rem N x) (hs : p^2 < rem N x) :
    p ∈ divisors N ∧ pass L p (rem N x) := by
  obtain ⟨hw,hc⟩ := mem_filter.mp hx
  have hw' := A95N19.keptWide_sub N hw
  have hm := (mem_filter.mp hw').2
  have h0 := zero_lt_one.trans hm.1
  have hu : rem N x ≤ N := Nat.sub_le _ _
  have hcut : Square94.cut N ≤ p := (Composite94.factors hn (mem_union_left _ hw')).1 p
    ((Nat.mem_primeFactorsList h0.ne').mpr ⟨hp,hd⟩)
  refine ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le
      ((Nat.le_of_dvd h0 hd).trans hu)),hp,hcut,
      hp.coprime_iff_not_dvd.mp (hc.of_dvd_left hd),hs.trans_le hu⟩,hd,hs,?_⟩
  exact fun t ht h ↦ hm.2.2 t (hL ht) (h.trans (Nat.div_dvd_of_dvd hd))


theorem paid (hn : threshold ≤ N) (hL : L ⊆ cutPrimes N) (hx : x ∈ clean N)
    (half : Bool) :
    1 ≤ ∑ p ∈ divisors N, term L half p (rem N x) := by
  let m := rem N x
  let p := m.minFac
  let u := m / p
  obtain ⟨hw,hf⟩ := mem_filter.mp (mem_filter.mp hx).1
  obtain ⟨hm,hc,_⟩ := (mem_filter.mp hw).2
  have hs := two_primes hm hc hf
  have hd : p ∣ m := Nat.minFac_dvd _
  obtain ⟨hpm,ht⟩ := place hn hL hx (Nat.minFac_prime hm.ne') hd hs.1
  have hsingle : term L half p m ≤ ∑ d ∈ divisors N, term L half d m :=
    single_le_sum (f:=fun d ↦ term L half d m) (fun _ _ ↦ term_nn _ _ _ _) hpm
  by_cases hu : u.Prime
  · refine le_trans ?_ hsingle
    unfold term tariff
    rw [ite_eq_left ht,ite_eq_left hu]
  obtain ⟨h3,hl,hsq⟩ := hs.2 hu
  cases half
  · refine le_trans ?_ hsingle
    unfold term tariff
    rw [ite_eq_left ht,ite_eq_right hu,ite_eq_right (by decide : ¬false = true),ite_eq_left h3]
  let q := u.minFac
  have hqu : 1 < u := (Nat.minFac_prime hm.ne').one_lt.trans_le
    (Nat.minFac_le_div (zero_lt_one.trans hm) hc)
  have hdq : q ∣ m := (Nat.minFac_dvd u).trans (Nat.div_dvd_of_dvd hd)
  obtain ⟨hqm,htq⟩ := place hn hL hx (Nat.minFac_prime hqu.ne') hdq hsq
  have hsub : ({p,q} : Finset ℕ) ⊆ divisors N :=
    insert_subset hpm (singleton_subset_iff.mpr hqm)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f:=fun d ↦ term L true d m)
    hsub fun _ _ _ ↦ term_nn _ _ _ _)
  rw [sum_pair (show p ≠ q from hl.ne)]
  unfold term tariff
  rw [ite_eq_left ht,ite_eq_left htq,ite_eq_right hu]
  split_ifs <;> norm_num

/-- Per first prime, total the charges in the progressions r q = N mod p. -/
def cost (N : ℕ) (L : Finset ℕ) (half : Bool) (r : ℕ) :=
  ∑ p ∈ divisors N, ∑ x ∈ region {r} (tall N) N, term L half p (rem N x)

def rowCost (N : ℕ) (L : Finset ℕ) (r : ℕ) :=
  min (cost N L false r) (cost N L true r)

def bill (N : ℕ) (L : Finset ℕ) (S : Finset ℕ) := ∑ r ∈ S, rowCost N L r

def indicator (N : ℕ) (x : ℕ × ℕ) : ℝ := if x ∈ clean N then 1 else 0

theorem row_bound (hn : threshold ≤ N) (hL : L ⊆ cutPrimes N) (r : ℕ) :
    (∑ x ∈ region {r} (tall N) N, indicator N x) ≤ rowCost N L r := by
  have h (u : Bool) : (∑ x ∈ region {r} (tall N) N, indicator N x) ≤ cost N L u r := by
    rw [cost,sum_comm]
    refine sum_le_sum fun x _ ↦ ?_
    unfold indicator
    split
    · exact paid hn hL (by assumption) _
    exact sum_nonneg fun _ _ ↦ term_nn _ _ _ _
  exact le_min (h false) (h true)

theorem clean_le (hn : threshold ≤ N) (hL : L ⊆ cutPrimes N) :
    ((clean N).card:ℝ) ≤ bill N L (small N) := by
  have h := sum_le_sum (s:=small N) fun r _ ↦ row_bound hn hL r
  have hs : clean N ⊆ region (small N) (tall N) N :=
    (filter_subset _ _).trans ((A95N19.keptWide_sub N).trans (filter_subset _ _))
  rw [Variation100.fibers] at h
  unfold indicator at h
  rwa [sum_boole,filter_mem_eq_inter,inter_eq_right.mpr hs] at h


/-- All discarded charges together, over the full box, including 0 and 1. -/
def loss (N : ℕ) := A95N19.exclusions N + H N / 10^300 + 2

theorem endpoints (hn : threshold ≤ N) :
    (debit N (small N) (tall N)).card ≤ (wide N).card + 2 := by
  let E := (box N).filter fun x ↦ rem N x ≤ 1
  have hE : E.card ≤ 2 := by
    rw [← card_range 2]
    apply card_le_card_of_injOn (rem N)
    · intro x hx
      exact mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hx).2)
    exact (Composite94.residue_injective hn).mono (filter_subset _ _)
  have h : debit N (small N) (tall N) ⊆ wide N ∪ E := by
    intro x hx
    obtain ⟨hp,ho⟩ := mem_filter.mp hx
    obtain ⟨hb,hc⟩ := mem_filter.mp hp
    by_cases he : rem N x ≤ 1
    · exact mem_union_right _ (mem_filter.mpr ⟨hb,he⟩)
    have hnp : ¬(rem N x).Prime := fun h ↦ (Centered100.obstruction _).mpr h ho
    exact mem_union_left _ (mem_filter.mpr ⟨hb,lt_of_not_ge he,hnp,hc⟩)
  exact ((card_le_card h).trans (card_union_le _ _)).trans (Nat.add_le_add_left hE _)

theorem debit_sum (N : ℕ) :
    (∑ r ∈ small N, ((debit N {r} (tall N)).card:ℝ)) =
      ((debit N (small N) (tall N)).card:ℝ) := by
  simpa [debit,Centered100.pool,filter_filter] using
    Clip94.fibers N (small N) (tall N) (fun x ↦ Centered100.clean N (rem N x) ∧
      Centered100.obstructed (rem N x)) (fun _ ↦ (1:ℝ))

theorem credit_sum (N : ℕ) :
    ∑ r ∈ small N, credit N {r} (tall N) = credit N (small N) (tall N) := by
  have h := Variation100.row_add N (small N) (tall N)
  rw [score] at h
  simp only [score,sum_sub_distrib,debit_sum] at h
  exact sub_left_inj.mp h

theorem credit_floor (hn : threshold ≤ N) (he : Even N) :
    6.946456282888364453383836369567007018558 * H N + saved N <
      credit N (small N) (tall N) := by
  have h := A95N11.lower_mass hn he
  have ht := (abs_le.mp (A94N11.exceptional_cost (small N) (tall N) hn he)).1
  rw [mul_div_assoc] at h ht
  have ha := mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α:=ℝ) (box N).card)
  rw [mul_assoc] at ha ht
  unfold credit Centered100.base saved
  unfold Extent94.box at ha ⊢
  have hv := A100N10.scale hn
  unfold Extent94.box at hv
  linarith only [ha,ht,hv,P13.hpos (above hn)]

theorem small_loss (hn : threshold ≤ N) : loss N < 1e-98 * H N := by
  unfold loss
  linarith only [A99N08.exclusions_cap hn,A92N20.four_small hn,P13.hpos (above hn)]


def localClean (N r : ℕ) := ∑ x ∈ region {r} (tall N) N, indicator N x

theorem local_le (r : ℕ) :
    localClean N r ≤ ((debit N {r} (tall N)).card:ℝ) := by
  rw [localClean]
  unfold indicator
  rw [sum_boole]
  apply Nat.cast_le.mpr
  refine card_le_card fun x hx ↦ ?_
  obtain ⟨hr,hc⟩ := mem_filter.mp hx
  have h := (mem_filter.mp (A95N19.keptWide_sub N (mem_filter.mp hc).1)).2
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨hr,h.2.2⟩,
    Classical.byContradiction fun ho ↦ h.2.1 ((Centered100.obstruction _).mp ho)⟩

theorem local_sum (N : ℕ) :
    ∑ r ∈ small N, localClean N r = ((clean N).card:ℝ) := by
  have hs : clean N ⊆ region (small N) (tall N) N :=
    (filter_subset _ _).trans ((A95N19.keptWide_sub N).trans (filter_subset _ _))
  unfold localClean indicator
  rw [Variation100.fibers,sum_boole,filter_mem_eq_inter,inter_eq_right.mpr hs]

/-- The projection loss is paid once across all rows. -/
theorem errors (hn : threshold ≤ N) :
    (∑ r ∈ small N, (((debit N {r} (tall N)).card:ℝ) - localClean N r)) ≤ loss N := by
  rw [sum_sub_distrib,debit_sum,local_sum,loss]
  have h := Nat.cast_le (α:=ℝ) |>.mpr (endpoints hn)
  push_cast at h
  linarith only [h,A100N10.clean_bound hn]

def scan (N : ℕ) (L : Finset ℕ) (S : Finset ℕ) :=
  ∑ r ∈ S, max 0 (credit N {r} (tall N) - rowCost N L r)

theorem scan_le (hn : threshold ≤ N) (hL : L ⊆ cutPrimes N) (hS : S ⊆ small N) :
    scan N L S ≤ Box100.price N + loss N := by
  have hsub : scan N L S ≤ scan N L (small N) :=
    sum_le_sum_of_subset_of_nonneg hS fun _ _ _ ↦ le_max_left _ _
  refine hsub.trans (le_trans ?_ (add_le_add le_rfl (errors hn)))
  unfold Box100.price Variation100.positive scan
  rw [← sum_add_distrib]
  refine sum_le_sum fun r _ ↦ max_le ?_ ?_
  · exact add_nonneg (le_max_left _ _) (sub_nonneg.mpr (local_le r))
  have h : localClean N r ≤ rowCost N L r := row_bound hn hL r
  refine le_trans ?_ (add_le_add (le_max_right _ _) le_rfl)
  rw [score]
  linarith only [h]

def excess (N : ℕ) (L : Finset ℕ) :=
  ∑ r ∈ small N, max 0 (rowCost N L r - credit N {r} (tall N))

theorem scan_eq (N : ℕ) (L : Finset ℕ) :
    scan N L (small N) + bill N L (small N) =
      credit N (small N) (tall N) + excess N L := by
  rw [scan,bill,← credit_sum,excess,← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun r _ ↦ ?_
  rcases le_total (credit N {r} (tall N)) (rowCost N L r) with h|h
  · rw [max_eq_left (sub_nonpos.mpr h),max_eq_right (sub_nonneg.mpr h)]
    ring
  rw [max_eq_right (sub_nonneg.mpr h),max_eq_left (sub_nonpos.mpr h)]
  ring


theorem sharp_loss (hn : threshold ≤ N) : loss N ≤ 3.5e-300 * H N := by
  obtain ⟨ha,hb,_⟩ := Power99.small hn
  have hf : ((A99N01.failed N).card:ℝ) ≤ H N / 10^300 :=
    (Nat.cast_le.mpr (card_le_card (filter_subset _ _))).trans ha
  unfold loss
  linarith only [hf,hb,A99N01.exact_charge hn,(A100N07.endpoints hn).2,
    Nat.cast_nonneg (α:=ℝ) (A99N01.diagonal (A95N19.unbalanced N)).card]

/-- No band hypothesis on the subset of the first prime coordinate. -/
theorem subset_bound (hn : threshold ≤ N) (hL : L ⊆ cutPrimes N) (hS : S ⊆ small N) :
    credit N S (tall N) ≤ Box100.price N + bill N L S + 3.5e-300 * H N := by
  have hc : ∑ r ∈ S, credit N {r} (tall N) = credit N S (tall N) := by
    have ha : ∑ r ∈ S, ((region {r} (tall N) N).card:ℝ) =
        ((region S (tall N) N).card:ℝ) := by
      simpa using Variation100.fibers N S (tall N) (fun _ ↦ (1:ℝ))
    unfold credit Centered100.base
    rw [sum_add_distrib,sum_add_distrib,← mul_sum,ha,Variation100.linear,Variation100.fibers]
  have h : credit N S (tall N) - bill N L S ≤ scan N L S := by
    rw [← hc,bill,← sum_sub_distrib]
    exact sum_le_sum fun _ _ ↦ le_max_right _ _
  linarith only [h,scan_le hn hL hS,sharp_loss hn]

theorem field_bound (hn : threshold ≤ N) (he : Even N)
    (hL : L ⊆ cutPrimes N) (hS : S ⊆ small N) :
    5.545177444479562475204999999999999999999999999 *
        (CN N / log N * (region S (tall N) N).card) +
      (∑ x ∈ region S (tall N) N, back N x) ≤
      Box100.price N + bill N L S + 3.5e-300 * H N := by
  refine le_trans ?_ (subset_bound hn hL hS)
  have h := A95N11.lower_mass hn he
  have ht := (abs_le.mp (A94N11.exceptional_cost S (tall N) hn he)).1
  rw [mul_div_assoc] at h ht
  have ha := mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α:=ℝ) (region S (tall N) N).card)
  rw [mul_assoc] at ha ht
  unfold credit Centered100.base
  linarith only [ha,ht]

/-- Clipping losses for the actual signed price, distinct from negative sieve weights. -/
def negative (N : ℕ) := ∑ r ∈ small N, max 0 (-score N {r} (tall N))

theorem price_eq (N : ℕ) :
    Box100.price N = score N (small N) (tall N) + negative N := by
  rw [Box100.price,Variation100.positive,← Variation100.row_add,negative,← sum_add_distrib]
  refine sum_congr rfl fun r _ ↦ ?_
  rw [add_max,add_zero,add_neg_cancel,max_comm]

theorem price_negative (hn : threshold ≤ N) (hL : L ⊆ cutPrimes N) :
    credit N (small N) (tall N) + max (negative N) (excess N L) ≤
      Box100.price N + bill N L (small N) + 3.5e-300 * H N := by
  rw [add_max,max_le_iff]
  constructor
  · have hd := errors hn
    rw [sum_sub_distrib,debit_sum,local_sum] at hd
    rw [price_eq,score]
    linarith only [hd,clean_le hn hL,sharp_loss hn]
  linarith only [scan_eq N L,scan_le hn hL (Subset.refl (small N)),sharp_loss hn]

theorem lift_bound (hn : threshold ≤ N) (he : Even N) :
    6.946456282888364453383836369567007018557 * H N + saved N + A100N10.liftBox N <
      Box100.price N + (clean N).card := by
  have hh := Joint100.wide_cap hn he
  rw [Joint100.wideBound,max_le_iff] at hh
  have hu := hh.2
  linarith only [hu,A100N10.best_lower hn he, (Box100.two_sided hn he).2,
    A100N10.clean_bound hn,A99N08.exclusions_cap hn,A92N20.four_small hn,P13.hpos (above hn)]

def gain (N : ℕ) (L : Finset ℕ) :=
  max (A100N10.liftBox N) (max (negative N) (excess N L))

theorem price_floor (hn : threshold ≤ N) (he : Even N) (hL : L ⊆ cutPrimes N) :
    6.946456282888364453383836369567007018557 * H N + saved N + gain N L -
      bill N L (small N) < Box100.price N := by
  rw [sub_lt_iff_lt_add,gain,add_max,max_lt_iff]
  constructor
  · exact (lift_bound hn he).trans_le (add_le_add le_rfl (clean_le hn hL))
  linarith only [credit_floor hn he,price_negative hn hL,P13.hpos (above hn)]


/-- A specified large block, the prime rows with exponents in (0.18,0.37426]. -/
theorem stripe_floor (hn : threshold ≤ N) (he : Even N) (hL : L ⊆ cutPrimes N) :
    5.55828226837968860573 * H N + (∑ x ∈ region (A97N13.stripe N) (tall N) N, back N x)
      - bill N L (A97N13.stripe N) < Box100.price N := by
  have hv := A97N13.vol_lower hn
  unfold A97N13.value A96N13.rect at hv
  linarith only [field_bound hn he hL (A97N13.stripe_sub N),hv,P13.hpos (above hn)]

theorem gain_nn (N : ℕ) (L : Finset ℕ) : 0 ≤ gain N L :=
  (A100N10.lift_nn N).trans (le_max_left _ _)

theorem saved_nn (N : ℕ) : 0 ≤ saved N := sum_nonneg fun _ _ ↦ le_max_left _ _

/-- A fixed proper exponent for the cofactor sieve. -/
def partialSieve (N : ℕ) := Sift.small N 0.16

theorem partial_sub (N : ℕ) : partialSieve N ⊆ cutPrimes N :=
  U09.small_mono N (by norm_num : (0.16:ℝ) ≤ 0.16666666666666666666)

theorem full_box (hn : threshold ≤ N) (he : Even N) :
    6.946456282888364453383836369567007018557 * H N +
      (∑ x ∈ Extent94.box N, back N x) + gain N (partialSieve N) -
      bill N (partialSieve N) (small N) < Box100.price N :=
  price_floor hn he (partial_sub N)

/-- All the following progressions are indexed by the two primes r and p.
No primality or minimum-factor test is applied to N-rq. -/
def progression (N : ℕ) (L : Finset ℕ) (r p : ℕ) :=
  (tall N).filter fun q ↦ r*q ≤ N ∧ pass L p (N-r*q)

def countAP (N : ℕ) (L : Finset ℕ) (r : ℕ) (f : ℕ → ℕ → Prop) : ℝ :=
  ∑ p ∈ divisors N, (((progression N L r p).filter fun q ↦ f p (N-r*q)).card : ℝ)

def allAP (N : ℕ) (L : Finset ℕ) (r : ℕ) := countAP N L r fun _ _ ↦ True

def compositeAP (N : ℕ) (L : Finset ℕ) (r : ℕ) :=
  countAP N L r fun p m ↦ ¬(m / p).Prime

def outerAP (N : ℕ) (L : Finset ℕ) (r : ℕ) :=
  countAP N L r fun p m ↦ ¬(m / p).Prime ∧ m ≤ p^3

theorem project (N : ℕ) (L : Finset ℕ) (r : ℕ) (half : Bool) :
    cost N L half r =
      ∑ p ∈ divisors N, ∑ q ∈ progression N L r p, tariff half p (N-r*q) := by
  refine sum_congr rfl fun p _ ↦ ?_
  rw [progression,sum_filter,region,sum_filter,sum_product,sum_singleton]
  refine sum_congr rfl fun q _ ↦ ?_
  simp only [term,rem]
  by_cases hr : r*q ≤ N <;> by_cases hd : pass L p (N-r*q) <;> simp [hr,hd]

theorem cost_half (N : ℕ) (L : Finset ℕ) (r : ℕ) :
    cost N L true r = allAP N L r - compositeAP N L r / 2 := by
  rw [project,allAP,compositeAP,countAP,countAP,sum_div,← sum_sub_distrib]
  refine sum_congr rfl fun p _ ↦ ?_
  rw [← sum_boole,← sum_boole,sum_div,← sum_sub_distrib]
  refine sum_congr rfl fun q _ ↦ ?_
  unfold tariff
  split_ifs <;> norm_num <;> grind

theorem cost_cubic (N : ℕ) (L : Finset ℕ) (r : ℕ) :
    cost N L false r = allAP N L r - outerAP N L r := by
  rw [project,allAP,outerAP,countAP,countAP,← sum_sub_distrib]
  refine sum_congr rfl fun p _ ↦ ?_
  rw [← sum_boole,← sum_boole,← sum_sub_distrib]
  refine sum_congr rfl fun q _ ↦ ?_
  unfold tariff
  split_ifs <;> norm_num <;> grind

theorem exact_discount (N : ℕ) (L : Finset ℕ) (r : ℕ) :
    rowCost N L r = allAP N L r - max (outerAP N L r) (compositeAP N L r / 2) := by
  rw [rowCost,cost_half,cost_cubic]
  rcases le_total (outerAP N L r) (compositeAP N L r / 2) with h|h
  · rw [max_eq_right h,min_eq_right (sub_le_sub_left h _)]
  rw [max_eq_left h,min_eq_left (sub_le_sub_left h _)]


def discount (N : ℕ) (L : Finset ℕ) (S : Finset ℕ) :=
  ∑ r ∈ S, max (outerAP N L r) (compositeAP N L r / 2)

theorem discount_lower (N : ℕ) (L S : Finset ℕ) :
    (∑ r ∈ S, compositeAP N L r) / 2 ≤ discount N L S := by
  rw [sum_div]
  exact sum_le_sum fun _ _ ↦ le_max_right _ _

theorem bill_eq (N : ℕ) (L S : Finset ℕ) :
    bill N L S = (∑ r ∈ S, allAP N L r) - discount N L S := by
  unfold bill discount
  simp only [exact_discount,sum_sub_distrib]

theorem price_by_progressions (hn : threshold ≤ N) (he : Even N) (hL : L ⊆ cutPrimes N) :
    6.946456282888364453383836369567007018557 * H N + saved N + gain N L +
      discount N L (small N) - (∑ r ∈ small N, allAP N L r) < Box100.price N := by
  have h := price_floor hn he hL
  rw [bill_eq] at h
  linarith only [h]


/-- The clipped negative row scores alone are bounded by one transfer error.
This statement does not apply to the sum of pointwise negative sieve payments. -/
theorem negative_cap (hn : threshold ≤ N) (he : Even N) :
    negative N ≤ H N / 10^241 := by
  let S := (small N).filter fun r ↦ score N {r} (tall N) ≤ 0
  have h : negative N = -score N S (tall N) := by
    unfold S
    rw [negative,← Variation100.row_add,sum_filter,← sum_neg_distrib]
    refine sum_congr rfl fun r _ ↦ ?_
    split
    · exact max_eq_right (neg_nonneg.mpr (by assumption))
    exact max_eq_left (neg_nonpos.mpr (le_of_not_ge (by assumption)))
  have hu := (abs_le.mp (Centered100.close hn he
    ((show S ⊆ small N from filter_subset _ _).trans (Box100.hs N))
    (Box100.ht hn) (Box100.hb hn))).2
  linarith only [h,hu,Nat.cast_nonneg (α:=ℝ) (Centered100.kept N S (tall N)).card]

/-- A failed target forces a numerical lower bound on the progression
counts, uniformly over the auxiliary cofactor sieve. -/
theorem forced (hn : threshold ≤ N) (he : Even N) (hL : L ⊆ cutPrimes N)
    (hf : (D b170 N : ℝ) ≤ 3439258/10^12 * H N) :
    6.946452843630364453383836369567007018556 * H N + saved N + gain N L +
        discount N L (small N) < ∑ r ∈ small N, allAP N L r := by
  have hd := Nat.cast_le (α:=ℝ) |>.mpr (Box100.box_le hn)
  linarith only [price_by_progressions hn he hL,hf,hd,(Box100.two_sided hn he).1,
    P13.hpos (above hn)]

#print axioms two_primes
#print axioms paid
#print axioms clean_le
#print axioms sharp_loss
#print axioms scan_le
#print axioms field_bound
#print axioms price_floor
#print axioms stripe_floor
#print axioms full_box
#print axioms exact_discount
#print axioms discount_lower
#print axioms price_by_progressions
#print axioms negative_cap
#print axioms forced
end Article169.A101N11
