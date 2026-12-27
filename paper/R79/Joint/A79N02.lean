import Close78
import B76N18
import A78N01

/-! First occupied side of the signed balance. A rank-four complement
with a single side in band two must lose at least 0.003. We price the
first occupied band by nested cubic inclusion-exclusion, retain the
entire prepaid fee, and keep all overpayment as an explicit refund. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 18000000
open scoped Classical
namespace Article169.A79N02
open Finset Real Sift Base57 Charge55 BQ16 Tables
open V04 (size)
open private Article169.BQ16.side_eq from Route60.Q16
open private Article169.A77N01.covered from A77N01
open private Article169.A76N18.counts Article169.A76N18.missed from A76N18
open private Article169.B76N18.band1 Article169.B76N18.band2
  Article169.B76N18.mass_eq from B76N18
variable {N p q r : ℕ}

def first (a b : ℕ) : ℝ :=
  (b:ℝ) - (a:ℝ)*b + (a.choose 2:ℝ)*b - (b.choose 2:ℝ) +
    (a:ℝ)*b.choose 2 + (b.choose 3:ℝ)

private theorem cert : ∀ a ∈ range 12, ∀ b ∈ range 12,
    (if a = 0 ∧ 1 ≤ b then 1 else 0) + a*b + b.choose 2 ≤
      b + a.choose 2*b + a*b.choose 2 + b.choose 3 := by decide +kernel

theorem first_lower {a b : ℕ} (ha : a ≤ 11) (hb : b ≤ 11) :
    (if a = 0 ∧ 1 ≤ b then (1:ℝ) else 0) ≤ first a b := by
  have h := cert a (mem_range.mpr (by omega)) b (mem_range.mpr (by omega))
  unfold first
  split_ifs at * <;>
    (have hh := Nat.cast_le (α := ℝ) |>.mpr h; push_cast at hh; linarith only [hh])

def price (N p : ℕ) : ℝ :=
    0.175 * first (countAt N p 0) (Base60.b N p) +
    0.003 * first (countAt N p 0) (countAt N p 1) +
    0.003 * ((countAt N p 2).choose 2:ℝ)

private theorem data (hs : p ∈ V20.survivors N) :
    0 ≤ price N p ∧
    (countAt N p 0 = 0 → 1 ≤ Base60.b N p →
      (if countAt N p 1 = 0 ∧ countAt N p 2 = 1 then (0.175:ℝ) else 0.178) ≤ price N p) := by
  have h := Clip76.cap hs
  have e := Article169.BQ16.side_eq hs
  have h1 := first_lower (a:=countAt N p 0) (b:=Base60.b N p) (by omega) (by omega)
  have h2 := first_lower (a:=countAt N p 0) (b:=countAt N p 1) (by omega) (by omega)
  have h3 := Nat.cast_nonneg (α:=ℝ) ((countAt N p 2).choose 2)
  unfold price
  constructor
  · split_ifs at h1 h2 <;> linarith only [h1,h2,h3]
  intro hz hb
  rw [ite_eq_left ⟨hz,hb⟩] at h1
  by_cases hx : 1 ≤ countAt N p 1
  · rw [ite_eq_left ⟨hz,hx⟩] at h2
    split <;> linarith only [h1,h2,h3]
  rw [ite_eq_right (fun hh => hx hh.2)] at h2
  split
  · linarith only [h1,h2,h3]
  · have hu : (1:ℝ) ≤ (countAt N p 2).choose 2 := by
      exact_mod_cast Nat.choose_pos (show 2 ≤ countAt N p 2 by omega)
    linarith only [h1,h2,hu]

theorem price_nonneg (hs : p ∈ V20.survivors N) : 0 ≤ price N p := (data hs).1

theorem single_four (hn : threshold ≤ N) (hf : p ∈ Unified77.free N)
    (hk : (N-p).primeFactorsList.length = 4)
    (hx : countAt N p 1 = 0) (hy : countAt N p 2 = 1) :
    Exact78.raw N p < 0.175 := by
  have hr := BG09.score_rank (Support77.clean hn hf)
  rw [hk] at hr
  have hu := Exact78.side_cap N p
  rw [hx,hy] at hu
  unfold Exact78.raw
  push_cast at hr hu
  linarith only [hr,hu]

def rest (N p : ℕ) := max (Exact78.raw N p - price N p) 0
def pending (N : ℕ) := (Unified77.free N).filter fun p => 0 < rest N p
def three (N : ℕ) := ∑ p ∈ pending N, rest N p

/-- No rank four, no double side and no band-one incidence remains. -/
theorem support (hn : threshold ≤ N) (hp : p ∈ pending N) :
    p ∈ Balance78.rows N ∧ (N-p).primeFactorsList.length = 3 ∧
    countAt N p 1 = 0 ∧ countAt N p 2 ≤ 1 ∧
    rest N p ≤ (if countAt N p 2 = 1 then (0.003:ℝ) else 0.178) := by
  obtain ⟨hf,hr⟩ := mem_filter.mp hp
  have hs := (mem_inter.mp (Support77.clean hn hf)).1
  have hz := (mem_filter.mp hf).2
  have hu := Exact78.cap hn hs
  rw [Exact78.zero hz] at hu
  have ht : price N p < Exact78.raw N p := by
    unfold rest at hr
    exact sub_pos.mp ((lt_max_iff.mp hr).resolve_right (lt_irrefl _))
  have e := Article169.BQ16.side_eq hs
  have h : Base60.b N p = 0 ∨ (countAt N p 1 = 0 ∧ countAt N p 2 = 1) := by
    by_cases hb : Base60.b N p = 0
    · exact .inl hb
    have hv := (data hs).2 hz (by omega)
    by_contra! hh
    rw [ite_eq_right (fun hxy => (hh.2 hxy.1) hxy.2)] at hv
    linarith only [hu,ht,hv]
  have hx : countAt N p 1 = 0 := by omega
  have hy : countAt N p 2 ≤ 1 := by omega
  have fee : Balance78.fee N p = 0 := by
    interval_cases hh : countAt N p 2 <;> norm_num [Balance78.fee,Balance78.units,hx,hh,Nat.choose]
  have hp' : p ∈ Balance78.rows N := mem_filter.mpr ⟨hf,by
    rw [Balance78.weight,fee,sub_zero]
    exact (price_nonneg hs).trans_lt ht⟩
  obtain ⟨_,_,_,hk,_,_,hl,_⟩ := Cover78.geometry hn hp'
  have h2 (hy' : countAt N p 2 = 1) : 0.175 ≤ price N p := by
    have h0 := (data hs).2 hz (by omega)
    rwa [ite_eq_left ⟨hx,hy'⟩] at h0
  refine ⟨hp',hk.resolve_right (fun hk4 => ?_),hx,hy,?_⟩
  · have h' : countAt N p 2 = 1 := by omega
    exact (single_four hn hf hk4 hx h').not_ge ((h2 h').trans ht.le)
  rw [rest,max_eq_left (sub_nonneg.mpr ht.le)]
  split
  · rename_i hy'
    linarith only [h2 hy',hu]
  · linarith only [price_nonneg hs,hu]

def refund (N : ℕ) :=
    (∑ p ∈ V20.survivors N \ Unified77.free N, price N p) +
    ∑ p ∈ Unified77.free N, max (price N p - Exact78.raw N p) 0

theorem refund_nonneg (N : ℕ) : 0 ≤ refund N :=
  add_nonneg (sum_nonneg fun _ hp => price_nonneg (mem_sdiff.mp hp).1)
    (sum_nonneg fun _ _ => le_max_right _ _)

def debit (N : ℕ) := (∑ p ∈ V20.survivors N, price N p) - Balance78.spent N

/-- Exact signed identity, including the unused incidence outside the free set. -/
theorem account (hn : threshold ≤ N) :
    Cover78.net N = (500/89) * (debit N + three N - refund N) - 2*A78N17.plus00 N := by
  have sub : Unified77.free N ⊆ V20.survivors N := fun _ hp =>
    (mem_inter.mp (Support77.clean hn hp)).1
  have h : Exact78.signed N + refund N = (∑ p ∈ V20.survivors N, price N p) + three N := by
    unfold Exact78.signed refund three pending
    rw [← sum_sdiff sub,sum_filter,add_left_comm,add_assoc,← sum_add_distrib,← sum_add_distrib]
    refine congrArg (_ + ·) (sum_congr rfl fun p _ => ?_)
    by_cases h : price N p < Exact78.raw N p
    · rw [ite_eq_left (show 0 < rest N p from lt_max_of_lt_left (sub_pos.mpr h)),
        rest,max_eq_left (sub_nonneg.mpr h.le),max_eq_right (sub_nonpos.mpr h.le)]
      ring
    have he : rest N p = 0 := max_eq_right (sub_nonpos.mpr (le_of_not_gt h))
    rw [he,ite_self,max_eq_left (sub_nonneg.mpr (le_of_not_gt h))]
    ring
  unfold Cover78.net debit
  linarith only [h,Balance78.separate hn]

private theorem all_eq (N : ℕ) :
    (∑ p ∈ V20.survivors N, first (countAt N p 0) (Base60.b N p)) =
    B76N18.mass N - Base60.mixed N + Base60.missed N - Base60.sidePairs N +
      BQ14.sideTriples N + B76N18.cube N := by
  rw [Article169.B76N18.mass_eq]
  simp only [first,Base60.mixed,Base60.missed,Base60.sidePairs,BQ14.sideTriples,
    B76N18.cube,← sum_add_distrib,← sum_sub_distrib]
  rfl

private theorem one_eq (N : ℕ) :
    (∑ p ∈ V20.survivors N, first (countAt N p 0) (countAt N p 1)) =
    J12a.bandCount N 1 - BQ16.cross N 0 1 + Fine66.tri N 1 0 - BQ16.diag N 1 +
      Fine66.tri N 0 1 + Fine66.cube N 1 := by
  rw [Article169.A76N18.counts]
  simp only [first,BQ16.cross,Fine66.tri,BQ16.diag,Fine66.cube,
    ← sum_add_distrib,← sum_sub_distrib]
  exact sum_congr rfl fun p _ => by rw [mul_comm (↑((countAt N p 0).choose 2) : ℝ)]

theorem moments (N : ℕ) :
    debit N =
    0.175 * (B76N18.mass N - Base60.mixed N + Base60.missed N - Base60.sidePairs N +
      BQ14.sideTriples N + B76N18.cube N) +
    0.003 * (J12a.bandCount N 1 - BQ16.cross N 0 1 + Fine66.tri N 1 0 - BQ16.diag N 1 +
      Fine66.tri N 0 1 + Fine66.cube N 1) -
    (0.0845 * BQ16.diag N 1 + 0.070 * BQ16.cross N 1 2 + 0.0525 * BQ16.diag N 2 +
      0.0115 * Fine66.cube N 2) := by
  simp only [debit,price,sum_add_distrib,← mul_sum,all_eq,one_eq,Balance78.spent_eq]
  unfold BQ16.diag
  ring

theorem debit_upper (hn : threshold ≤ N) (he : Even N) :
    debit N + 0.0115 * Fine66.cube N 2 ≤
      0.44858837695193336825 * H N + 8.025 * totalErr N := by
  rw [moments]
  linarith only [B76N18.first_upper hn he,B76N18.second_lower hn he,
    B76N18.cube_upper hn he,Article169.B76N18.band1 hn he,R66A08.pair01 hn he,
    R70A16.tri10 hn he,Rect64.pair11 hn he,R70A16.tri01 hn he,R70A16.cube1 hn he,
    Rect64.pair12 hn he,Rect64.pair22 hn he]

theorem net_upper (hn : threshold ≤ N) (he : Even N) :
    Cover78.net N ≤ (500/89) * (0.44858837695193336825 * H N + 8.025 * totalErr N +
      three N - refund N - 0.0115 * Fine66.cube N 2) - 2*A78N17.plus00 N := by
  rw [account hn]
  linarith only [debit_upper hn he]

/- Geometry on the original four-factor rows, before the cubic payment. -/
def four (N : ℕ) := (Balance78.rows N).filter fun p => (N-p).primeFactorsList.length = 4
def marked (N p : ℕ) := ((J12a.band N 1).filter fun q => q ∣ N-p) ∪
    ((J12a.band N 2).filter fun q => q ∣ N-p)
def other (N p : ℕ) := (N-p).primeFactors \ marked N p
def excess (N q : ℕ) : ℝ := max (size N q - 0.2945) 0

private theorem apart (N p : ℕ) :
    Disjoint ((J12a.band N 1).filter fun q => q ∣ N-p)
      ((J12a.band N 2).filter fun q => q ∣ N-p) := by
  refine disjoint_left.mpr fun q h1 h2 => ?_
  have a : level N q = 1 := (mem_filter.mp (mem_filter.mp h1).1).2
  have b : level N q = 2 := (mem_filter.mp (mem_filter.mp h2).1).2
  omega

private theorem marked_sub (hn : threshold ≤ N) (hf : p ∈ Unified77.free N) :
    marked N p ⊆ (N-p).primeFactors := by
  have hs := (mem_inter.mp (Support77.clean hn hf)).1
  have hm := (mem_filter.mp hs).2.1
  intro q hq
  rcases mem_union.mp hq with h|h <;>
    exact Nat.mem_primeFactors.mpr ⟨(Prime55.facts hn (mem_filter.mp (mem_filter.mp h).1).1).1,
      (mem_filter.mp h).2,(zero_lt_one.trans hm).ne'⟩

theorem four_split (hn : threshold ≤ N) (hp : p ∈ four N) :
    (marked N p).card = Base60.b N p ∧
    (other N p).card + Base60.b N p = 4 ∧
    1 ≤ Base60.b N p ∧ Base60.b N p ≤ 2 ∧
    Balance78.weight N p + Balance78.fee N p +
      (∑ q ∈ other N p, Base57.pay N q) = 0.178 := by
  obtain ⟨hm,hk⟩ := mem_filter.mp hp
  have hc := Support77.clean hn (mem_filter.mp hm).1
  have hs := (mem_inter.mp hc).1
  obtain ⟨_,_,_,_,_,hb,hl,_⟩ := Cover78.geometry hn hm
  have he : (marked N p).card = Base60.b N p := by
    rw [marked,card_union_of_disjoint (apart N p),Article169.BQ16.side_eq hs]; rfl
  have hg := (BG19.clean_sizes hc).1
  refine ⟨he,?_,by omega,hb,?_⟩
  · rw [other,card_sdiff_of_subset (marked_sub hn (mem_filter.mp hm).1),he]
    omega
  rw [Balance78.weight,sub_add_cancel,Exact78.raw,score,Base57.cost,other,
    sum_sdiff_eq_sub (marked_sub hn (mem_filter.mp hm).1),marked,sum_union (apart N p),Exact78.side_eq]
  ring

/-- A subset of unmarked factors must finance the whole remaining fee. -/
theorem cut (hn : threshold ≤ N) (hp : p ∈ four N) {t : Finset ℕ}
    (ht : t ⊆ other N p) :
    0.2945 * t.card - 0.178 + Balance78.fee N p + Balance78.weight N p ≤
      ∑ q ∈ t, size N q := by
  have h := (sum_le_sum_of_subset_of_nonneg (f:=Base57.pay N) ht
    fun _ _ _ => le_max_left _ _)
  have h' : (∑ q ∈ t, (0.2945 - size N q)) ≤ ∑ q ∈ t, Base57.pay N q :=
    sum_le_sum fun _ _ => le_max_right _ _
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul] at h'
  linarith only [h,h',(four_split hn hp).2.2.2.2]

theorem pair_cut (hn : threshold ≤ N) (hp : p ∈ four N)
    (hq : q ∈ other N p) (hr : r ∈ other N p) (hne : q ≠ r) :
    0.411 + Balance78.fee N p + Balance78.weight N p ≤ size N q + size N r := by
  have h := cut hn hp (show ({q,r}:Finset ℕ) ⊆ other N p from
    insert_subset hq (singleton_subset_iff.mpr hr))
  rw [sum_pair hne,card_pair hne] at h
  push_cast at h
  linarith only [h]

theorem no_two_low (hn : threshold ≤ N) (hp : p ∈ four N) :
    ((other N p).filter fun q => size N q ≤ 0.2055).card ≤ 1 := by
  refine card_le_one.mpr fun q hq r hr => ?_
  obtain ⟨hq,hq'⟩ := mem_filter.mp hq
  obtain ⟨hr,hr'⟩ := mem_filter.mp hr
  by_contra hne
  have hf : 0 ≤ Balance78.fee N p := by unfold Balance78.fee; positivity
  linarith only [pair_cut hn hp hq hr hne,hq',hr',hf,(mem_filter.mp (mem_filter.mp hp).1).2]

/-- Exact surcharge per remaining factor for the classes 11, 12 and 22. -/
theorem double_cut (hn : threshold ≤ N) (hp : p ∈ four N)
    (hb : Base60.b N p = 2) (hq : q ∈ other N p) :
    0.172 + 0.0145 * countAt N p 1 + Balance78.weight N p ≤ size N q := by
  have hs := (mem_inter.mp (Support77.clean hn (mem_filter.mp (mem_filter.mp hp).1).1)).1
  rw [Article169.BQ16.side_eq hs] at hb
  have hf : Balance78.fee N p = 0.0555 + 0.0145 * countAt N p 1 := by
    have e : countAt N p 2 = 2 - countAt N p 1 := by omega
    have h : countAt N p 1 ≤ 2 := by omega
    rw [Balance78.fee,Balance78.units,e]
    interval_cases hh : countAt N p 1 <;> norm_num [Nat.choose]
  have h := cut hn hp (singleton_subset_iff.mpr hq)
  rw [sum_singleton,card_singleton,Nat.cast_one] at h
  linarith only [h,hf]

theorem four_identity (hn : threshold ≤ N) (hp : p ∈ four N) :
    Balance78.weight N p + Balance78.fee N p +
      (∑ q ∈ (N-p).primeFactors, excess N q) + (1 - size N (N-p)) = Exact78.side N p := by
  obtain ⟨hm,hk⟩ := mem_filter.mp hp
  have hc := Support77.clean hn (mem_filter.mp hm).1
  obtain ⟨hl,hs⟩ := BG19.clean_sizes hc
  have h : Base57.cost N p = ∑ q ∈ (N-p).primeFactors,
      (0.2945 - size N q + excess N q) := by
    refine sum_congr rfl fun q _ => ?_
    unfold Base57.pay y excess
    rcases le_total (size N q) 0.2945 with h|h
    · rw [max_eq_right (sub_nonneg.mpr h),max_eq_right (sub_nonpos.mpr h),add_zero]
    · rw [max_eq_left (sub_nonpos.mpr h),max_eq_left (sub_nonneg.mpr h)]
      ring
  rw [sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,hl,hk,hs] at h
  rw [Balance78.weight,sub_add_cancel,Exact78.raw,score,h]
  push_cast
  ring

theorem large_cut (hn : threshold ≤ N) (hp : p ∈ four N)
    (hq : q ∈ (N-p).primeFactors) :
    size N q + Balance78.weight N p + Balance78.fee N p < 0.2945 + Exact78.side N p := by
  have hl := (mem_filter.mp (mem_filter.mp (mem_filter.mp hp).1).1).1
  obtain ⟨h0,hr,_⟩ := mem_filter.mp hl
  obtain ⟨hpr,hlt,_⟩ := Exceptions.conditions h0 hr
  have hm := Nat.sub_lt (hpr.pos.trans hlt) hpr.pos
  have hsize : size N (N-p) < 1 := by
    rw [size,div_lt_one (log_pos (by exact_mod_cast hr.1.trans hm))]
    exact log_lt_log (by exact_mod_cast zero_lt_one.trans hr.1) (by exact_mod_cast hm)
  have he : size N q - 0.2945 ≤ ∑ r ∈ (N-p).primeFactors, excess N r :=
    (le_max_left _ _).trans (single_le_sum (f:=excess N) (fun _ _ => le_max_right _ _) hq)
  linarith only [hsize,he,four_identity hn hp]

theorem first_cut (hn : threshold ≤ N) (hp : p ∈ four N) (hb : Base60.b N p = 1)
    (hq : q ∈ (N-p).primeFactors) :
    size N q + Balance78.weight N p + 0.0145 * countAt N p 2 < 0.484 := by
  have hs := (mem_inter.mp (Support77.clean hn (mem_filter.mp (mem_filter.mp hp).1).1)).1
  rw [Article169.BQ16.side_eq hs] at hb
  have h : (countAt N p 1:ℝ) + countAt N p 2 = 1 := by exact_mod_cast hb
  have hf : 0 ≤ Balance78.fee N p := by unfold Balance78.fee; positivity
  linarith only [large_cut hn hp hq,Exact78.side_cap N p,h,hf]


/- The second account shares the marks already paid on the rough pool.
They pay the single-side fourth rank with a strict surplus. -/
open A78N01 (mark start broad)
open B76N01 (ticket)
private def takeMark (N p q : ℕ) :=
  if start N p ≤ size N q then ticket 0.459 (size N q) else 0

private theorem take_nn (N p q : ℕ) : 0 ≤ takeMark N p q := by
  unfold takeMark
  split
  · exact le_max_left _ _
  · exact le_rfl

private theorem remaining_size (hn : threshold ≤ N) (hf : p ∈ Unified77.free N) :
    (∑ r ∈ other N p, size N r) + 0.105 * countAt N p 1 + 0.1195 * countAt N p 2 < 1 := by
  have hc := Support77.clean hn hf
  obtain ⟨h0,hr,_⟩ := mem_filter.mp (mem_filter.mp hf).1
  obtain ⟨hpr,hlt,_⟩ := Exceptions.conditions h0 hr
  have hm := Nat.sub_lt (hpr.pos.trans hlt) hpr.pos
  have hsize : size N (N-p) < 1 := by
    rw [size,div_lt_one (log_pos (by exact_mod_cast hr.1.trans hm))]
    exact log_lt_log (by exact_mod_cast zero_lt_one.trans hr.1) (by exact_mod_cast hm)
  have h : (∑ q ∈ marked N p, (0.2945 - size N q)) ≤ Exact78.side N p := by
    rw [Exact78.side_eq,← sum_union (apart N p)]
    exact sum_le_sum fun _ _ => le_max_right _ _
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,marked,card_union_of_disjoint (apart N p),Nat.cast_add] at h
  change (countAt N p 1 + (countAt N p 2:ℝ))*0.2945 - (∑ q ∈ marked N p, size N q) ≤ _ at h
  rw [other,sum_sdiff_eq_sub (marked_sub hn hf),(BG19.clean_sizes hc).2]
  linarith only [h,hsize,Exact78.side_cap N p]

private def shortFall (N p q : ℕ) : ℝ :=
  if size N q ≤ 0.2055 then (if Base60.b N p = 1 then 0.017919 else 0) else 0

private theorem allowance (hn : threshold ≤ N) (hp : p ∈ four N) :
    (∑ q ∈ other N p, shortFall N p q) ≤
      (if Base60.b N p = 1 then (0.017919:ℝ) else 0) := by
  unfold shortFall
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  have h : (((other N p).filter fun q => size N q ≤ 0.2055).card:ℝ) ≤ 1 := by
    exact_mod_cast no_two_low hn hp
  split <;> linarith only [h]

private theorem apply_mark (hn : threshold ≤ N) (hp : p ∈ four N)
    (hw : Base60.b N p = 2 → 0.013 ≤ Balance78.weight N p)
    (hq : q ∈ other N p) :
    (0.637:ℝ)/3 - 0.459 * size N q ≤
      Base57.pay N q + takeMark N p q + shortFall N p q := by
  have hle : start N p ≤ 0.185 := by unfold start; split <;> norm_num [A77N01.lo]
  have hn0 : 0 ≤ shortFall N p q := by unfold shortFall; split_ifs <;> norm_num
  by_cases h : start N p ≤ size N q
  · rw [takeMark,ite_eq_left h]
    have ht : (0.178+0.459)/3 - 0.459 * size N q - Base57.pay N q ≤
        ticket 0.459 (size N q) := le_max_right _ _
    linarith only [ht,hn0]
  have hb : Base60.b N p = 1 := by
    obtain ⟨_,_,hl,hu,_⟩ := four_split hn hp
    by_contra h1
    have h2 : Base60.b N p = 2 := by omega
    linarith only [double_cut hn hp h2 hq,hw h2,hle,h,Nat.cast_nonneg (α:=ℝ) (countAt N p 1)]
  rw [shortFall,ite_eq_left (by linarith only [h,hle]),ite_eq_left hb]
  have hr : 0.2945-size N q ≤ Base57.pay N q := le_max_right _ _
  linarith only [hr,h,hle,take_nn N p q]

theorem mark_credit (hn : threshold ≤ N) (hp : p ∈ four N)
    (hw : Base60.b N p = 2 → 0.013 ≤ Balance78.weight N p) :
    Balance78.weight N p + Balance78.fee N p +
      0.459*(0.105 * countAt N p 1 + 0.1195 * countAt N p 2) +
      (0.637/3) * (4-(Base60.b N p:ℝ)) <
    mark N p + 0.637 + (if Base60.b N p = 1 then (0.017919:ℝ) else 0) := by
  have hg := sum_le_sum (s:=other N p) fun _ hq => apply_mark hn hp hw hq
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,← mul_sum,sum_add_distrib,sum_add_distrib] at hg
  have hl : ((other N p).card:ℝ) + Base60.b N p = 4 := by exact_mod_cast (four_split hn hp).2.1
  have hm : (∑ q ∈ other N p, takeMark N p q) ≤ mark N p :=
    sum_le_sum_of_subset_of_nonneg (sdiff_subset (s:=(N-p).primeFactors) (t:=marked N p))
      (fun _ _ _ => take_nn N p _)
  linarith only [hg,hl,hm,remaining_size hn (mem_filter.mp (mem_filter.mp hp).1).1,allowance hn hp,(four_split hn hp).2.2.2.2]

def supplement (N p : ℕ) : ℝ :=
  (188660/6000000) * ((countAt N p 1).choose 2:ℝ) +
  (235727/6000000) * ((countAt N p 1:ℝ) * countAt N p 2) +
  (282794/6000000) * ((countAt N p 2).choose 2:ℝ)

def saved (N p : ℕ) : ℝ :=
  if Base60.b N p = 1 then 0.030276 + 0.0066555 * countAt N p 2 else 0

theorem four_paid (hn : threshold ≤ N) (hp : p ∈ four N) :
    Balance78.weight N p + saved N p < mark N p + supplement N p := by
  have hs := (mem_inter.mp (Support77.clean hn (mem_filter.mp (mem_filter.mp hp).1).1)).1
  have e := Article169.BQ16.side_eq hs
  obtain ⟨_,_,hl,hu,_⟩ := four_split hn hp
  by_cases hw : Base60.b N p = 2 → 0.013 ≤ Balance78.weight N p
  · have h := mark_credit hn hp hw
    have hc : (Base60.b N p = 1 ∧ countAt N p 1 = 1 ∧ countAt N p 2 = 0) ∨
        (Base60.b N p = 1 ∧ countAt N p 1 = 0 ∧ countAt N p 2 = 1) ∨
        (Base60.b N p = 2 ∧ countAt N p 1 = 2 ∧ countAt N p 2 = 0) ∨
        (Base60.b N p = 2 ∧ countAt N p 1 = 1 ∧ countAt N p 2 = 1) ∨
        (Base60.b N p = 2 ∧ countAt N p 1 = 0 ∧ countAt N p 2 = 2) := by omega
    rcases hc with ⟨a,x,y⟩|⟨a,x,y⟩|⟨a,x,y⟩|⟨a,x,y⟩|⟨a,x,y⟩ <;>
      norm_num [a,x,y,Balance78.fee,Balance78.units,saved,supplement,Nat.choose] at h ⊢ <;>
        linarith only [h]
  push Not at hw
  have hc : (countAt N p 1 = 2 ∧ countAt N p 2 = 0) ∨
      (countAt N p 1 = 1 ∧ countAt N p 2 = 1) ∨
      (countAt N p 1 = 0 ∧ countAt N p 2 = 2) := by omega
  rcases hc with ⟨x,y⟩|⟨x,y⟩|⟨x,y⟩ <;>
    norm_num [hw.1,x,y,saved,supplement,Nat.choose] <;>
      linarith only [hw.2,A78N01.mark_nn N p]

theorem supplement_nonneg (N p : ℕ) : 0 ≤ supplement N p := by
  unfold supplement
  positivity

theorem supplement_upper (hn : threshold ≤ N) (he : Even N) :
    (∑ p ∈ V20.survivors N, supplement N p) ≤
      0.018427677296194092 * H N + 0.047132333333334 * R70A12.markedErr N := by
  obtain ⟨a,b,c,ha,hb,hc,h,h11,h12,h22⟩ := A78N13.pair_prices hn he
  have herr : 0 ≤ R70A12.markedErr N := by
    linarith only [ha,hb,hc,h]
  have h' : (∑ p ∈ V20.survivors N, supplement N p) =
      (188660/6000000) * BQ16.diag N 1 + (235727/6000000) * BQ16.cross N 1 2 +
      (282794/6000000) * BQ16.diag N 2 := by
    simp only [supplement,BQ16.diag,BQ16.cross,sum_add_distrib,← mul_sum]
  rw [h']
  linarith only [h11,h12,h22,ha,hb,h,herr,P13.hpos (above hn)]

private theorem survivor (hn : threshold ≤ N) :
    Balance78.rows N ⊆ V20.survivors N := fun _ h =>
  (mem_inter.mp (Support77.clean hn (mem_filter.mp h).1)).1

private theorem included (hn : threshold ≤ N) :
    Balance78.rows N ⊆ broad N := fun _ hp =>
  mem_filter.mpr ⟨(mem_filter.mp (survivor hn hp)).1,(Cover78.geometry hn hp).2.2.2.2.1⟩

def fourRefund (N : ℕ) :=
  (∑ p ∈ four N, saved N p) +
    ∑ p ∈ V20.survivors N \ four N, supplement N p

theorem fourRefund_nonneg (N : ℕ) : 0 ≤ fourRefund N := by
  refine add_nonneg (sum_nonneg fun p _ => ?_) (sum_nonneg fun _ _ => supplement_nonneg _ _)
  unfold saved
  split <;> positivity

/-- Only the incremental cost after paying the existing triangle marks.
No unused pair incidence is consumed. -/
theorem four_increment (hn : threshold ≤ N) (he : Even N) :
    (∑ p ∈ four N, (Balance78.weight N p - mark N p)) + fourRefund N ≤
      0.018427677296194092 * H N + 0.047132333333334 * R70A12.markedErr N := by
  have hs : four N ⊆ V20.survivors N := (filter_subset _ _).trans (survivor hn)
  refine le_trans ?_ (supplement_upper hn he)
  rw [fourRefund,sum_sdiff_eq_sub hs]
  have h := sum_le_sum (s:=four N) fun _ hp => (four_paid hn hp).le
  rw [sum_add_distrib,sum_add_distrib] at h
  rw [sum_sub_distrib]
  linarith only [h]

/-- Signed remainder on rank three. The row set and every term are
independent of the auxiliary cubic first-band account. -/
def third (N : ℕ) := (Balance78.rows N).filter fun p => (N-p).primeFactorsList.length = 3
def tail (N : ℕ) := (∑ p ∈ third N, (Balance78.weight N p - mark N p - supplement N p)) -
  (∑ p ∈ broad N \ Balance78.rows N, mark N p) -
  (∑ p ∈ V20.survivors N \ Balance78.rows N, supplement N p) -
  (∑ p ∈ four N, saved N p) - Balance78.rebate N

theorem net_triangle (hn : threshold ≤ N) (he : Even N) :
    Cover78.net N ≤ (500/89) * (0.911115277296194092 * H N + 0.21957 * totalErr N +
      0.047132333333334 * R70A12.markedErr N + tail N) - 2*A78N17.plus00 N := by
  have splitRow (f : ℕ → ℝ) : (∑ p ∈ Balance78.rows N, f p) =
      (∑ p ∈ third N, f p) + ∑ p ∈ four N, f p := by
    rw [third,four,sum_filter,sum_filter,← sum_add_distrib]
    refine sum_congr rfl fun p hp => ?_
    rcases (Cover78.geometry hn hp).2.2.2.1 with h|h <;> simp [h]
  have h := sum_le_sum (s:=four N) fun _ hp => (four_paid hn hp).le
  rw [sum_add_distrib,sum_add_distrib] at h
  rw [Cover78.net,Balance78.charge,tail,sum_sdiff_eq_sub (included hn),
    sum_sdiff_eq_sub (survivor hn),sum_sub_distrib,sum_sub_distrib,
    splitRow (Balance78.weight N),splitRow (mark N),splitRow (supplement N)]
  linarith only [h,supplement_upper hn he,A78N01.sieve hn he]

theorem third_support (hn : threshold ≤ N) (hp : p ∈ third N)
    (h : 0 < Balance78.weight N p - mark N p - supplement N p) :
    1 ≤ Base60.b N p ∧ Base60.b N p ≤ 2 := by
  obtain ⟨hr,hk⟩ := mem_filter.mp hp
  refine ⟨?_,(Balance78.labels hn hr).1⟩
  by_contra! hem
  have hs := survivor hn hr
  rw [Article169.BQ16.side_eq hs] at hem
  have hl := (mem_filter.mp (mem_filter.mp hr).1).1
  have ht : Balance78.weight N p ≤ score N p := by
    have hh := Exact78.side_cap N p
    rw [show countAt N p 1 = 0 by omega,show countAt N p 2 = 0 by omega] at hh
    push_cast at hh
    have hn0 : 0 ≤ Balance78.fee N p := by unfold Balance78.fee; positivity
    unfold Balance78.weight Exact78.raw
    linarith only [hn0,hh]
  have ha : p ∈ BG11.active N := mem_filter.mpr
    ⟨mem_filter.mpr ⟨hl,hk⟩,(mem_filter.mp hr).2.trans_le ht⟩
  have hp' : p ∈ A77N01.roughPool N := mem_filter.mpr
    ⟨(mem_filter.mp hs).1,fun _ hq => BG11.least ha hq⟩
  rw [A78N01.mark,A78N01.start,ite_eq_left hp'] at h
  linarith only [ht,h,Article169.A77N01.covered ha,supplement_nonneg N p]

/-- The unbilled part of the cubic account is covered by the *original*
positive score, including the lone band-two case. -/
theorem rest_score (hn : threshold ≤ N) (hp : p ∈ pending N) : rest N p ≤ score N p := by
  obtain ⟨hr,_,hx,hy,_⟩ := support hn hp
  have hs := survivor hn hr
  have hz := (mem_filter.mp (mem_filter.mp hr).1).2
  have hu := Exact78.side_cap N p
  have h0 : Exact78.side N p ≤ price N p := by
    rw [hx] at hu
    rcases (show countAt N p 2 = 0 ∨ countAt N p 2 = 1 by omega) with h2|h2
    · rw [h2] at hu
      push_cast at hu
      linarith only [hu,price_nonneg hs]
    · have hb := Article169.BQ16.side_eq hs
      have ht := (data hs).2 hz (by omega)
      rw [ite_eq_left ⟨hx,h2⟩] at ht
      rw [h2] at hu
      push_cast at hu
      linarith only [hu,ht]
  have ht := (mem_filter.mp hp).2
  unfold rest Exact78.raw at ht ⊢
  have h' := (lt_max_iff.mp ht).resolve_right (lt_irrefl _)
  rw [max_eq_left h'.le]
  linarith only [h0]

theorem three_upper (hn : threshold ≤ N) : three N ≤ Base57.due N := by
  have hsub : pending N ⊆ Base57.trios N := fun _ hp => mem_filter.mpr
    ⟨(mem_filter.mp (mem_filter.mp hp).1).1,(support hn hp).2.1⟩
  exact (sum_le_sum (s:=pending N) fun _ hp => (rest_score hn hp).trans
    (le_max_left _ (0:ℝ))).trans (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => le_max_right _ _)

theorem net_numeric (hn : threshold ≤ N) (he : Even N) :
    Cover78.net N ≤ (500/89) * (1.34127597695193336825 * H N + 8.2531 * totalErr N -
      refund N - 0.0115 * Fine66.cube N 2) - 2*A78N17.plus00 N := by
  linarith only [net_upper hn he,three_upper hn,A77N01.due_upper hn he]

/- Joint payment. If a lone side is expensive, both of the other
factors are in the paid interval or beyond it. -/
theorem lone (hn : threshold ≤ N) (hf : p ∈ Unified77.free N) (hb : Base60.b N p = 1) :
    Exact78.raw N p ≤ mark N p + 0.1641384 - 0.0066554 * countAt N p 2 := by
  have hc := Support77.clean hn hf
  have hs := (mem_inter.mp hc).1
  have he := Article169.BQ16.side_eq hs
  have hy : (countAt N p 2:ℝ) ≤ 1 := by exact_mod_cast (show countAt N p 2 ≤ 1 by omega)
  by_cases hh : Exact78.raw N p ≤ 0.157483
  · linarith only [hh,hy,A78N01.mark_nn N p]
  have sub := marked_sub hn hf
  have h : Exact78.raw N p + (∑ q ∈ other N p, Base57.pay N q) = 0.178 := by
    rw [Exact78.raw,score,Base57.cost,other,sum_sdiff_eq_sub sub,marked,
      sum_union (apart N p),Exact78.side_eq]
    ring
  have hq (q : ℕ) (hq : q ∈ other N p) :
      (0.637:ℝ)/3 - 0.459 * size N q ≤ Base57.pay N q + takeMark N p q := by
    have hcost : 0.2945 - size N q ≤ ∑ q ∈ other N p, Base57.pay N q :=
      (le_max_right _ _).trans (single_le_sum (f:=Base57.pay N) (fun _ _ => le_max_left _ _) hq)
    have hle : start N p ≤ 0.185 := by unfold start; split <;> norm_num [A77N01.lo]
    rw [takeMark,ite_eq_left (by linarith only [hcost,h,hh,hle])]
    have ht : (0.178+0.459)/3 - 0.459 * size N q - Base57.pay N q ≤
        ticket 0.459 (size N q) := le_max_right _ _
    linarith only [ht]
  have hg := sum_le_sum hq
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,← mul_sum,sum_add_distrib] at hg
  have hm : (∑ q ∈ other N p, takeMark N p q) ≤ mark N p :=
    sum_le_sum_of_subset_of_nonneg (sdiff_subset (s:=(N-p).primeFactors) (t:=marked N p))
      (fun _ _ _ => take_nn N p _)
  have hm1 : (marked N p).card = 1 := by
    rw [marked,card_union_of_disjoint (apart N p)]; exact he.symm.trans hb
  have hl : (2:ℝ) ≤ (other N p).card := by
    rw [other,card_sdiff_of_subset sub,(BG19.clean_sizes hc).1,hm1]
    have hlow := (Pricing.live_rank hn (mem_filter.mp hf).1).1
    exact_mod_cast (show 2 ≤ (N-p).primeFactorsList.length - 1 by omega)
  have hx : (countAt N p 1:ℝ) + countAt N p 2 = 1 := by exact_mod_cast he.symm.trans hb
  linarith only [hg,h,hl,hm,remaining_size hn hf,hx,Nat.cast_nonneg (α:=ℝ) (countAt N p 2)]

def tariff (N p : ℕ) : ℝ :=
  0.157483 * first (countAt N p 0) (Base60.b N p) +
  0.0066554 * first (countAt N p 0) (countAt N p 1) +
  0.0138616 * ((countAt N p 1).choose 2:ℝ) +
  0.0138616 * ((countAt N p 1:ℝ) * countAt N p 2) +
  0.020517 * ((countAt N p 2).choose 2:ℝ)

theorem tariff_nn (hs : p ∈ V20.survivors N) : 0 ≤ tariff N p := by
  have h := Clip76.cap hs
  have e := Article169.BQ16.side_eq hs
  have h1 := first_lower (a:=countAt N p 0) (b:=Base60.b N p) (by omega) (by omega)
  have h2 := first_lower (a:=countAt N p 0) (b:=countAt N p 1) (by omega) (by omega)
  have l1 : 0 ≤ first (countAt N p 0) (Base60.b N p) := le_trans (by split <;> norm_num) h1
  have l2 : 0 ≤ first (countAt N p 0) (countAt N p 1) := le_trans (by split <;> norm_num) h2
  unfold tariff
  positivity

private theorem multi (hs : p ∈ V20.survivors N) (hz : countAt N p 0 = 0)
    (hb : 2 ≤ Base60.b N p) : 0.178 ≤ tariff N p := by
  have h := Clip76.cap hs
  have e := Article169.BQ16.side_eq hs
  have h1 := first_lower (a:=countAt N p 0) (b:=Base60.b N p) (by omega) (by omega)
  rw [ite_eq_left ⟨hz,by omega⟩] at h1
  have h2 := first_lower (a:=countAt N p 0) (b:=countAt N p 1) (by omega) (by omega)
  have ha := Nat.cast_nonneg (α:=ℝ) ((countAt N p 1).choose 2)
  have hc := Nat.cast_nonneg (α:=ℝ) ((countAt N p 2).choose 2)
  have hd : 0 ≤ (countAt N p 1:ℝ)*countAt N p 2 := by positivity
  unfold tariff
  by_cases hx : 1 ≤ countAt N p 1
  · rw [ite_eq_left ⟨hz,hx⟩] at h2
    by_cases ht : 2 ≤ countAt N p 1
    · have ht' : (1:ℝ) ≤ (countAt N p 1).choose 2 := by exact_mod_cast Nat.choose_pos ht
      linarith only [ht',hd,h1,h2,hc]
    have ht' : (1:ℝ) ≤ (countAt N p 1:ℝ)*countAt N p 2 := by
      exact_mod_cast Nat.mul_pos hx (show 1 ≤ countAt N p 2 by omega)
    linarith only [ht',ha,h1,h2,hc]
  rw [ite_eq_right (fun hh => hx hh.2)] at h2
  have ht' : (1:ℝ) ≤ (countAt N p 2).choose 2 := by
    exact_mod_cast Nat.choose_pos (show 2 ≤ countAt N p 2 by omega)
  linarith only [ht',ha,hd,h1,h2]

theorem joint_point (hn : threshold ≤ N) (hf : p ∈ Unified77.free N) :
    Exact78.raw N p ≤ mark N p + tariff N p := by
  have hs := (mem_inter.mp (Support77.clean hn hf)).1
  have hz := (mem_filter.mp hf).2
  have hu := Exact78.cap hn hs
  rw [Exact78.zero hz] at hu
  have he := Article169.BQ16.side_eq hs
  have hm := A78N01.mark_nn N p
  rcases (show Base60.b N p = 0 ∨ Base60.b N p = 1 ∨ 2 ≤ Base60.b N p by omega) with h|h|h
  · have hx : countAt N p 1 = 0 := by omega
    have hy : countAt N p 2 = 0 := by omega
    have side := Exact78.side_cap N p
    rw [hx,hy] at side
    push_cast at side
    have ht := tariff_nn hs
    by_cases hr : 0 < Exact78.raw N p
    · have hp : p ∈ pending N := mem_filter.mpr ⟨hf,by
        have h0 : price N p = 0 := by norm_num [price,first,h,hx,hy,hz,Nat.choose]
        rw [rest,h0,sub_zero,max_eq_left hr.le]; exact hr⟩
      have ha : p ∈ BG11.active N := mem_filter.mpr ⟨mem_filter.mpr
        ⟨(mem_filter.mp hf).1,(support hn hp).2.1⟩,by unfold Exact78.raw at hr; linarith only [hr,side]⟩
      have hp' : p ∈ A77N01.roughPool N := mem_filter.mpr
        ⟨(mem_filter.mp hs).1,fun _ hq => BG11.least ha hq⟩
      rw [A78N01.mark,A78N01.start,ite_eq_left hp',Exact78.raw]
      linarith only [Article169.A77N01.covered ha,ht,side]
    linarith only [hr,ht,hm]
  · have hl := lone hn hf h
    rcases (show (countAt N p 1 = 0 ∧ countAt N p 2 = 1) ∨
      (countAt N p 1 = 1 ∧ countAt N p 2 = 0) by omega) with ⟨x,y⟩|⟨x,y⟩ <;>
      norm_num [tariff,first,h,hz,x,y,Nat.choose] at hl ⊢ <;> linarith only [hl]
  · linarith only [multi hs hz h,hu,hm]

private theorem free_broad (hn : threshold ≤ N) : Unified77.free N ⊆ broad N := by
  intro p hf
  have hs := (mem_inter.mp (Support77.clean hn hf)).1
  have hz := (mem_filter.mp hf).2
  refine mem_filter.mpr ⟨(mem_filter.mp hs).1,fun r h => ?_⟩
  by_contra! hbad
  have he : level N r = 0 := (Q01.level_zero_iff N r).mpr
    (show size N r < 21/200 by linarith only [hbad])
  have hm : 0 ∈ V20.low N (N-p) := by
    rw [V20.low,List.mem_filter,marks,List.mem_insertionSort]
    exact ⟨List.mem_map.mpr ⟨r,List.mem_dedup.mpr ((Nat.mem_primeFactorsList
      (Nat.mem_primeFactors.mp h).2.2).mpr ⟨Nat.prime_of_mem_primeFactors h,
        Nat.dvd_of_mem_primeFactors h⟩),he⟩,by decide⟩
  have h0 : (V20.low N (N-p)).count 0 = 0 := (BN01.band_card hs (by decide : 0 < 16)).symm.trans hz
  exact (List.count_pos_iff.mpr hm).ne' h0

theorem tariff_upper (hn : threshold ≤ N) (he : Even N) :
    (∑ p ∈ V20.survivors N, tariff N p) - Balance78.spent N + 0.0115 * Fine66.cube N 2 ≤
      0.41165397794332700995421 * H N + 7.2193626 * totalErr N := by
  simp only [tariff,sum_add_distrib,← mul_sum,all_eq,one_eq,Balance78.spent_eq]
  have h := B76N18.first_upper hn he
  have j := B76N18.second_lower hn he
  have k := B76N18.cube_upper hn he
  have h1 := Rect64.pair11 hn he
  have h2 := Rect64.pair12 hn he
  have h3 := Rect64.pair22 hn he
  simp only [BQ16.diag,BQ16.cross] at h1 h2 h3 ⊢
  have h0 := R66A08.pair01 hn he
  unfold BQ16.cross at h0
  linarith only [h,j,k,h1,h2,h3,h0,Article169.B76N18.band1 hn he,
    R70A16.tri10 hn he,R70A16.tri01 hn he,R70A16.cube1 hn he]

def credit (N : ℕ) :=
    (∑ p ∈ broad N \ Unified77.free N, mark N p) +
    (∑ p ∈ V20.survivors N \ Unified77.free N, tariff N p) +
    ∑ p ∈ Unified77.free N, (mark N p + tariff N p - Exact78.raw N p)

def floorFour (N p : ℕ) : ℝ :=
    if Base60.b N p = 1 then 0.1944144 else 0.0620566 + 0.0066555 * countAt N p 2

theorem credit_point (hn : threshold ≤ N) (hp : p ∈ four N) :
    floorFour N p < mark N p + tariff N p - Exact78.raw N p := by
  have hf := (mem_filter.mp (mem_filter.mp hp).1).1
  have hz := (mem_filter.mp hf).2
  have hs := (mem_inter.mp (Support77.clean hn hf)).1
  have e := Article169.BQ16.side_eq hs
  obtain ⟨_,_,hl,hu,_⟩ := four_split hn hp
  have h := four_paid hn hp
  have hc : (Base60.b N p = 1 ∧ countAt N p 1 = 1 ∧ countAt N p 2 = 0) ∨
      (Base60.b N p = 1 ∧ countAt N p 1 = 0 ∧ countAt N p 2 = 1) ∨
      (Base60.b N p = 2 ∧ countAt N p 1 = 2 ∧ countAt N p 2 = 0) ∨
      (Base60.b N p = 2 ∧ countAt N p 1 = 1 ∧ countAt N p 2 = 1) ∨
      (Base60.b N p = 2 ∧ countAt N p 1 = 0 ∧ countAt N p 2 = 2) := by omega
  rcases hc with ⟨a,x,y⟩|⟨a,x,y⟩|⟨a,x,y⟩|⟨a,x,y⟩|⟨a,x,y⟩ <;>
    norm_num [a,x,y,hz,Balance78.weight,Balance78.fee,Balance78.units,saved,supplement,
      floorFour,tariff,first,Nat.choose] at h ⊢ <;> linarith only [h]

theorem credit_lower (hn : threshold ≤ N) :
    (∑ p ∈ four N, floorFour N p) ≤ credit N := by
  have sub : four N ⊆ Unified77.free N := fun _ hp => (mem_filter.mp (mem_filter.mp hp).1).1
  refine le_trans (sum_le_sum fun p hp => (credit_point hn hp).le) ?_
  refine le_trans (sum_le_sum_of_subset_of_nonneg sub (fun _ hf _ =>
    sub_nonneg.mpr (joint_point hn hf))) ?_
  exact le_add_of_nonneg_left (add_nonneg
    (sum_nonneg fun _ _ => A78N01.mark_nn _ _)
    (sum_nonneg fun _ hp => tariff_nn (mem_sdiff.mp hp).1))

theorem credit_nonneg (hn : threshold ≤ N) : 0 ≤ credit N := by
  refine le_trans (sum_nonneg fun p _ => ?_) (credit_lower hn)
  unfold floorFour
  split <;> positivity

/-- All three ranks of the moment polynomial are signed before
applying the sieve. The remaining credit includes every four-factor surplus. -/
theorem net_joint (hn : threshold ≤ N) (he : Even N) :
    Cover78.net N ≤ (500/89) * (1.30434157794332700995421 * H N + 7.4389326 * totalErr N -
      credit N - 0.0115 * Fine66.cube N 2) - 2*A78N17.plus00 N := by
  have sub : Unified77.free N ⊆ V20.survivors N := fun _ hp =>
    (mem_inter.mp (Support77.clean hn hp)).1
  have eq := Balance78.separate hn
  unfold Exact78.signed at eq
  rw [Cover78.net,credit,sum_sdiff_eq_sub (free_broad hn),sum_sdiff_eq_sub sub,
    sum_sub_distrib,sum_add_distrib]
  linarith only [eq,tariff_upper hn he,A78N01.sieve hn he]

theorem net_pure (hn : threshold ≤ N) (he : Even N) :
    Cover78.net N ≤ (500/89) * (1.30434157794332700995421 * H N + 7.4389326 * totalErr N) := by
  have hc : 0 ≤ Fine66.cube N 2 := sum_nonneg fun _ _ => Nat.cast_nonneg _
  linarith only [net_joint hn he,credit_nonneg hn,hc,A78N17.plus_nonneg N]

theorem count (hn : threshold ≤ N) (he : Even N) :
    0.07510365193186996 * H N + 5.53573939858681188 * (H N / log N) +
      A78N09.credit N + 2*A78N17.plus00 N - A78N09.net N - 4.475 * totalErr N -
      (500/89) * (1.30434157794332700995421 * H N + 7.4389326 * totalErr N -
        credit N - 0.0115 * Fine66.cube N 2) < (D b170 N:ℝ) := by
  linarith only [Effective78.other_count hn he,net_joint hn he]

#print axioms first_lower
#print axioms price_nonneg
#print axioms single_four
#print axioms support
#print axioms refund_nonneg
#print axioms account
#print axioms moments
#print axioms debit_upper
#print axioms net_upper
#print axioms four_split
#print axioms cut
#print axioms pair_cut
#print axioms no_two_low
#print axioms double_cut
#print axioms four_identity
#print axioms large_cut
#print axioms first_cut
#print axioms mark_credit
#print axioms four_paid
#print axioms supplement_nonneg
#print axioms supplement_upper
#print axioms fourRefund_nonneg
#print axioms four_increment
#print axioms net_triangle
#print axioms third_support
#print axioms rest_score
#print axioms three_upper
#print axioms net_numeric
#print axioms lone
#print axioms tariff_nn
#print axioms joint_point
#print axioms tariff_upper
#print axioms credit_point
#print axioms credit_lower
#print axioms credit_nonneg
#print axioms net_joint
#print axioms net_pure
#print axioms count
end Article169.A79N02
