import Pair95
import B95N02
import B95N16
import Angle95

/-! Exact accounting for the switched logarithmic rows.
The discrepancy refund restores the whole triangle budget on its negative
rows. The unrefunded discrepancy is nonnegative. This gives a lower bound on
the sum of the three-prime count and its existing credit, to subtract from
the joint upper sieve on the opposite side. -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 750000
open scoped Classical
namespace Article169.A96N12
open Finset Real
open Square94 (part rest)
open A90N09.Joint (weight payment cutPrimes)
open A88N05 (region)
open A95N10 (cells prod used term u bill count refund)
open B95N20 (returned discrepancy rate saving room V excess credit)
open V04 (size)
variable {N m k : ℕ}

/-- The upper-sieve payment on a marked product is exactly one. -/
theorem unit_pay (hn : threshold ≤ N) {x : ℕ × ℕ} (h : x.1*x.2 ≤ N)
    (hf : ∀ t ∈ cutPrimes N, ¬ t ∣ N-x.1*x.2) :
    payment N (weight N) x = 1 := by
  have h1 : weight N 1 = 1 := T06.coeff_upper_one _ _ _
  have hmem := (A90N09.Joint.support hn (q:=1) (by rw [h1]; norm_num)).1
  unfold payment
  rw [sum_eq_single_of_mem 1 hmem,ite_eq_left (Subsingleton.elim _ _),h1]
  intro d hd hne
  split
  · rename_i he
    rw [ZMod.natCast_eq_natCast_iff] at he
    have hv := (Q10.dvd_sub_iff_modEq h).mpr he.symm
    by_contra hw
    have hs := (A90N09.Joint.support hn hw).2.2.1
    have hdiv := Nat.mem_divisors.mp (T05.coeff_support hw).1
    have hd0 : d ≠ 0 := (Nat.pos_of_dvd_of_pos hdiv.1 (Nat.pos_of_ne_zero hdiv.2)).ne'
    have hpr := Nat.minFac_prime hne
    exact hf d.minFac (hs (Nat.mem_primeFactors.mpr ⟨hpr,Nat.minFac_dvd d,hd0⟩))
      (dvd_trans (Nat.minFac_dvd d) hv)
  exact rfl

def mark (N m p : ℕ) := 1-size N m + size N p

theorem marks_exact (hn : threshold ≤ N) (hm : m ∈ part N (k+1)) :
    ∑ p ∈ m.primeFactors, mark N m p = 1 + (k:ℝ)*(1-size N m) := by
  obtain ⟨_,_,hs,hk,_⟩ := Switch95.data hn hm
  have eq : ∑ p ∈ m.primeFactors, size N p = size N m := by
    unfold size
    rw [← sum_div,← Real.log_prod (s:=m.primeFactors) (f:=fun p : ℕ ↦ (p:ℝ)) (fun p hp ↦
      (Nat.cast_pos.mpr (Nat.mem_primeFactors.mp hp).1.pos : (0:ℝ) < p).ne'),
      ← Nat.cast_prod,Nat.prod_primeFactors_of_squarefree hs]
  unfold mark
  rw [sum_add_distrib,eq,sum_const,nsmul_eq_mul,hk,Nat.cast_add,Nat.cast_one]
  ring

theorem mark_nn (hn : threshold ≤ N) (hm : m ∈ part N (k+1)) (p : ℕ) :
    0 ≤ mark N m p := by
  obtain ⟨h0,hlt,_⟩ := Switch95.data hn hm
  have h : size N m ≤ 1 := by
    rw [size,div_le_iff₀ (A95N10.logpos hn),one_mul]
    exact log_le_log (Nat.cast_pos.mpr (zero_lt_one.trans h0)) (Nat.cast_le.mpr hlt.le)
  exact add_nonneg (sub_nonneg.mpr h) (div_nonneg (log_natCast_nonneg _) (A95N10.logpos hn).le)

theorem cell_value (hn : threshold ≤ N) (hm : m ∈ part N 3)
    {x : ℕ × ℕ} (hx : x ∈ cells N m) :
    x.2 ∈ m.primeFactors ∧ term N x = mark N m x.2 := by
  obtain ⟨hr,hx⟩ := mem_filter.mp hx
  change x.1*x.2 = m at hx
  obtain ⟨hs,hp⟩ := mem_product.mp (mem_filter.mp hr).1
  obtain ⟨h0,hl,hf⟩ := A95N10.clean hn hm
  have pr := (A95N10.pinfo hn hp).1
  have h1 : (x.1:ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.zero_lt_of_lt
    (mem_Ioc.mp (A95N10.info hn hs).1).1) : (0:ℝ) < x.1).ne'
  have h2 : (x.2:ℝ) ≠ 0 := (Nat.cast_pos.mpr pr.pos : (0:ℝ) < x.2).ne'
  refine ⟨Nat.mem_primeFactors.mpr ⟨pr,hx ▸ dvd_mul_left _ _,(zero_lt_one.trans h0).ne'⟩,?_⟩
  rw [term,unit_pay hn (mem_filter.mp hr).2 (by rw [hx]; exact hf),mul_one,
    u,mark,←hx,size,size,size,Nat.cast_mul,log_mul h1 h2]
  ring

theorem cells_exact (hn : threshold ≤ N) (hm : m ∈ part N 3) :
    ∑ x ∈ cells N m, term N x = 1 + 2*(1-size N m) := by
  refine le_antisymm ?_ (B95N20.charge hn (B95N20.inside hn hm))
  have h := marks_exact (k:=2) hn hm
  norm_num at h
  rw [← h]
  apply sum_le_sum_of_injOn Prod.snd
  · intro x hx y hy e
    change x.2 = y.2 at e
    have hp := (Nat.mem_primeFactors.mp (cell_value hn hm hx).1).1.pos
    have eq : x.1*x.2 = y.1*y.2 := (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
    rw [← e] at eq
    exact Prod.ext (Nat.mul_right_cancel hp eq) e
  · intro p hp
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
    exact (cell_value hn hm hx).1
  · exact fun _ hx => (cell_value hn hm hx).2.le
  · exact fun p _ _ => mark_nn (k:=2) hn hm p

theorem used_exact (hn : threshold ≤ N) :
    ∑ x ∈ used N, term N x = ((part N 3).card:ℝ) + excess N (part N 3) := by
  have hd : (↑(part N 3) : Set ℕ).PairwiseDisjoint (cells N) := by
    intro i _ j _ hij
    refine disjoint_left.mpr fun x hi hj ↦ hij ?_
    exact (mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2
  unfold used excess
  rw [sum_biUnion hd,sum_congr rfl (fun _ hx => cells_exact hn hx),
    sum_add_distrib,sum_const,nsmul_eq_mul,mul_one]

#print axioms marks_exact
#print axioms used_exact

/-- Only the positive part of the discrepancy survives after all refunds. -/
def positive (N : ℕ) := ∑ s ∈ A95N10.S N, u N s * max 0 (discrepancy N s)

theorem positive_range (hn : threshold ≤ N) (he : Even N) :
    0 ≤ positive N ∧ positive N ≤ H N / 10^241 := by
  constructor
  · exact sum_nonneg fun s hs => mul_nonneg
      (B95N20.dp.le.trans (A95N10.info hn hs).2.2.1) (le_max_left _ _)
  refine le_trans ?_ (B95N20.transfer hn he
    (filter_subset (fun s => 0 ≤ discrepancy N s) (A95N10.S N)))
  rw [sum_filter]
  refine sum_le_sum fun s hs => ?_
  split
  next h =>
    rw [max_eq_right h]
    exact mul_le_of_le_one_left h (A95N10.info hn hs).2.2.2
  next h => rw [max_eq_left (le_of_not_ge h),mul_zero]

theorem bills (N : ℕ) :
    (∑ x ∈ region (A95N10.S N) (A95N10.P N) N, term N x) + returned N =
      rate N * (∑ s ∈ A95N10.S N, u N s * count N s) + positive N := by
  rw [A95N10.reindex,returned,positive,mul_sum,← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun s _ => ?_
  rcases le_total 0 (discrepancy N s) with h|h
  · rw [max_eq_right h,max_eq_left (neg_nonpos.mpr h),discrepancy]
    ring
  rw [max_eq_left h,max_eq_right (neg_nonneg.mpr h),discrepancy]
  ring

theorem triangle_identity (hn : threshold ≤ N) :
    ((part N 3).card:ℝ) + credit N = A94N20.coeff * V * H N + positive N := by
  have hs : used N ⊆ region (A95N10.S N) (A95N10.P N) N := by
    intro x hx
    obtain ⟨_,_,h⟩ := mem_biUnion.mp hx
    exact (mem_filter.mp h).1
  have hf := sum_sdiff (f:=term N) hs
  rw [used_exact hn] at hf
  have hid : V * A94N20.densitySave N + rate N * (V * ((N:ℝ) / log N)) =
      A94N20.coeff * V * H N := by
    unfold A94N20.densitySave rate Annulus94.epsilon A94N20.coeff A94N20.excCap H
    ring
  unfold credit refund saving room
  linarith only [hid,hf,bills N]

theorem triangle_floor (hn : threshold ≤ N) (he : Even N) :
    5.469455512045672216557322220481826916 * H N <
      ((part N 3).card:ℝ) + credit N := by
  rw [triangle_identity hn]
  refine lt_of_lt_of_le ?_ (le_add_of_nonneg_right (positive_range hn he).1)
  exact mul_lt_mul_of_pos_right (by norm_num [A94N20.coeff,A94N20.massCap,A94N20.excCap,V])
    (P13.hpos (above hn))

theorem triangle_interval (hn : threshold ≤ N) (he : Even N) :
    ((part N 3).card:ℝ) + credit N ∈ Set.Icc (A94N20.coeff * V * H N)
      (A94N20.coeff * V * H N + H N/10^241) := by
  rw [triangle_identity hn]
  exact ⟨le_add_of_nonneg_right (positive_range hn he).1,
    add_le_add_right (positive_range hn he).2 _⟩

#print axioms triangle_identity
#print axioms triangle_interval

/-- Four to six are disjoint from both the marked pairs and the triples. -/
def tail (N : ℕ) : ℝ :=
  ((part N 4).card:ℝ) + (part N 5).card + (part N 6).card

def spare (N : ℕ) : ℝ :=
  Composite94.saved N + A95N11.gain N + B95N11.bonus N / 2 +
    (A93N10.hits N).card + (A95N18.supplement N).card

theorem spare_nn (N : ℕ) : 0 ≤ spare N := by
  have h1 := Composite94.saved_nn N
  have h2 := A95N11.gain_nn N
  have h3 := B95N11.bonus_nn N
  unfold spare
  positivity

theorem tail_range (hn : threshold ≤ N) (he : Even N) :
    0 ≤ tail N ∧ tail N < 0.60550660871128313000001 * H N := by
  unfold tail
  constructor
  · positivity
  linarith only [B95N04.four hn he,B95N05.five hn he,High95.six hn he,P13.hpos (above hn)]

/-- Transfer the entire triangle cost to the right-hand sieve. -/
theorem partition (hn : threshold ≤ N) :
    ((B95N17.actual N).card:ℝ) + (B95N17.bad N).card + tail N + positive N - credit N =
    ((rest N).card:ℝ) - A94N20.coeff * V * H N := by
  have h := Pair95.split hn
  rw [B95N17.exact_count hn,Nat.cast_add] at h
  unfold tail
  linarith only [h,triangle_identity hn]

theorem part2_net (hn : threshold ≤ N) (he : Even N) :
    ((part N 2).card:ℝ) - credit N + tail N + positive N + Ceiling94.refund N <
      4.552625380661802235922678 * H N := by
  have hc := Nat.cast_le (α:=ℝ) |>.mpr (card_le_card
    (show rest N ⊆ Distinct94.composites N from filter_subset _ _))
  have ht := triangle_identity hn
  unfold A94N20.coeff A94N20.massCap A94N20.excCap V at ht
  unfold tail
  linarith only [hc,Ceiling94.upper hn he,Pair95.split hn,ht,P13.hpos (above hn)]

def refunds (N : ℕ) : ℝ :=
  spare N + (B95N17.bad N).card + positive N + Ceiling94.refund N

theorem refunds_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ refunds N :=
  add_nonneg (add_nonneg (add_nonneg (spare_nn N) (Nat.cast_nonneg _))
    (positive_range hn he).1) (Ceiling94.refund_nn hn)

/-- Signed gap for the *unchanged* Pair95 sufficient condition. -/
theorem quad_gap (hn : threshold ≤ N) (he : Even N) :
    ((B95N17.actual N).card:ℝ) - Pair95.quadLimit N + tail N + refunds N <
      3.680813827884115512492798 * H N := by
  have h := part2_net hn he
  rw [B95N17.exact_count hn,Nat.cast_add] at h
  unfold Pair95.quadLimit Pair95.limit Pair95.retained refunds spare
  linarith only [h,P13.hpos (above hn)]

theorem quad_plain (hn : threshold ≤ N) (he : Even N) :
    ((B95N17.actual N).card:ℝ) - Pair95.quadLimit N <
      3.680813827884115512492798 * H N := by
  linarith only [quad_gap hn he,(tail_range hn he).1,refunds_nn hn he]

/-- The unused part of the four-to-six-factor bound is also recoverable. -/
def balance (N : ℕ) := 0.60550660871128313000001 * H N - tail N

theorem balance_pos (hn : threshold ≤ N) (he : Even N) : 0 < balance N :=
  sub_pos.mpr (tail_range hn he).2

theorem quad_margin (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N +
      (Pair95.quadLimit N + balance N - (B95N17.actual N).card) < (D b170 N:ℝ) := by
  have h := Nat.cast_le (α:=ℝ) |>.mpr (A95N18.exact_split hn)
  push_cast at h
  have hs := Pair95.split hn
  rw [B95N17.exact_count hn,Nat.cast_add] at hs
  unfold Pair95.quadLimit Pair95.limit Pair95.retained balance tail
  linarith only [h,hs,B95N11.count hn he,B95N20.three hn he,B95N17.bad_tiny hn,
    P13.hpos (above hn)]

theorem strengthened_gap (hn : threshold ≤ N) (he : Even N) :
    ((B95N17.actual N).card:ℝ) - (Pair95.quadLimit N + balance N) + refunds N <
      3.075307219172832382492788 * H N := by
  unfold balance
  linarith only [quad_gap hn he]

#print axioms part2_net
#print axioms quad_gap
#print axioms quad_plain
#print axioms quad_margin
#print axioms strengthened_gap

/- Both sides of N = m + (N-m) compete for the *same* prime rows.
A product appearing in both orientations occupies a single place. -/
open Transfer95 (a)
open B95N02 (price selected)
open B95N14 (top)
open private Article169.B95N16.least from B95N16
open private Article169.B95N02.log_eq from B95N02
open private Article169.A94N20.eps from A94N20
open GoldbachBelowTwo.Lower170 (siftInd)
variable {l t : ℝ}

def opp (N : ℕ) := (rest N).image fun m => N-m
def pool (N : ℕ) := part N 2 ∪ opp N
def exponent (N m : ℕ) := size N m.minFac
def bin (N : ℕ) (l t : ℝ) :=
  (pool N).filter fun m => l ≤ exponent N m ∧ exponent N m ≤ t

lemma rest_lt (hn : threshold ≤ N) (hm : m ∈ rest N) : m < N :=
  (Distinct94.shape hn (mem_filter.mp (mem_filter.mp hm).1).1).1

lemma opposite_data (hn : threshold ≤ N) (hm : m ∈ rest N) :
    a ≤ exponent N (N-m) ∧ exponent N (N-m) ≤ top ∧
    ∃ q ∈ Transfer95.P N, (N-m).minFac ∈ Transfer95.P N ∧
      N-m = (N-m).minFac*q ∧ ∀ p ∈ cutPrimes N, ¬p ∣ m := by
  have ha := (mem_filter.mp (mem_filter.mp hm).1).1
  obtain ⟨hl,⟨r,q,hr,hq,hrq,eq,_⟩,_⟩ := Distinct94.shape hn ha
  have hN : 0 < (N:ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt (above hn))
  have hlog := A95N10.logpos hn
  have fit {p : ℕ} (hp : p.Prime) (hd : p ∣ N-m) : p ∈ Transfer95.P N := by
    have h := log_lt_log (rpow_pos_of_pos hN _) (B95N17.right_large hn ha hp hd)
    rw [log_rpow hN] at h
    have hle := Nat.le_of_dvd (Nat.sub_pos_of_lt hl) hd
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (hle.trans (Nat.sub_le _ _))),
      hp,by unfold a; linarith only [h,hlog]⟩
  have rp := fit hr (by rw [eq]; exact dvd_mul_right _ _)
  have qp := fit hq (by rw [eq]; exact dvd_mul_left _ _)
  have e : (N-m).minFac = r := by rw [eq,Article169.B95N16.least hr hq hrq]
  obtain ⟨x,hx,ht,_,hu,he⟩ := Angle95.orientation hn (mem_filter.mp ha).1
  have hd : x.1 ∣ N-m := by rw [←he,C86N05.rem,Nat.sub_sub_self hu];exact dvd_mul_right _ _
  have hrx := Nat.minFac_le_of_dvd (mem_filter.mp hx).2.1.two_le hd
  have ht' : exponent N (N-m) ≤ top := by
    refine le_trans (div_le_div_of_nonneg_right (log_le_log ?_
      (Nat.cast_le.mpr hrx)) hlog.le) ht
    rw [e]
    exact Nat.cast_pos.mpr hr.pos
  have guard : ∀ p ∈ cutPrimes N, ¬p ∣ m := by
    rcases mem_union.mp (Ceiling94.cover N (mem_filter.mp hm).1) with hw|hw
    · obtain ⟨y,hy,rfl⟩ := mem_image.mp hw
      exact (mem_filter.mp hy).2.2.2
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hw
    exact (mem_filter.mp (mem_filter.mp hy).1).2.2.2
  unfold exponent at *
  rw [e]
  exact ⟨(le_div_iff₀ hlog).mpr (mem_filter.mp rp).2.2,by rwa [e] at ht',q,qp,rp,eq,guard⟩

theorem pool_cover (hn : threshold ≤ N) :
    bin N l t ⊆ (selected N l t).image A95N14.product := by
  intro m hm
  obtain ⟨hm,hl,ht⟩ := mem_filter.mp hm
  rcases mem_union.mp hm with hm|hm
  · exact B95N02.cover hn (mem_filter.mpr ⟨hm,hl,ht⟩)
  obtain ⟨m,hrest,rfl⟩ := mem_image.mp hm
  obtain ⟨_,_,q,hq,hp,e,hf⟩ := opposite_data hn hrest
  have hmn : (N-m).minFac < N := by
    have h := Nat.mul_lt_mul_of_pos_left (mem_filter.mp hq).2.1.one_lt (mem_filter.mp hp).2.1.pos
    rw [mul_one,← e] at h
    exact h.trans_le (Nat.sub_le _ _)
  have hr : (N-m).minFac ∈ C86N05.strip N l t :=
    mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr hmn,(mem_filter.mp hp).2.1⟩,hl,ht⟩
  have hb : ((N-m).minFac,q) ∈ B95N02.box N l t :=
    mem_filter.mpr ⟨mem_product.mpr ⟨hr,hq⟩,e.symm.trans_le (Nat.sub_le _ _)⟩
  refine mem_image.mpr ⟨_,mem_filter.mpr ⟨hb,?_⟩,e.symm⟩
  simp only [Transfer95.test,B90N03.test,siftInd,C86N05.rem,← e,
    Nat.sub_sub_self (rest_lt hn hrest).le]
  exact ite_eq_left hf

def unused (N : ℕ) (l t : ℝ) := (selected N l t).filter
  fun x => A95N14.product x ∉ bin N l t

theorem joint_bin (hn : threshold ≤ N) (he : Even N)
    (hl : a ≤ l) (hlt : l ≤ t) (ht : t ≤ 0.5) :
    ((bin N l t).card:ℝ) + (unused N l t).card ≤ price l t * H N := by
  have h : bin N l t ⊆ ((selected N l t).filter fun x => A95N14.product x ∈ bin N l t).image
      A95N14.product := by
    intro m hm
    obtain ⟨x,hx,rfl⟩ := mem_image.mp (pool_cover hn hm)
    exact mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,hm⟩,rfl⟩
  have hc : (bin N l t).card + (unused N l t).card ≤ (selected N l t).card :=
    (Nat.add_le_add_right ((card_le_card h).trans card_image_le) _).trans_eq
      (card_filter_add_card_filter_not (fun x => A95N14.product x ∈ bin N l t))
  rw [←Nat.cast_add]
  exact (Nat.cast_le.mpr hc).trans (B95N02.sieve hn he hl hlt ht)

#print axioms joint_bin

theorem opp_card (hn : threshold ≤ N) : (opp N).card = (rest N).card := by
  unfold opp
  apply card_image_of_injOn
  intro m hm n hn' he
  have ha := rest_lt hn hm
  have hb := rest_lt hn hn'
  change N-m = N-n at he
  omega

theorem opp_sub (hn : threshold ≤ N) : opp N ⊆ bin N a top := by
  intro n hn'
  obtain ⟨m,hm,rfl⟩ := mem_image.mp hn'
  obtain ⟨hl,hu,_⟩ := opposite_data hn hm
  exact mem_filter.mpr ⟨mem_union_right _ (mem_image_of_mem _ hm),hl,hu⟩

set_option maxHeartbeats 2500000 in
theorem top_cost : price a top < 10.022080890786895935895 := by
  have h := Real.sum_range_sub_log_div_le (x:=(top-a)/(top+a-2*top*a))
    (by norm_num [top,a]) 45
  unfold price
  rw [Article169.B95N02.log_eq (by norm_num [a]) (by norm_num [top])
    (by norm_num [a]) (by norm_num [top])]
  norm_num [sum_range_succ,a,top,Transfer95.coeff,A86N05.kernel,Article169.A94N20.eps] at h ⊢
  linarith only [(abs_le.mp h).2]

def extraRows (N : ℕ) := (bin N a top \ opp N).card + (unused N a top).card

theorem joint_ceiling (hn : threshold ≤ N) (he : Even N) :
    ((rest N).card:ℝ) + (extraRows N:ℝ) < 10.022080890786895935895 * H N := by
  have h := congrArg (Nat.cast (R:=ℝ)) (card_sdiff_add_card_eq_card (opp_sub hn))
  rw [opp_card hn,Nat.cast_add] at h
  have hu := (joint_bin hn he (l:=a) (t:=top) le_rfl
    (by norm_num [a,top]) (by norm_num [top])).trans_lt
      (mul_lt_mul_of_pos_right top_cost (P13.hpos (above hn)))
  rw [extraRows,Nat.cast_add]
  linarith only [h,hu]

#print axioms joint_ceiling

def otherCredits (N : ℕ) : ℝ :=
  spare N + (B95N17.bad N).card + positive N + (extraRows N:ℝ)

theorem otherCredits_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ otherCredits N :=
  add_nonneg (add_nonneg (add_nonneg (spare_nn N) (Nat.cast_nonneg _))
    (positive_range hn he).1) (Nat.cast_nonneg _)

theorem joint_part2 (hn : threshold ≤ N) (he : Even N) :
    ((part N 2).card:ℝ) - credit N + tail N + positive N + (extraRows N:ℝ) <
      4.552625378741223719337678 * H N := by
  have ht := triangle_identity hn
  unfold A94N20.coeff A94N20.massCap A94N20.excCap V at ht
  unfold tail
  linarith only [joint_ceiling hn he,Pair95.split hn,ht,P13.hpos (above hn)]

theorem joint_quad (hn : threshold ≤ N) (he : Even N) :
    ((B95N17.actual N).card:ℝ) - Pair95.quadLimit N + tail N + otherCredits N <
      3.680813825963536995907798 * H N := by
  have h := joint_part2 hn he
  rw [B95N17.exact_count hn,Nat.cast_add] at h
  unfold Pair95.quadLimit Pair95.limit Pair95.retained otherCredits spare
  linarith only [h,P13.hpos (above hn)]

theorem joint_balance (hn : threshold ≤ N) (he : Even N) :
    ((B95N17.actual N).card:ℝ) - (Pair95.quadLimit N + balance N) + otherCredits N <
      3.075307217252253865907788 * H N := by
  unfold balance
  linarith only [joint_quad hn he]

theorem explicit (N : ℕ) (he : Even N) (hn : GoldbachBelowTwo.E 7 14000 ≤ N) :
    ((B95N17.actual N).card:ℝ) - Pair95.quadLimit N <
      3.680813825963536995907798 * GoldbachBelowTwo.H N := by
  rw [← Nero.e] at hn
  rw [← Nero.h]
  linarith only [joint_quad hn he,otherCredits_nn hn he,(tail_range hn he).1]

#print axioms joint_part2
#print axioms joint_quad
#print axioms joint_balance
#print axioms explicit

/- Bin union. Both orientations of a representation can lie in the same
family. The intersection and all rows from outside the two-factor part
are credited separately. -/
variable {ι : Type*}

def family (N : ℕ) (I : Finset ι) (L R : ι → ℝ) :=
  I.biUnion fun i => bin N (L i) (R i)

def charge (I : Finset ι) (L R : ι → ℝ) := ∑ i ∈ I, price (L i) (R i)
def idle (N : ℕ) (I : Finset ι) (L R : ι → ℝ) :=
  ∑ i ∈ I, ((unused N (L i) (R i)).card:ℝ)

theorem union_price (hn : threshold ≤ N) (he : Even N) (I : Finset ι) (L R : ι → ℝ)
    (h : ∀ i ∈ I, a ≤ L i ∧ L i ≤ R i ∧ R i ≤ 0.5) :
    ((family N I L R).card:ℝ) + idle N I L R ≤ charge I L R * H N := by
  have hu := sum_le_sum (s:=I) fun i hi =>
    joint_bin hn he (h i hi).1 (h i hi).2.1 (h i hi).2.2
  rw [sum_add_distrib,←sum_mul] at hu
  refine le_trans (add_le_add ?_ le_rfl) hu
  rw [← Nat.cast_sum]
  exact Nat.cast_le.mpr card_biUnion_le

def forward (N : ℕ) (F : Finset ℕ) := part N 2 ∩ F
def reverse (N : ℕ) (F : Finset ℕ) := (part N 2).filter fun m => N-m ∈ F
def excluded (N : ℕ) (F : Finset ℕ) := forward N F ∪ reverse N F
def doubleHit (N : ℕ) (F : Finset ℕ) := forward N F ∩ reverse N F
def extra (N : ℕ) (F : Finset ℕ) := ((rest N \ part N 2).filter fun m => N-m ∈ F)

theorem two_sides (hn : threshold ≤ N) (F : Finset ℕ) :
    (excluded N F).card + (doubleHit N F).card + 2*(extra N F).card ≤ 2*F.card := by
  let g := fun m : ℕ => N-m
  have sub : (extra N F).image g ⊆ F := by
    intro m hm
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hm
    exact (mem_filter.mp ht).2
  have inj : Set.InjOn g (rest N : Set ℕ) := by
    intro x hx y hy e
    have h₁ := rest_lt hn hx
    have h₂ := rest_lt hn hy
    change N-x = N-y at e
    omega
  have ex : extra N F ⊆ rest N := (filter_subset _ _).trans sdiff_subset
  have rv : reverse N F ⊆ rest N := (filter_subset _ _).trans (filter_subset _ _)
  have dis : Disjoint (forward N F) ((extra N F).image g) := by
    refine disjoint_left.mpr fun m hm hu => ?_
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hu
    have hw := (A95N07.complement hn (mem_inter.mp hm).1).2.2.1
    unfold g at hw
    rw [Nat.sub_sub_self (rest_lt hn (ex ht)).le] at hw
    exact (mem_sdiff.mp (mem_filter.mp ht).1).2 (mem_filter.mpr ⟨ex ht,hw⟩)
  have hf := card_le_card (union_subset (show forward N F ⊆ F from inter_subset_right) sub)
  rw [card_union_of_disjoint dis,card_image_of_injOn (inj.mono ex)] at hf
  have hr : (reverse N F ∪ extra N F).image g ⊆ F := by
    rw [image_union]
    refine union_subset ?_ sub
    intro m hm
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hm
    exact (mem_filter.mp ht).2
  have dd : Disjoint (reverse N F) (extra N F) :=
    disjoint_left.mpr fun _ hx hy =>
      (mem_sdiff.mp (mem_filter.mp hy).1).2 (mem_filter.mp hx).1
  have hh := card_le_card hr
  rw [card_image_of_injOn (inj.mono (union_subset rv ex)),card_union_of_disjoint dd] at hh
  rw [excluded,doubleHit,card_union_add_card_inter]
  omega

#print axioms two_sides
#print axioms union_price

theorem union_sides (hn : threshold ≤ N) (he : Even N) (I : Finset ι) (L R : ι → ℝ)
    (h : ∀ i ∈ I, a ≤ L i ∧ L i ≤ R i ∧ R i ≤ 0.5) :
    let F := family N I L R
    ((excluded N F).card:ℝ) + (doubleHit N F).card + 2*(extra N F).card +
      2*idle N I L R ≤ 2*charge I L R * H N := by
  have hs := Nat.cast_le (α:=ℝ) |>.mpr (two_sides hn (family N I L R))
  push_cast at hs
  dsimp only
  linarith only [hs,union_price hn he I L R h]

/-- Untouched original quadruples with neither product in the chosen bins. -/
def kept (N : ℕ) (F : Finset ℕ) := (B95N17.actual N).filter fun x =>
  B95N17.left x ∉ F ∧ N-B95N17.left x ∉ F

theorem actual_split (hn : threshold ≤ N) (F : Finset ℕ) :
    (B95N17.actual N).card ≤ (kept N F).card + (excluded N F).card := by
  have h : B95N17.actual N \ kept N F ⊆ B95N17.quads N :=
    sdiff_subset.trans (filter_subset _ _)
  have hs : (B95N17.actual N \ kept N F).image B95N17.left ⊆ excluded N F := by
    intro m hm
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hm
    obtain ⟨hx,hnk⟩ := mem_sdiff.mp hx
    have hh := mem_image_of_mem B95N17.left hx
    rw [B95N17.image hn] at hh
    have hp := (mem_filter.mp hh).1
    by_cases hf : B95N17.left x ∈ F
    · exact mem_union_left _ (mem_inter.mpr ⟨hp,hf⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨hp,Classical.byContradiction fun hn' =>
      hnk (mem_filter.mpr ⟨hx,hf,hn'⟩)⟩)
  have hc := card_le_card hs
  rw [card_image_of_injOn ((B95N17.unique N).mono h)] at hc
  have hh := card_sdiff_add_card_eq_card
    (show kept N F ⊆ B95N17.actual N from filter_subset _ _)
  omega

theorem family_margin (hn : threshold ≤ N) (he : Even N) (I : Finset ι) (L R : ι → ℝ)
    (h : ∀ i ∈ I, a ≤ L i ∧ L i ≤ R i ∧ R i ≤ 0.5) :
    let F := family N I L R
    (3439258:ℝ)/10^12 * H N + (Pair95.quadLimit N + balance N - 2*charge I L R * H N) +
      (doubleHit N F).card + 2*(extra N F).card + 2*idle N I L R <
      (D b170 N:ℝ) + (kept N F).card := by
  have hs := Nat.cast_le (α:=ℝ) |>.mpr (actual_split hn (family N I L R))
  rw [Nat.cast_add] at hs
  dsimp only
  linarith only [hs,quad_margin hn he,union_sides hn he I L R h]

def cut : ℝ := 0.1743725
def small (N : ℕ) := bin N a cut

theorem small_price : price a cut < 0.435904197666430069778 := by
  have h := Real.sum_range_sub_log_div_le (x:=(cut-a)/(cut+a-2*cut*a))
    (by norm_num [cut,a]) 10
  unfold price
  rw [Article169.B95N02.log_eq (by norm_num [a]) (by norm_num [cut])
    (by norm_num [a]) (by norm_num [cut])]
  norm_num [sum_range_succ,a,cut,Transfer95.coeff,A86N05.kernel,Article169.A94N20.eps] at h ⊢
  linarith only [(abs_le.mp h).2]

theorem small_margin (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N + 0.00000315744482658387388 * H N +
      Pair95.retained N + balance N + (doubleHit N (small N)).card +
      2*(extra N (small N)).card + 2*(unused N a cut).card <
        (D b170 N:ℝ) + (kept N (small N)).card := by
  have hs := Nat.cast_le (α:=ℝ) |>.mpr (actual_split hn (small N))
  rw [Nat.cast_add] at hs
  have ht := Nat.cast_le (α:=ℝ) |>.mpr (two_sides hn (small N))
  push_cast at ht
  have hc : ((small N).card:ℝ) + (unused N a cut).card < 0.435904197666430069778 * H N :=
    (joint_bin hn he le_rfl (by norm_num [cut,a]) (by norm_num [cut])).trans_lt
      (mul_lt_mul_of_pos_right small_price (P13.hpos (above hn)))
  have h := quad_margin hn he
  unfold Pair95.quadLimit Pair95.limit at h
  linarith only [hs,ht,hc,h,P13.hpos (above hn)]

#print axioms actual_split
#print axioms family_margin
#print axioms small_margin

/-- In original coordinates both smaller primes must now exceed the new cutoff. -/
def interior (N : ℕ) := (B95N17.actual N).filter fun x =>
  (N:ℝ)^cut < (x.1.1:ℝ) ∧ (N:ℝ)^cut < (x.2.1:ℝ)

theorem kept_eq (hn : threshold ≤ N) : kept N (small N) = interior N := by
  ext x
  rw [kept,interior,mem_filter,mem_filter]
  apply and_congr_right
  intro hx
  have hq := (mem_filter.mp (mem_filter.mp hx).1).2
  obtain ⟨pa,pb,pr,pq,hab,hrq,_,hs,_,_,_⟩ := hq
  have hl := mem_image_of_mem B95N17.left hx
  rw [B95N17.image hn] at hl
  have hp := (mem_filter.mp hl).1
  have hrest : B95N17.left x ∈ rest N := (mem_filter.mp hp).1
  have h1 : B95N17.left x ∈ pool N := mem_union_left _ hp
  have h2 : N-B95N17.left x ∈ pool N := mem_union_right _ (mem_image_of_mem _ hrest)
  have h3 : a ≤ exponent N (B95N17.left x) := by
    have h := (B95N02.min_data hn hp).1
    exact (le_div_iff₀ (A95N10.logpos hn)).mpr (mem_filter.mp h).2.2
  have h4 := (opposite_data hn hrest).1
  have iff' {t p : ℕ} (h : t ∈ pool N) (ha : a ≤ exponent N t)
      (he : t.minFac = p) (pr : p.Prime) : t ∉ small N ↔ (N:ℝ)^cut < (p:ℝ) := by
    have hN : (0:ℝ) < N := Nat.cast_pos.mpr (Nat.zero_lt_of_lt (above hn))
    simp only [small,bin,mem_filter,h,ha,true_and,not_le]
    rw [exponent,he,size,lt_div_iff₀ (A95N10.logpos hn),
      ← log_lt_log_iff (rpow_pos_of_pos hN _) (Nat.cast_pos.mpr pr.pos),log_rpow hN]
  have he : N-B95N17.left x = x.2.1*x.2.2 := by unfold B95N17.left; omega
  exact and_congr (iff' h1 h3 (Article169.B95N16.least pa pb hab.le) pa)
    (iff' h2 h4 (by rw [he,Article169.B95N16.least pr pq hrq.le]) pr)

theorem interior_margin (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N + 0.00000315744482658387388 * H N +
      Pair95.retained N + balance N + (doubleHit N (small N)).card +
      2*(extra N (small N)).card + 2*(unused N a cut).card <
        (D b170 N:ℝ) + (interior N).card := by
  rw [← kept_eq hn]
  exact small_margin hn he

theorem interior_bound (hn : threshold ≤ N) (he : Even N) :
    0.00000659670282658387388 * H N + Pair95.retained N + balance N <
      (D b170 N:ℝ) + (interior N).card := by
  linarith only [interior_margin hn he,Nat.cast_nonneg (α:=ℝ) (doubleHit N (small N)).card,
    Nat.cast_nonneg (α:=ℝ) (extra N (small N)).card,Nat.cast_nonneg (α:=ℝ) (unused N a cut).card]

theorem forced (hn : threshold ≤ N) (he : Even N)
    (hd : (D b170 N:ℝ) ≤ (3439258:ℝ)/10^12 * H N) :
    0.00000315744482658387388 * H N + Pair95.retained N + balance N <
      ((interior N).card:ℝ) := by
  linarith only [hd,interior_bound hn he]

#print axioms kept_eq
#print axioms interior_margin
#print axioms forced

/-- Exact signed obstruction. The occurrence of the three-factor credit
inside Pair95.quadLimit has already been accounted for in the coefficient. -/
theorem exact_gap (hn : threshold ≤ N) :
    ((B95N17.actual N).card:ℝ) - Pair95.quadLimit N + tail N +
      spare N + (B95N17.bad N).card + positive N =
    ((rest N).card:ℝ) -
      (A94N20.coeff * V + 0.8718115527776867234298806 - 1/10^150) * H N := by
  unfold Pair95.quadLimit Pair95.limit Pair95.retained spare
  linarith only [partition hn]

/-- Alternative estimates for the same unspent rows, combined without
adding overlapping refunds. -/
def recovered (N : ℕ) :=
  max (extraRows N:ℝ) (Ceiling94.refund N - 0.000000001920578516585 * H N)

theorem recovered_nn (N : ℕ) : 0 ≤ recovered N :=
  (Nat.cast_nonneg _).trans (le_max_left _ _)

theorem best_gap (hn : threshold ≤ N) (he : Even N) :
    ((B95N17.actual N).card:ℝ) - Pair95.quadLimit N + tail N +
      spare N + (B95N17.bad N).card + positive N + recovered N <
        3.680813825963536995907798 * H N := by
  rw [recovered,add_max,max_lt_iff]
  constructor
  · have h := joint_quad hn he
    unfold otherCredits at h
    linarith only [h]
  have h := quad_gap hn he
  unfold refunds at h
  linarith only [h]

#print axioms exact_gap
#print axioms best_gap
#print axioms balance_pos
#print axioms otherCredits_nn
#print axioms recovered_nn
end Article169.A96N12
