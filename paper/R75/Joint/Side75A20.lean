import Nero74

/-! Project rank four onto the anchor and the two smallest remaining primes.
Only an ordered prime quotient is charged, with both payments deducted.
The numerical model in audit20.py is independent of these statements. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 65536
open scoped Classical
namespace Article169.Side75A20
open Finset Sift Base59 Anchor57 Filter
variable {N p : ℕ}

abbrev Cell := ℕ × ℕ × ℕ

def cells (N : ℕ) := (J12a.band N 0 ×ˢ primes N ×ˢ primes N).filter fun x =>
  shifted ≤ V04.size N x.2.1 ∧ x.2.1 < x.2.2 ∧
  0.411 < V04.size N x.1 + V04.size N x.2.1 + V04.size N x.2.2 ∧
  V04.size N x.1 + V04.size N x.2.1 + 2 * V04.size N x.2.2 < 1

def hits (N : ℕ) (x : Cell) := (primes N).filter fun p =>
  let d := x.1*x.2.1*x.2.2
  d ∣ N-p ∧ ((N-p)/d).Prime ∧ x.2.2 < (N-p)/d

def toll (N : ℕ) (x : Cell) : ℝ :=
  max 0 ((BN11.price N (x.1,x.2.1) - Base57.pay N x.2.2) / (0.178 + V04.size N x.1))

def orderedFour (N : ℕ) := ∑ x ∈ cells N, toll N x * ((hits N x).card : ℝ)

theorem witness (hn : threshold ≤ N) (hp : p ∈ active N 4) :
    ∃ x ∈ cells N, p ∈ hits N x ∧ BM19.boosted N p / R66A11.cap N p ≤ toll N x := by
  obtain ⟨r,s,t,u,hr,hs,hst,htu,pr,ps,pt,pu,he⟩ := BP01.ordered_factorization hp
  obtain ⟨ha,_,ht,_⟩ := BP02.pointwise hp hr hs hst htu
  have hcut := (BP02.bounds hp hr hs hst htu).2.2.2.1
  have hb := BP02.sum_sizes hp hr hs hst htu
  have h1 := BP19.size_lt_one (mem_filter.mp (R64A06.active_positive hp)).1
  have hm : r ∈ start N p := by simp [hr]
  have hd : 0 < r*s*t := Nat.mul_pos (Nat.mul_pos pr.pos ps.pos) pt.pos
  have hu : u < N := lt_of_le_of_lt (Nat.le_mul_of_pos_left u hd)
    (he ▸ (Nat.sub_lt (by have := (BP01.active_data hp).1; omega)
      (mem_filter.mp (mem_filter.mp (mem_filter.mp (mem_inter.mp
        (mem_filter.mp (mem_filter.mp (R64A06.active_positive hp)).1).1).1).1).1).2.pos))
  have hv := (mem_inter.mp (mem_filter.mp (mem_filter.mp (R64A06.active_positive hp)).1).1).1
  have hpr : p ∈ primes N := (mem_filter.mp (mem_filter.mp hv).1).1
  refine ⟨(r,s,t),mem_filter.mpr ⟨mem_product.mpr ⟨(mem_filter.mp hm).1,
    mem_product.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (hst.trans (htu.trans hu)),ps⟩,
    mem_filter.mpr ⟨mem_range.mpr (htu.trans hu),pt⟩⟩⟩,ha,hst,hcut,?_⟩,
    mem_filter.mpr ⟨hpr,?_⟩,?_⟩
  · dsimp only
    linarith only [hb,ht,h1]
  · dsimp only
    rw [he,Nat.mul_div_cancel_left _ hd]
    exact ⟨dvd_mul_right _ _,pu,htu⟩
  · rw [BP02.price_eq hn hp hr hs hst htu,R66A11.cap,hr,sum_singleton]
    exact le_max_right _ _

theorem four (hn : threshold ≤ N) : R66A11.rankWeight N 4 ≤ orderedFour N := by
  have h (p : ℕ) (hp : p ∈ active N 4) :
      BM19.boosted N p / R66A11.cap N p ≤
      ∑ x ∈ cells N, if p ∈ hits N x then toll N x else 0 := by
    obtain ⟨x,hx,hh,hb⟩ := witness hn hp
    have h0 := single_le_sum (s := cells N)
      (f := fun y => if p ∈ hits N y then toll N y else 0)
      (fun _ _ => ite_nonneg (le_max_left _ _) le_rfl) hx
    rw [ite_eq_left hh] at h0
    exact hb.trans h0
  have hi := sum_le_sum h
  rw [sum_comm] at hi
  refine hi.trans (sum_le_sum fun x _ => ?_)
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
  exact mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (card_le_card (fun _ hp => (mem_filter.mp hp).2))) (le_max_left _ _)

theorem ordered_floor : ∀ᶠ N : ℕ in atTop, Even N →
    0.624023958969034 * H N -
      ((∑ x ∈ R70A01.panel N, R70A01.fee N x * BP03.orderedActual N x) + orderedFour N)
    < (D b170 N : ℝ) := by
  filter_upwards [Sieve74.rank_eventual, eventually_ge_atTop threshold] with N h hn he
  exact lt_of_le_of_lt (sub_le_sub_left (add_le_add (R70A01.ordered hn) (four hn)) _) (h he)

/-- Signed charges on every clean single anchor above rank two. The omitted
nonpositive weights are significant even when the prime panels are sharp. -/
def higher (N : ℕ) := (single N).filter fun p => 3 ≤ (N-p).primeFactorsList.length

def signedCost (N : ℕ) :=
  ∑ p ∈ higher N, BM19.boosted N p / R66A11.cap N p

open private Article169.Recovery67.active_extra from Recovery67

theorem debit_signed (hn : threshold ≤ N) : Rank70.debit N ≤ signedCost N := by
  let A := active N 3 ∪ active N 4
  have heq : (higher N).filter (fun p => p ∈ BQ19.positive N) = A := by
    ext p
    constructor
    · intro h
      obtain ⟨hm,hp⟩ := mem_filter.mp h
      obtain ⟨hs,hk⟩ := mem_filter.mp hm
      have ho : p ∈ Single58.once N :=
        mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr
          ⟨(mem_filter.mp hs).1,(mem_filter.mp hp).2⟩,hk⟩,(mem_filter.mp hs).2⟩
      exact mem_union.mpr ((Single58.ranks hn ho).imp
        (fun h3 => mem_filter.mpr ⟨ho,h3⟩) (fun h4 => mem_filter.mpr ⟨ho,h4⟩))
    · intro h
      have hp := (mem_union.mp h).elim R64A06.active_positive R64A06.active_positive
      have hk : 3 ≤ (N-p).primeFactorsList.length := by
        rcases mem_union.mp h with h|h <;> have := (mem_filter.mp h).2 <;> omega
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp hp).1,hk⟩,hp⟩
  have hs : single N ⊆ Base57.clean N := filter_subset _ _
  have ha : A ⊆ Base57.clean N := by
    rw [← heq]
    exact (filter_subset _ _).trans ((filter_subset _ _).trans hs)
  have hd : Disjoint (active N 3) (active N 4) := by
    refine disjoint_left.mpr fun p h3 h4 => ?_
    have := (mem_filter.mp h3).2
    have := (mem_filter.mp h4).2
    omega
  have hv : Rank70.debit N = (A.card : ℝ) - ∑ p ∈ single N, Recovery67.extra N p := by
    unfold Rank70.debit Finish67.charge Finish67.spill R70A15.outside
    rw [sum_sdiff_eq_sub ha,sum_sdiff_eq_sub hs,sum_union hd,
      Article169.Recovery67.active_extra hn,Article169.Recovery67.active_extra hn,
      show A.card = _ from card_union_of_disjoint hd, Nat.cast_add]
    ring
  have hi : signedCost N + (∑ p ∈ higher N, Recovery67.extra N p) = (A.card:ℝ) := by
    unfold signedCost
    rw [← sum_add_distrib,← heq,← sum_boole]
    refine sum_congr rfl fun p hp => ?_
    obtain ⟨hc,h1⟩ := mem_filter.mp (mem_filter.mp hp).1
    obtain ⟨r,hr⟩ := card_eq_one.mp h1
    rw [Recovery67.extra,R66A11.slack,R66A11.singleton hn (mem_inter.mp hc).1 hr,
      R66A11.cap,hr,sum_singleton,card_singleton,Nat.choose_eq_zero_of_lt (by decide : 1 < 3)]
    push_cast
    ring
  have hb : (∑ p ∈ higher N, Recovery67.extra N p) ≤
      ∑ p ∈ single N, Recovery67.extra N p :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun _ hp _ => Recovery67.nonnegative hn (hs hp))
  linarith only [hv,hi,hb]

/-- The credit precedes the histogram relaxation and is disjoint from
the signed high ranks. Base58.triples also counts exceptional survivors. -/
def rebate (N : ℕ) := R70A15.outside N + 0.6 * Base58.triples N

theorem signed_floor (hn : threshold ≤ N) (he : Even N) :
    0.604145794023198 * H N + 0.60414579401715 * (H N / Real.log N) -
      9 * Charge55.totalErr N + rebate N - signedCost N < (D b170 N : ℝ) := by
  refine lt_of_lt_of_le ?_ (Nat.cast_le.mpr (Band59.lower_count hn
    (by norm_num [Band59.index,b170])))
  have hd := debit_signed hn
  unfold Rank70.debit at hd
  unfold rebate
  linarith only [hd,Rank70.short_raw hn he]

/-- A joint analytic hypothesis, not a computed bound. -/
theorem joint_test : ∀ᶠ N : ℕ in atTop, Even N →
    signedCost N - rebate N ≤ 0.604142354765197 * H N →
    (3439258:ℝ)/10^12 * H N < (D b170 N : ℝ) := by
  filter_upwards [Prefix54.eventual, eventually_ge_atTop threshold] with N hb hn he h
  have hp := P13.hpos (above hn)
  have hq := div_nonneg hp.le (Real.log_natCast_nonneg N)
  linarith only [signed_floor hn he,h,hp,hq,Band55.small_error hn hb]

#print axioms four
#print axioms ordered_floor
#print axioms debit_signed
#print axioms signed_floor
#print axioms joint_test
end Article169.Side75A20
