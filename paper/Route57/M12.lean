import Route57.Anchor57
import Route57.M01
import Route57.M02
import Route57.M05
import Route57.M09
import Route57.M14
import Route57.M18

/-! Exact accounting for multiple anchors. The two orientations of a pair
share a single pair budget across the third and fourth ranks. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3500000
open scoped Classical
namespace Article169.BM12
open Finset Anchor57 Base57
variable {N p r q t j : ℕ}

/-- Debits of all factors other than the anchors. -/
abbrev outside := BM18.debit

/-- Retain the actual debit for each orientation of an anchor pair. -/
def net (N p : ℕ) :=
  ∑ r ∈ start N p, ∑ q ∈ (start N p).erase r, (0.265 - pay N q)

def single (N j : ℕ) := (bad N j).filter fun p => (start N p).card = 1

def debit (N j : ℕ) := ∑ p ∈ bad N j, ((start N p).card : ℝ) * outside N p

theorem outside_nonneg (N p : ℕ) : 0 ≤ outside N p :=
  sum_nonneg fun _ _ => le_max_left _ _

theorem debit_nonneg (N j : ℕ) : 0 ≤ debit N j :=
  sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (outside_nonneg _ _)

private theorem anchor_sub (hp : p ∈ V20.survivors N) : start N p ⊆ (N-p).primeFactors := by
  intro r hr
  obtain ⟨hb,hd⟩ := mem_filter.mp hr
  have hpr := (F18.mem_late.mp (mem_filter.mp (mem_filter.mp hb).1).1).1
  exact Nat.mem_primeFactors.mpr ⟨hpr,hd,(zero_lt_one.trans (mem_filter.mp hp).2.1).ne'⟩

private theorem pay_le (hn : threshold ≤ N) (hr : r ∈ start N p) : pay N r ≤ 0.265 := by
  have h := (I17.late_range hn (mem_filter.mp (mem_filter.mp (mem_filter.mp hr).1).1).1).1
  change Sift.ordinary ≤ V04.size N r at h
  unfold Sift.ordinary at h
  unfold pay y
  exact max_le (by norm_num) (by linarith only [h])

theorem net_nonneg (hn : threshold ≤ N) (p : ℕ) : 0 ≤ net N p :=
  sum_nonneg fun _ _ => sum_nonneg fun _ h => sub_nonneg.mpr
    (pay_le hn (mem_of_mem_erase h))

/-- Each nonanchor is charged once per anchor. The quadratic term is exact. -/
theorem identity (hp : p ∈ V20.survivors N) :
    weight N p + (start N p).card * outside N p =
      net N p + (start N p).card * ((2 - (start N p).card : ℝ) * 0.265) := by
  have hs := anchor_sub hp
  have eq (r : ℕ) (hr : r ∈ start N p) :
      (0.265 - side N p r) + outside N p =
        (∑ q ∈ (start N p).erase r, (0.265 - pay N q)) +
          (2 - (start N p).card : ℝ) * 0.265 := by
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,card_erase_of_mem hr,
      Nat.cast_sub (card_pos.mpr ⟨r,hr⟩),Nat.cast_one,outside,BM18.debit,BM18.rest,sum_sdiff_eq_sub hs,side]
    linarith only [sum_erase_add (start N p) (pay N) hr,
      sum_erase_add (N-p).primeFactors (pay N) (hs hr)]
  have h := sum_congr rfl eq
  rw [sum_add_distrib,sum_add_distrib,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul] at h
  exact h

private theorem count_cases (hp : p ∈ survivors N) :
    (start N p).card = 1 ∨ (start N p).card = 2 := by
  have := BM18.start_card hp
  omega

/-- Keeping the side charges gives a strict improvement whenever an additional
factor occurs below the upper cutoff. -/
theorem multi (hn : threshold ≤ N) (hp : p ∈ survivors N) (h : 2 ≤ (start N p).card) :
    weight N p + 2 * outside N p ≤ 0.151 := by
  have hk := (count_cases hp).resolve_left (by omega)
  have he := identity (BM09.survivors_subset N hp)
  rw [hk] at he
  have hu : net N p ≤ ∑ _r ∈ start N p, (0.0755:ℝ) := by
    refine sum_le_sum fun r hr => ?_
    refine (sum_le_sum (s := (start N p).erase r) (g := fun _ => (0.0755:ℝ))
      (fun q hq => by linarith only [BM14.pay_lower hn (mem_of_mem_erase hq)])).trans ?_
    rw [sum_const,card_erase_of_mem hr,hk]
    norm_num
  rw [sum_const,hk] at hu
  norm_num at he hu
  linarith only [hu,he]

/-- With two anchors every other factor has logarithmic size above 0.219. -/
theorem multi_size (hn : threshold ≤ N) (hp : p ∈ survivors N) (h : 2 ≤ (start N p).card)
    (hq : q ∈ (N-p).primeFactors \ start N p) : 0.219 < V04.size N q := by
  have hu : pay N q ≤ outside N p :=
    single_le_sum (f:=pay N) (fun _ _ => le_max_left _ _) hq
  have hl : 0.2945 - V04.size N q ≤ pay N q := le_max_right _ _
  linarith only [multi hn hp h,hu,hl,(mem_filter.mp hp).2]

/-- Each pair of nonanchors imposes a sloping upper bound on the weight. -/
theorem pair_price (hn : threshold ≤ N) (hp : p ∈ survivors N)
    (hq : q ∈ (N-p).primeFactors \ start N p)
    (ht : t ∈ (N-p).primeFactors \ start N p) (hne : q ≠ t) :
    weight N p ≤ V04.size N q + V04.size N t - 0.324 := by
  have hl : pay N q + pay N t ≤ outside N p := by
    rw [← sum_pair hne (f := pay N)]
    exact sum_le_sum_of_subset_of_nonneg (insert_subset hq (singleton_subset_iff.mpr ht))
      fun _ _ _ => le_max_left _ _
  have hu : weight N p + outside N p ≤ 0.265 := by
    rcases count_cases hp with h|h
    · have he := identity (BM09.survivors_subset N hp)
      obtain ⟨r,hr⟩ := card_eq_one.mp h
      simp [net,hr] at he
      linarith only [he]
    · linarith only [multi hn hp h.ge,outside_nonneg N p]
  have hq' : 0.2945 - V04.size N q ≤ pay N q := le_max_right _ _
  have ht' : 0.2945 - V04.size N t ≤ pay N t := le_max_right _ _
  linarith only [hu,hl,hq',ht']

theorem pair_size (hn : threshold ≤ N) (hp : p ∈ survivors N)
    (hq : q ∈ (N-p).primeFactors \ start N p)
    (ht : t ∈ (N-p).primeFactors \ start N p) (hne : q ≠ t) :
    0.324 < V04.size N q + V04.size N t := by
  linarith only [pair_price hn hp hq ht hne,(mem_filter.mp hp).2]

/-- Exact per-rank charge. A double anchor loses both external debits and
keeps only the residual price of its ordered pair. -/
theorem charge_eq (N j : ℕ) :
    charge N j + debit N j =
      0.265 * (single N j).card + ∑ p ∈ bad N j, net N p := by
  have hs : 0.265 * ((single N j).card:ℝ) =
      ∑ p ∈ bad N j, if (start N p).card = 1 then (0.265:ℝ) else 0 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm,single]
  rw [hs,charge,debit,← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun p hp => ?_
  have h := (mem_filter.mp hp).1
  rw [identity (BM09.survivors_subset N h)]
  rcases count_cases h with he | he <;> rw [he] <;> norm_num
  ring

theorem net_total (N : ℕ) :
    (∑ p ∈ V20.survivors N, net N p) = 0.265 * block N 0 - paid N 0 := by
  have row (x : ℕ × ℕ) (hx : x ∈ pairs N 0) :
      0.265 * actual N x - pay N x.2 * actual N x =
        ∑ p ∈ V20.survivors N, if x.1 ∣ N-p ∧ x.2 ∣ N-p then
          (0.265 - pay N x.2) else 0 := by
    rw [← sub_mul,BM01.actual_eq hx,← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
  rw [block,paid,mul_sum,← sum_sub_distrib,sum_congr rfl row,sum_comm]
  refine sum_congr rfl fun p _ => ?_
  rw [pairs,sum_filter,sum_product,net]
  unfold start
  rw [sum_filter]
  refine sum_congr rfl fun r _ => ?_
  have hset : ((J12a.band N 0).filter fun q => q ∣ N-p).erase r =
      (J12a.band N 0).filter fun q => r ≠ q ∧ q ∣ N-p := by
    ext q
    simp only [mem_erase,mem_filter]
    grind
  rw [hset,sum_filter]
  by_cases hr : r ∣ N-p <;> simp [hr,ite_and]

private theorem sub_bad (N j : ℕ) : bad N j ⊆ V20.survivors N :=
  (filter_subset _ _).trans (BM09.survivors_subset N)

/-- The two orientations occupy only the unused portion of the pair budget. -/
theorem pair_budget (hn : threshold ≤ N) :
    0.265 * block N 0 - paid N 0 ≤ 0.0755 * block N 0 := by
  have h : 0.1895 * block N 0 ≤ paid N 0 := by
    rw [block,paid,mul_sum]
    refine sum_le_sum fun x hx => ?_
    obtain ⟨_,hq⟩ := mem_product.mp (mem_filter.mp hx).1
    have hu := (Range52.band_of_level (by decide : 0 < 24) (mem_filter.mp hq).2
      (I17.late_range hn (mem_filter.mp (mem_filter.mp hq).1).1).1).2
    have hb : Range52.edge (0+1) = 0.105 := by norm_num [Range52.edge,Tables.edges,List.getD]
    have hc : (0.1895:ℝ) ≤ pay N x.2 :=
      le_trans (by unfold y; linarith only [hu,hb] : (0.1895:ℝ) ≤ y - V04.size N x.2)
        (le_max_right _ _)
    exact mul_le_mul_of_nonneg_right hc (by rw [BM01.actual_eq hx]; positivity)
  linarith only [h]

/-- Rank four with the full debit of every nonanchor retained. -/
theorem charge_four (hn : threshold ≤ N) :
    charge N 4 + debit N 4 ≤ 0.265 * (single N 4).card + 0.0755 * block N 0 := by
  rw [charge_eq]
  refine add_le_add le_rfl ?_
  refine (sum_le_sum_of_subset_of_nonneg (sub_bad N 4)
    (fun p _ _ => net_nonneg hn p)).trans ?_
  rw [net_total]
  exact pair_budget hn

/-- Ranks three and four together draw on one ordered pair sum. -/
theorem shared (hn : threshold ≤ N) :
    charge N 3 + charge N 4 + debit N 3 + debit N 4 + paid N 0 ≤
      0.265 * ((single N 3).card + (single N 4).card + block N 0) := by
  have hd : Disjoint (bad N 3) (bad N 4) := by
    rw [disjoint_left]
    intro p hp hq
    have h := (mem_filter.mp hp).2
    have h' := (mem_filter.mp hq).2
    omega
  have h := sum_le_sum_of_subset_of_nonneg (f := net N)
    (union_subset (sub_bad N 3) (sub_bad N 4)) (fun p _ _ => net_nonneg hn p)
  rw [sum_union hd,net_total] at h
  linarith only [charge_eq N 3,charge_eq N 4,h]

/-- Cancel the internal anchor debits against the original mass formula.
Only pairs with a nonzero second label remain in the payment sum. -/
theorem chen (hn : threshold ≤ N) :
    0.265 * (J12a.bandCount N 0 - block N 0 - (single N 3).card - (single N 4).card -
      H N / 10^107) - (∑ i ∈ (range 16).erase 0, paid N i) + debit N 3 + debit N 4 ≤
      0.265 * (D b170 N : ℝ) := by
  have h := BM09.balance_sharp hn (fun _ hp => BM14.upper hn hp)
    (fun _ hp => BM02.late hn hp) (fun _ hp => BM05.fits hn hp)
  rw [BM01.mass hn,← sum_erase_add (range 16) (paid N) (by decide : 0 ∈ range 16)] at h
  linarith only [shared hn,h]

end Article169.BM12
