import Clip90
import A90N17
/-! Retain mixed triples in the moving cut. The finite test uses only
anchors and side primes. Both kinds lie strictly below the new cut. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000
open scoped Classical
namespace Article169.Mix90
open Finset Real Charge55
open Anchor57 (start)
open Base60 (b off)
open A81N07 (stage)
open A86N11 (countPairs)
open A90N18 (marksAt M Y core wing)
open Clip90 (saved)
open private Article169.R70A15.budget from R70A15
open private Article169.A77N16.W Article169.A77N16.w_max from A77N16
variable {N p : ℕ}

private theorem cover (hp : p ∈ V20.survivors N) :
    (start N p).card + b N p ≤ marksAt N p Y := by
  have hlt : p < N := by have := (mem_filter.mp hp).2.1; omega
  have hx : Disjoint (start N p) (off N p) :=
    disjoint_left.mpr fun _ h g => (mem_sdiff.mp (BQ03.off_subset_rest hp g)).2 h
  rw [BQ01.card hp,← card_union_of_disjoint hx]
  refine card_le_card ?_
  intro q hq
  rcases mem_union.mp hq with h|h
  · exact mem_filter.mpr ⟨BM19.start_subset hlt h,by unfold Y; linarith only [(BM19.start_size h).2]⟩
  exact mem_filter.mpr ⟨(mem_sdiff.mp (BQ03.off_subset_rest hp h)).1,
    by unfold Y; linarith only [BQ03.off_size h]⟩

private theorem table : ∀ k ∈ range 12, ∀ j ∈ range 10, 100*k+120*j ≤ 1148 →
    25*k.choose 3 + 4*(k.choose 2*j) ≤ 50*k.choose 4 + 25*(k+j-2) ∧
    40*k.choose 3 + 5*(k.choose 2*j) + 4*j.choose 2 ≤
      80*k.choose 4 + 40*(k+j-2) + 4*(if k = 0 then j.choose 2 else 0) := by decide +kernel

private theorem row (hp : p ∈ V20.survivors N) :
    let k := (start N p).card
    let j := b N p
    let s := ((marksAt N p Y - 2 : ℕ):ℝ)
    (k.choose 3:ℝ) + (0.16/0.6142) * A77N16.incidence N p ≤ 2*k.choose 4 + s ∧
    (k.choose 3:ℝ) + (0.125/0.6142) * A77N16.incidence N p + 0.1*j.choose 2 ≤
      2*k.choose 4 + s + 0.1*(if k = 0 then (j.choose 2:ℝ) else 0) := by
  dsimp only
  have hb := Article169.R70A15.budget hp
  change 100*(start N p).card + 120*b N p ≤ 1148 at hb
  have h := table _ (mem_range.mpr (by omega)) _ (mem_range.mpr (by omega)) hb
  have h1 := (Nat.cast_le (α:=ℝ)).mpr h.1
  have h2 := (Nat.cast_le (α:=ℝ)).mpr h.2
  have ht := (Nat.cast_le (α:=ℝ)).mpr (Nat.sub_le_sub_right (cover hp) 2)
  have hw : A77N16.incidence N p ≤ ((start N p).card.choose 2:ℝ) * ((b N p:ℝ)*0.6142) := by
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    have hh := sum_le_sum (s := off N p) fun q hq =>
      (Article169.A77N16.w_max (mem_filter.mp hq).1).2
    simpa only [sum_const,nsmul_eq_mul,← BQ01.card hp] using hh
  push_cast at h1 h2
  constructor
  · linarith only [h1,ht,hw]
  split_ifs at h2 ⊢ <;> linarith only [h2,ht,hw]

theorem mixed_surplus (N : ℕ) :
    Base58.triples N + (0.16/0.6142)*A77N16.mixed N ≤ 2*Quartic70.fourth N + saved N Y ∧
    Base58.triples N + (0.125/0.6142)*A77N16.mixed N + 0.1*countPairs N ≤
      2*Quartic70.fourth N + saved N Y + 0.1*C86N08.stagePairs N := by
  rw [A86N11.pair_count,C86N08.stagePairs,stage,sum_filter]
  simp only [Base58.triples,A77N16.mixed,Quartic70.fourth,saved,mul_sum,← sum_add_distrib]
  exact ⟨sum_le_sum fun _ hp => (row hp).1, sum_le_sum fun _ hp => (row hp).2⟩


def returned (N : ℕ) :=
  max (0.00613578837787411 * H N)
    (0.005641 * H N + 0.1 * (countPairs N - C86N08.stagePairs N))

theorem price (hn : threshold ≤ N) (he : Even N) : returned N ≤ saved N Y := by
  obtain ⟨hx,hy⟩ := A90N17.moments hn he
  apply max_le
  · linarith only [hx,hy,(mixed_surplus N).1,P13.hpos (above hn)]
  · linarith only [hx,hy,(mixed_surplus N).2,P13.hpos (above hn)]

theorem combined (hn : threshold ≤ N) (he : Even N) :
    2 * ((V20.survivors N).card:ℝ) - M N Y + returned N ≤
      2 * (D12 N:ℝ) + ((wing N Y).card:ℝ) + 2 * ((core N Y).card:ℝ) + 2 * H N / 10^107 := by
  linarith only [Clip90.chen_cut hn Y,Clip90.split N Y,price hn he]

#print axioms price
#print axioms combined
end Article169.Mix90
