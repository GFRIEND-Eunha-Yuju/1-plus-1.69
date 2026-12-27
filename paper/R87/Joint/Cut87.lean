import Balance87
import C86N04
import C86N05

/-! Pay for the middle interval, the small-product triples and the
high weight part of the four-prime rows. Each estimate is made on its
own set and the actual covered rows are removed by set difference. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 3800000
open scoped Classical
namespace Article169.Cut87
open Real Finset Charge55
open A85N11 (adjusted)
open B86N11 (thin)
open C86N05 (part node billRate)
variable {N p : ℕ}

def plain (N : ℕ) := thin N \ C86N02.single N
def strip (N : ℕ) (i : ℕ) := plain N \ part N (node i)
def tailRows (N : ℕ) (i : ℕ) := strip N i \ C86N04.peak N
def bill (N : ℕ) (T : Finset ℕ) : ℝ := ∑ p ∈ T, adjusted N p
def rebate (N : ℕ) := B86N11.refund N + C86N02.saved N + Balance87.credit N

theorem rebate_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ rebate N :=
  add_nonneg (add_nonneg (B86N11.refund_nn hn) (C86N02.saved_nn hn))
    (Balance87.credit_nn hn he)

theorem cut (N : ℕ) (S T : Finset ℕ) (ht : T ⊆ thin N) :
    bill N S ≤ bill N (S \ T) + bill N T := by
  have h : S ⊆ S \ T ∪ T := by
    intro p hp
    by_cases ht : p ∈ T
    · exact mem_union_right _ ht
    exact mem_union_left _ (mem_sdiff.mpr ⟨hp,ht⟩)
  unfold bill
  have hd : Disjoint (S \ T) T := disjoint_left.mpr fun _ hp hq => (mem_sdiff.mp hp).2 hq
  rw [← sum_union hd]
  apply sum_le_sum_of_subset_of_nonneg h
  intro p hp hn
  have t : p ∈ T := (mem_union.mp hp).resolve_left fun hs => hn (mem_sdiff.mp hs).1
  exact (mem_filter.mp (mem_filter.mp (ht t)).1).2.le

theorem swept (hn : threshold ≤ N) (he : Even N) (i : ℕ) (hi : i ≤ 39000) :
    (0.279492359159724178 - billRate 600 (i/10^6)) * H N + rebate N <
      bill N (strip N i) + 0.178 * Close86.gap N := by
  have h := Balance87.reduced hn he
  unfold Balance87.remainder at h
  have h1 : C86N02.rest N ≤ bill N (strip N i) + C86N05.total N (node i) :=
    cut N (plain N) (part N (node i)) (filter_subset _ _)
  unfold rebate
  linarith only [h,h1,C86N05.sweep hn he i (hi.trans (by decide)) (k:=600) (Or.inr ⟨rfl,hi⟩)]

theorem family (hn : threshold ≤ N) (he : Even N) (i : ℕ) (hi : i ≤ 39000) :
    (0.269552359159724178 - billRate 600 (i/10^6)) * H N + rebate N <
      bill N (tailRows N i) + 0.178 * Close86.gap N := by
  have hs : C86N04.peak N ⊆ thin N :=
    Subset.trans (filter_subset _ _) (filter_subset _ _)
  have hc : bill N (C86N04.peak N) ≤ 0.00994 * H N := C86N04.peak_bound hn he
  unfold tailRows
  linarith only [swept hn he i hi,cut N (strip N i) _ hs,hc]

theorem tail_bound (hn : threshold ≤ N) (he : Even N) :
    0.257009537273324178 * H N + rebate N <
      bill N (tailRows N 39000) + 0.178 * Close86.gap N := by
  have h := family hn he 39000 le_rfl
  rw [show 0.269552359159724178 - billRate 600 (((39000:ℕ):ℝ)/10^6) =
    0.257009537273324178 by norm_num [billRate]] at h
  exact h

theorem support (hn : threshold ≤ N) {i : ℕ} (hp : p ∈ tailRows N i) :
    p ∈ A85N11.live N ∧ A81N07.u N p = 0 ∧ p ∉ part N (node i) ∧
    ((N-p).primeFactorsList.length = 3 ∧ Base60.b N p ≤ 1 ∨
     (N-p).primeFactorsList.length = 4 ∧ Base60.b N p = 1 ∧ adjusted N p < 0.17615) := by
  obtain ⟨hs,hpeak⟩ := mem_sdiff.mp hp
  obtain ⟨hp',hprod⟩ := mem_sdiff.mp hs
  obtain ⟨ht,hnot⟩ := mem_sdiff.mp hp'
  obtain ⟨hl,hbu⟩ := mem_filter.mp ht
  have hu : A81N07.u N p = 0 := by
    by_contra h
    exact hnot (mem_filter.mpr ⟨ht,by omega,by omega⟩)
  refine ⟨hl,hu,hprod,?_⟩
  rcases A85N11.ranks hn hl with h|h
  · exact .inl ⟨h,by omega⟩
  have hrow : p ∈ Balance78.rows N := by
    obtain ⟨hf,ha⟩ := mem_filter.mp hl
    exact (A85N11.active hn hf ha).1.resolve_right fun hh => by omega
  have len := (Cover78.geometry hn hrow).2.2.2.2.2.2.1
  have hb : Base60.b N p = 1 := by omega
  refine .inr ⟨h,hb,lt_of_not_ge fun hw => hpeak ?_⟩
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨ht,hb,h⟩,hw⟩

#print axioms family
#print axioms tail_bound
#print axioms support
end Article169.Cut87
