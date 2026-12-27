import Cut87
import C86N01
import C86N10

/-! The signed identity includes the actual price of the single middle
interval. The rows below are removed only after that identity is applied. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000
open scoped Classical
namespace Article169.Panel87
open private Article169.A81N07.small_price from A81N07
open Real Finset Charge55 Cut87
open A85N11 (adjusted)
open Close86 (gap)
variable {N p : ℕ}

def credit (N : ℕ) := C86N02.credit N + Balance87.credit N
theorem credit_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ credit N :=
  add_nonneg (C86N02.credit_nn hn) (Balance87.credit_nn hn he)

theorem signed (hn : threshold ≤ N) (he : Even N) :
    0.309268195754724178 * H N + credit N <
      C86N02.rest N + 0.178 * gap N := by
  have hs := C86N02.signed_bound hn he
  unfold A79N08.higher at hs
  unfold credit
  linarith only [Balance87.direct hn he,hs,C86N02.net_identity hn]

theorem trimmed (hn : threshold ≤ N) (he : Even N) :
    0.286785373868324178 * H N + credit N <
      bill N (tailRows N 39000) + 0.178 * gap N := by
  have h := C86N05.sweep hn he 39000 (k:=600) (by decide) (Or.inr ⟨rfl,le_rfl⟩)
  norm_num [C86N05.node,C86N05.billRate] at h
  have h1 : C86N02.rest N ≤ bill N (strip N 39000) + C86N05.total N 0.45 := by
    have ht := cut N (plain N) (C86N05.part N (C86N05.node 39000)) (filter_subset _ _)
    change C86N02.rest N ≤ bill N (strip N 39000) + C86N05.total N (C86N05.node 39000) at ht
    rwa [show C86N05.node 39000 = 0.45 by norm_num [C86N05.node]] at ht
  have hs : C86N04.peak N ⊆ B86N11.thin N :=
    Subset.trans (filter_subset _ _) (filter_subset _ _)
  have hc : bill N (C86N04.peak N) ≤ 0.00994 * H N := C86N04.peak_bound hn he
  have h2 : C86N05.total N 0.45 ≤ 0.0125428218864 * H N := by
    norm_num; exact h
  unfold tailRows
  linarith only [signed hn he,h1,h2,cut N (strip N 39000) _ hs,hc]

def middle (N : ℕ) := tailRows N 39000 \ C86N01.first N 0.16675 0.16935
def remaining (N : ℕ) := middle N \ C86N10.core N 0.2945

theorem bound (hn : threshold ≤ N) (he : Even N) :
    0.220819759868324178 * H N + credit N <
      bill N (remaining N) + 0.178 * gap N := by
  have hs : C86N01.first N 0.16675 0.16935 ⊆ B86N11.thin N :=
    Subset.trans (filter_subset _ _) (filter_subset _ _)
  have h1 : bill N (C86N01.first N 0.16675 0.16935) ≤ 0.010242614 * H N :=
    C86N01.first_paid hn he
  have h2 : bill N (C86N10.core N 0.2945) ≤ 0.055723 * H N :=
    C86N10.closed_slice hn he
  have hx : bill N (tailRows N 39000) ≤ bill N (middle N) + bill N (C86N01.first N 0.16675 0.16935) :=
    cut N _ _ hs
  unfold remaining
  linarith only [trimmed hn he,h1,h2,hx,cut N (middle N) (C86N10.core N 0.2945) (filter_subset _ _)]

theorem shape (hn : threshold ≤ N) (hp : p ∈ remaining N) :
    p ∈ A85N11.live N ∧ A81N07.u N p = 0 ∧
    ((Base60.b N p = 0 ∧ (N-p).primeFactorsList.length = 3 ∧
      0.16935 ≤ V04.size N (N-p).minFac ∧
      (∃ q ∈ (N-p).primeFactors, V04.size N q < 0.2945) ∧
      ∀ q ∈ (N-p).primeFactors, V04.size N q < 0.55) ∨
     (Base60.b N p = 1 ∧ ((N-p).primeFactorsList.length = 3 ∨
        (N-p).primeFactorsList.length = 4 ∧ adjusted N p < 0.17615))) := by
  obtain ⟨hm,hc⟩ := mem_sdiff.mp hp
  obtain ⟨ht,hf⟩ := mem_sdiff.mp hm
  obtain ⟨hl,hu,hprod,hr⟩ := Cut87.support hn ht
  refine ⟨hl,hu,?_⟩
  rcases hr with ⟨h3,hb⟩|⟨h4,hb,ha⟩
  · rcases (show Base60.b N p = 0 ∨ Base60.b N p = 1 by omega) with hz|hz
    · have hthin : p ∈ B86N11.thin N := mem_filter.mpr ⟨hl,by omega⟩
      have hblank : p ∈ C86N01.blank N := mem_filter.mpr ⟨hthin,hz,hu⟩
      have hs := (C86N01.geometry hn hblank).2
      have hq : ∃ q ∈ (N-p).primeFactors, V04.size N q < 0.2945 := by
        by_contra! h
        exact hc (mem_filter.mpr ⟨hthin,hz,h⟩)
      have hmin : (N-p).minFac ∈ (N-p).primeFactors := by
        have ht : 1 < N-p := by
          by_contra! h
          interval_cases e : N-p <;> simp at h3
        exact Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime ht.ne',Nat.minFac_dvd _,by omega⟩
      refine .inl ⟨hz,h3,le_of_not_gt fun h => hf
        (mem_filter.mpr ⟨hblank,(hs _ hmin).2.2,h⟩),hq,?_⟩
      intro q hq
      by_contra! h
      apply hprod
      apply C86N05.long_sub hn
      exact mem_filter.mpr ⟨hthin,by omega,q,hq,by norm_num [C86N05.node]; linarith only [h]⟩
    exact .inr ⟨hz,.inl h3⟩
  exact .inr ⟨hb,.inr ⟨h4,ha⟩⟩

theorem cap (hn : threshold ≤ N) :
    bill N (remaining N) ≤ 0.178 * (remaining N).card := by
  unfold bill
  rw [mul_comm,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun p hp => ?_
  obtain ⟨hl,hu,_⟩ := shape hn hp
  obtain ⟨hf,ha⟩ := mem_filter.mp hl
  rcases (A85N11.active hn hf ha).2 with h|h|h
  · rw [h.2]
    have he : 0 ≤ Balance78.fee N p := by unfold Balance78.fee; positivity
    have ht := Article169.A81N07.small_price hn hf
    rw [hu, Nat.cast_zero] at ht
    unfold Balance78.weight
    linarith only [he,ht]
  · simpa [hu] using h.2.2
  linarith only [h.2.2]

#print axioms signed
#print axioms trimmed
#print axioms bound
#print axioms shape
#print axioms cap
end Article169.Panel87
