import A88N04
import A88N11
import Prefix88
/-! The central three-factor charge and the entire four-factor charge
are taken on the original supports. In particular no peak is counted
twice. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000
open scoped Classical
namespace Article169.Reduce88
open Finset Real Charge55
open A88N04 (three)
open C86N04 (four)
open Cut87 (bill)
open A85N11 (adjusted)
open private Article169.A81N07.small_price from A81N07
variable {N p : ℕ}

theorem separate (hn : threshold ≤ N) (he : Even N) :
    Close87.left N ≤ bill N (three N) - Panel87.credit N + 0.0227854358864 * H N +
      bill N (C86N10.core N 0.2945) + bill N (C86N04.four N) := by
  have h := C86N05.sweep hn he 39000 (k:=600) (by decide) (Or.inr ⟨rfl,le_rfl⟩)
  norm_num [C86N05.node,C86N05.billRate] at h
  have h1 : C86N02.rest N ≤ Cut87.bill N (Cut87.strip N 39000) + C86N05.total N 0.45 := by
    have ht := Cut87.cut N (Cut87.plain N) (C86N05.part N (C86N05.node 39000)) (filter_subset _ _)
    change C86N02.rest N ≤ Cut87.bill N (Cut87.strip N 39000) + C86N05.total N (C86N05.node 39000) at ht
    rwa [show C86N05.node 39000 = 0.45 by norm_num [C86N05.node]] at ht
  have h2 : C86N05.total N 0.45 ≤ 0.0125428218864 * H N := by norm_num; exact h
  let S := Cut87.strip N 39000 \ four N
  let T := S \ C86N01.first N 0.16675 0.16935
  let U := T \ C86N10.core N 0.2945
  have h3 : Cut87.bill N (Cut87.strip N 39000) ≤ Cut87.bill N S + Cut87.bill N (four N) :=
    Cut87.cut N _ _ (filter_subset _ _)
  have h4 : Cut87.bill N S ≤ Cut87.bill N T + Cut87.bill N (C86N01.first N 0.16675 0.16935) :=
    Cut87.cut N _ _ (Subset.trans (filter_subset _ _) (filter_subset _ _))
  have h5 : Cut87.bill N T ≤ Cut87.bill N U + Cut87.bill N (C86N10.core N 0.2945) :=
    Cut87.cut N _ _ (filter_subset _ _)
  have h6 : Cut87.bill N (C86N01.first N 0.16675 0.16935) ≤ 0.010242614 * H N :=
    C86N01.first_paid hn he
  have sub : U ⊆ three N := by
    intro p hp
    obtain ⟨ht,hcore⟩ := mem_sdiff.mp hp
    obtain ⟨hs,hfirst⟩ := mem_sdiff.mp ht
    obtain ⟨hx,hfour⟩ := mem_sdiff.mp hs
    have hpeak : p ∉ C86N04.peak N := fun h => hfour (mem_filter.mp h).1
    have hr : p ∈ Panel87.remaining N := mem_sdiff.mpr
      ⟨mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hx,hpeak⟩,hfirst⟩,hcore⟩
    obtain ⟨hl,hu,hb⟩ := Panel87.shape hn hr
    refine mem_filter.mpr ⟨hr,?_⟩
    rcases hb with h|⟨hb,h|h⟩
    · exact h.2.1
    · exact h
    exact (hfour (mem_filter.mpr ⟨mem_filter.mpr ⟨hl,by omega⟩,hb,h.1⟩)).elim
  have h8 : Cut87.bill N U ≤ Cut87.bill N (three N) :=
    sum_le_sum_of_subset_of_nonneg sub fun p hp _ =>
      (mem_filter.mp (Panel87.shape hn (mem_filter.mp hp).1).1).2.le
  unfold Close87.left
  linarith only [h1,h2,h3,h4,h5,h6,h8]


def survivor (N : ℕ) := three N \ Prefix88.cut N 350000

theorem remove_prefix (hn : threshold ≤ N) (he : Even N) :
    bill N (three N) ≤ bill N (survivor N) + 0.077288868784702216 * H N := by
  have hs : Prefix88.cut N 350000 ⊆ B86N11.thin N :=
    Subset.trans (filter_subset _ _) (filter_subset _ _)
  exact (Cut87.cut N _ _ hs).trans (add_le_add le_rfl (Prefix88.below350 hn he))

theorem shape (hn : threshold ≤ N) (hp : p ∈ survivor N) :
    p ∈ A85N11.live N ∧ A81N07.u N p = 0 ∧ (N-p).primeFactorsList.length = 3 ∧
    ((Base60.b N p = 0 ∧ 0.16935 ≤ V04.size N (N-p).minFac ∧
      (∃ q ∈ (N-p).primeFactors, V04.size N q < 0.2945) ∧
      ∀ q ∈ (N-p).primeFactors, V04.size N q < 0.55) ∨
     (Base60.b N p = 1 ∧ 0.35 ≤ V04.size N (A88N15.firstTwo (N-p)))) := by
  obtain ⟨ht,hx⟩ := mem_sdiff.mp hp
  obtain ⟨hr,h3⟩ := mem_filter.mp ht
  obtain ⟨hl,hu,h⟩ := Panel87.shape hn hr
  refine ⟨hl,hu,h3,?_⟩
  rcases h with ⟨hb,_,h⟩|⟨hb,_⟩
  · exact .inl ⟨hb,h⟩
  have ht' : p ∈ A88N15.triples N :=
    mem_filter.mpr ⟨mem_filter.mpr ⟨hl,by omega⟩,hb,h3⟩
  have he := not_lt.mp (mt (Prefix88.exact_cut hn ht' (by decide : 350000 ≤ 500000)).mpr hx)
  exact .inr ⟨hb,by norm_num at he ⊢; exact he⟩

theorem subset_price (hn : threshold ≤ N) {S : Finset ℕ} (hs : S ⊆ Panel87.remaining N) :
    bill N S ≤ 0.178 * S.card := by
  unfold bill
  rw [mul_comm,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun p h => ?_
  obtain ⟨hl,hu,_⟩ := Panel87.shape hn (hs h)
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

#print axioms separate
#print axioms shape
#print axioms subset_price
end Article169.Reduce88
