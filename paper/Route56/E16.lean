import Route55.Positive55
import Article169.Obstruction
import Article169.R57
import Article169.R56

/-! Cancellation of the high sector and a Chen bound using the first seventeen bands. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 32000
open scoped Classical
namespace Article169.BE16
open Finset Sift Tables
variable {N : ℕ}

/-- The saving is already included in the net angular loss. -/
theorem bill_eq (N : ℕ) : Sharp54.bill N =
    Five.total N + 18 * (OffDiagonal.count N:ℝ) - J07a.credit N := by
  rw [Sharp54.bill, Five.total_eq]
  abel

/-- The diagonal and the primes dividing N bound the two directions of the discrepancy. -/
theorem pair (hn : threshold ≤ N) :
    |((OffDiagonal.count N:ℝ) - (Cut.dead N).card)| ≤ H N/10^100 := by
  have h : (OffDiagonal.count N:ℝ) ≤ Sector.highB N := by
    exact_mod_cast (OffDiagonal.sandwich hn).1
  have d : ((Cut.dead N).card:ℝ) ≤ Sector.highB N := by
    exact_mod_cast R56.dead_card_le N
  have e : (Sector.highB N:ℝ) ≤ (OffDiagonal.count N:ℝ) + (Q06.diagonal N).card := by
    exact_mod_cast OffDiagonal.bound N
  exact abs_le.mpr ⟨by linarith only [d,e,Q06.bound hn], by linarith only [h,R56.highB_le hn]⟩

/-- Removing the high sector from the signed sum cancels the strict pair charge up to the discrepancy. -/
theorem gap (hn : threshold ≤ N) :
    |(sumAP N (small N ordinary) (Joint.combined N) - Sharp54.bill N) -
      (Cut.remainder N + J07a.credit N - Five.total N)| ≤ 18 * (H N/10^100) := by
  rw [Joint.on_pool, R57.pool_split hn, bill_eq]
  obtain ⟨h₁,h₂⟩ := abs_le.mp (pair hn)
  exact abs_le.mpr ⟨by linarith only [h₂], by linarith only [h₁]⟩

/-- A lower bound for the retained signed sum after the angular deduction suffices for the count. -/
theorem enough (hn : threshold ≤ N)
    (h : 0.000061906645 * H N ≤ Cut.remainder N + J07a.credit N - Five.total N) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  have hg := (abs_le.mp (gap hn)).1
  unfold Sharp54.bill at hg
  exact lt_of_lt_of_le (by linarith only [hg,h,P13.hpos (above hn)]) (Sharp54.account hn)

/-- The quadratic main term at the capped level forces a minimum credit at the target price. -/
theorem quadratic (hn : threshold ≤ N) (he : Even N) {d : ℕ} (hd : 1 ≤ d)
    (hu : d ≤ Level.cap N)
    (h : Five.total N + 18 * Selberg.price N d - J07a.credit N ≤ 34.8549 * H N) :
    Five.total N + 8.0751 * H N ≤ J07a.credit N := by
  linarith only [Obstruction.price_floor hn he hd hu,h]

/-- Count distinct prime factors of the complement with label below 17. -/
def k (N p : ℕ) := ((marks N (N-p)).filter (· < 17)).length

/-- Every label costs at least 361 except for a possible deficit of 261 below label 17. -/
theorem cost17 (s : List ℕ) (h : ∀ i ∈ s, i < 25) :
    361 * s.length ≤ (s.map X08.pr).sum + 261 * (s.filter (· < 17)).length := by
  induction s with
  | nil => simp
  | cons i s ih =>
    have hi := h i (by simp)
    specialize ih (fun j hj => h j (List.mem_cons_of_mem _ hj))
    by_cases hl : i < 17
    · have a : 100 ≤ X08.pr i := X08.pr_mono 0 i (Nat.zero_le _) hi
      simp only [List.length_cons,List.map_cons,List.sum_cons,List.filter_cons,
        decide_eq_true hl,ite_true]
      omega
    · have a : 361 ≤ X08.pr i := X08.pr_mono 17 i (by omega) hi
      simp only [List.length_cons,List.map_cons,List.sum_cons,List.filter_cons,
        decide_eq_false hl,Bool.false_eq_true,ite_false]
      omega

/-- A live complement with exactly one factor below label 17 has exactly three prime factors. -/
theorem switched (hn : threshold ≤ N) {p : ℕ} (hp : p ∈ Angle.live N) (hk : k N p = 1) :
    (N-p).primeFactorsList.length = 3 := by
  obtain ⟨he,hi,hc⟩ := X08.budget hp
  have h := cost17 _ hi
  have hb := (Pricing.live_rank hn hp).1
  unfold k at hk
  omega

/-- The exceptional triples in the count of complements with one factor below label 17. -/
def triple (N : ℕ) := (Angle.live N).filter fun p =>
  k N p = 1 ∧ (N-p).primeFactorsList.length = 3

/-- A clean survivor with one such factor either meets the target or belongs to the exceptional triples. -/
theorem one_hit (hn : threshold ≤ N) {p : ℕ} (hp : p ∈ V20.survivors N)
    (hc : p ∈ Exceptions.clean N) (hk : k N p = 1) :
    Fits b170 (N-p) ∨ p ∈ triple N := by
  obtain ⟨_,hr⟩ := mem_filter.mp hp
  by_cases ht : Two (N-p)
  · left
    rcases ht with h | ⟨r,q,hr',hq,hle,heq⟩
    · exact Or.inl h
    refine Or.inr ⟨r,q,hr',hq,hle,heq,?_⟩
    by_contra! hbad
    have hg : Sector.high (N-p) N := by
      refine ⟨r,q,hr',hq,hle,heq,hbad,?_⟩
      by_contra! hs
      have hbig := (Exceptions.conditions hc hr).2.2.2.1
      rw [heq,Nat.cast_mul] at hbig
      exact (Sector.low hr' hq hn hbad hs).not_ge hbig.le
    have e : ((marks N (N-p)).filter (· < 17)) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro i hi
      rw [marks, List.mem_insertionSort] at hi
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hi
      have h24 := Q13.high_level N _ (tower_facts.2.1.trans hn) hg a
        (Nat.mem_primeFactors_iff_mem_primeFactorsList.mpr (List.mem_dedup.mp ha))
      simp [h24]
    simp [k,e] at hk
  · have hl : p ∈ Angle.live N := mem_filter.mpr ⟨hc,hr,ht⟩
    exact Or.inr (mem_filter.mpr ⟨hl,hk,switched hn hl hk⟩)

/-- Count each positive multiplicity twice, using one extra unit only at multiplicity one. -/
theorem chen (hn : threshold ≤ N) :
    2 * ((V20.survivors N).filter (fun p => 0 < k N p)).card ≤
    (∑ p ∈ V20.survivors N, k N p) + (triple N).card + D b170 N + (Exceptions.removed N).card := by
  let s := V20.survivors N
  have sub : s.filter (fun p => k N p = 1) ⊆ (triple N ∪
      (primes N).filter (fun p => Fits b170 (N-p))) ∪ Exceptions.removed N := by
    intro p hp
    obtain ⟨hs,hk⟩ := mem_filter.mp hp
    have hp' : p ∈ primes N := (mem_filter.mp (mem_filter.mp hs).1).1
    by_cases he : p ∈ Exceptions.removed N
    · exact mem_union_right _ he
    apply mem_union_left
    rcases one_hit hn hs (mem_sdiff.mpr ⟨hp',he⟩) hk with h|h
    · exact mem_union_right _ (mem_filter.mpr ⟨hp',h⟩)
    · exact mem_union_left _ h
  have hit : 2 * (s.filter (fun p => 0 < k N p)).card ≤
      (∑ p ∈ s, k N p) + (s.filter (fun p => k N p = 1)).card := by
    rw [mul_comm, ← Nat.nsmul_eq_mul, ← sum_const, sum_filter,
      ← Nat.mul_one (s.filter (fun p => k N p = 1)).card, ← Nat.nsmul_eq_mul,
      ← sum_const, sum_filter, ← sum_add_distrib]
    apply sum_le_sum
    intro p _
    split_ifs <;> omega
  have b := (card_le_card sub).trans (card_union_le _ _)
  have c := card_union_le (triple N) ((primes N).filter (fun p => Fits b170 (N-p)))
  unfold D
  dsimp only [s] at *
  omega

/-- Subtract the survivors with no hit and use the explicit allowance for removed primes. -/
theorem difference (hn : threshold ≤ N) :
    2 * (((V20.survivors N).card:ℝ) -
      ((V20.survivors N).filter (fun p => k N p = 0)).card) -
    (∑ p ∈ V20.survivors N, (k N p:ℝ)) - (triple N).card - H N/10^107 ≤ (D b170 N:ℝ) := by
  have h : 2 * (((V20.survivors N).filter (fun p => 0 < k N p)).card:ℝ) ≤
      (∑ p ∈ V20.survivors N, (k N p:ℝ)) + (triple N).card + D b170 N +
        (Exceptions.removed N).card := by exact_mod_cast chen hn
  have he := card_filter_add_card_filter_not (s := V20.survivors N) (fun p => 0 < k N p)
  simp only [not_lt, Nat.le_zero] at he
  have he' := congrArg Nat.cast (α := ℕ) (β := ℝ) he
  rw [Nat.cast_add] at he'
  linarith only [he',h,Exceptions.removed_card hn]

/-- Exact ledger values for the pointwise comparisons. -/
theorem signs : units [2,14,24] = -14716981 ∧ units [18,18,18] = 180000000 ∧
    units [24,24] = 180000000 ∧ Duo55.value [] = 180000000 := by decide +kernel

/-- The signed contribution remains negative after the rank rebate and positive part are taken into account. -/
theorem negative {m : ℕ} (hr : rough N m) (hm : marks N m = [2,14,24]) :
    W N m + J07a.rebate N m - V17.positive N m = -1.4716981 := by
  have hc : m.primeFactors.card = 3 := by rw [← V08.marks_length_eq N,hm]; rfl
  rw [V17.positive,W,ite_eq_left hr,hm,signs.1,J07a.rebate,ite_eq_left hr,hc]
  norm_num

/-- A triple with no low marks can incur the full charge of eighteen. -/
theorem coverless {m : ℕ} (hr : rough N m) (hm : marks N m = [18,18,18]) :
    V20.low N m = [] ∧ V17.positive N m - J07a.rebate N m = 18 := by
  have hc : m.primeFactors.card = 3 := by rw [← V08.marks_length_eq N,hm]; rfl
  constructor
  · rw [V20.low,hm]; rfl
  rw [V17.positive,W,ite_eq_left hr,hm,signs.2.1,J07a.rebate,ite_eq_left hr,hc]
  norm_num

end Article169.BE16
