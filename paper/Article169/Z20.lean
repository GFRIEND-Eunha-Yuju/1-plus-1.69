import Article169.Credit

/-! Exact signed corrections for two low marks and a residual sum over three or more. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
open scoped Classical

namespace Article169.Z20
open Finset Tables V20 U04 Joint

/-- Repeated labels represent distinct prime divisors in the same band. -/
def bins : Finset (ℕ × ℕ) :=
  ((range 16) ×ˢ (range 16)).filter fun b => b.1 ≤ b.2

theorem bins_card : bins.card = 136 := by decide +kernel

theorem mem_bins {i j : ℕ} : (i, j) ∈ bins ↔ i ≤ j ∧ j < 16 := by
  simp only [bins, mem_filter, mem_product, mem_range]
  omega

theorem low_mem_bins {N m i j : ℕ} (h : low N m = [i, j]) : (i, j) ∈ bins := by
  have hs : (low N m).Pairwise (· ≤ ·) :=
    (List.pairwise_insertionSort (· ≤ ·) _).sublist List.filter_sublist
  rw [h] at hs
  have hj : j ∈ low N m := by rw [h]; simp
  exact mem_bins.mpr ⟨(List.pairwise_cons.mp hs).1 j (by simp),
    of_decide_eq_true (List.mem_filter.mp hj).2⟩

/-- Column j lists the signed corrections in units of 10⁻⁷ for i = 0, …, j.
The switch contributes once at (0,0), while the singleton row contributes twice. -/
def columns : List (List ℤ) := [
  [-180000001],
  [-180000000, -179999999],
  [-180000000, -179999999, -180000000],
  [-180000000, -180000000, -180000000, -180000000],
  [-180000001, -180000000, -180000000, -180000000, -180000000],
  [-180000000, -180000000, -180000000, -180000000, -180000000, -180000000],
  [-180000000, -179999999, -179999999, -179999999, -179999999, -180000000, -179999999],
  [-180000000, -179999999, -180000000, -180000000, -180000000, -180000000, -179999999,
   -180000000],
  [-180000001, -180000000, -180000000, -180000000, -180000000, -180000001, -180000000,
   -180000000, -180000001],
  [-180000001, -180000000, -180000000, -180000000, -180000000, -180000001, -180000000,
   -180000000, -180000001, -180000001],
  [-180000000, -180000000, -180000000, -180000000, -180000000, -180000000, -180000000,
   -180000000, -180000000, -182830189, -180000000],
  [-180000000, -179999999, -179999999, -179999999, -180000000, -180000000, -179999999,
   -184150943, -180000000, -180000000, -177169811, -174339622],
  [-180000001, -180000000, -180000000, -180000000, -180000000, -180000001, -180000000,
   -175094340, -170943397, -170943397, -168113208, -165283019, -156226416],
  [-180000000, -179999999, -180000000, -180000000, -187924528, -180000000, -172075471,
   -167169811, -163018868, -163018868, -160188679, -157358490, -148301887, -140377358],
  [-180000000, -180000000, -194716981, -183962264, -180000000, -172075472, -164150943,
   -159245283, -155094340, -155094340, -152264151, -149433962, -140377359, -132452830,
   -124528302],
  [-180000000, -172075471, -164150943, -153396226, -149433962, -141509434, -133584905,
   -128679245, -124528302, -124528302, -121698113, -118867924, -109811321, -101886792,
   -93962264, -63396226]]

def pairUnits (i j : ℕ) : ℤ := (columns.getD j []).getD i 0

def pairCorrection (i j : ℕ) : ℝ := (pairUnits i j : ℝ) / 10^7

/-- Check all 136 entries directly against the original signed queries. -/
theorem table_spec : ∀ j, j < 16 → ∀ i, i < j+1 →
    pairUnits i j = units [i, j] - 180000000 := by decide +kernel

theorem pair_bounds {i j : ℕ} (h : (i, j) ∈ bins) :
    -19.4716981 ≤ pairCorrection i j ∧ pairCorrection i j ≤ -6.3396226 := by
  have ht : ∀ b ∈ bins, -194716981 ≤ pairUnits b.1 b.2 ∧
      pairUnits b.1 b.2 ≤ -63396226 := by decide +kernel
  have h₁ : (-194716981 : ℝ) ≤ pairUnits i j := by exact_mod_cast (ht (i, j) h).1
  have h₂ : (pairUnits i j : ℝ) ≤ -63396226 := by exact_mod_cast (ht (i, j) h).2
  unfold pairCorrection
  constructor <;> linarith only [h₁, h₂]

/-- High marks are immaterial. No bound on the total number of factors is needed. -/
theorem correction_pair {N p i j : ℕ} (h : low N (N-p) = [i, j]) :
    correction N p = pairCorrection i j := by
  obtain ⟨hij, hj⟩ := mem_bins.mp (low_mem_bins h)
  have he := combined_eq N p
  rw [combined, units_low, h] at he
  rw [pairCorrection, table_spec j hj i (Nat.lt_succ_of_le hij), Int.cast_sub,
    Int.cast_ofNat]
  linarith only [he]

theorem W_pair {N p i j : ℕ} (hp : p ∈ survivors N) (h : low N (N-p) = [i, j]) :
    W N (N-p) = 18 + pairCorrection i j := by
  rw [W, ite_eq_left (mem_filter.mp hp).2]
  exact (combined_eq N p).trans (congrArg (18 + ·) (correction_pair h))

def pairs (N : ℕ) := (survivors N).filter fun p => (low N (N-p)).length = 2

def cell (N : ℕ) (b : ℕ × ℕ) :=
  (survivors N).filter fun p => low N (N-p) = [b.1, b.2]

def rest3 (N : ℕ) := (survivors N).filter fun p => 3 ≤ (low N (N-p)).length

/-- Length two determines a unique cell, including when the two labels agree. -/
theorem pair_lookup {N p : ℕ} (hp : p ∈ pairs N) :
    ∃! b, b ∈ bins ∧ p ∈ cell N b ∧ correction N p = pairCorrection b.1 b.2 := by
  obtain ⟨hs, hl⟩ := mem_filter.mp hp
  match h : low N (N-p) with
  | [] | [_] | _ :: _ :: _ :: _ => simp [h] at hl
  | [i, j] =>
    refine ⟨(i, j), ⟨low_mem_bins h, mem_filter.mpr ⟨hs, h⟩, correction_pair h⟩, ?_⟩
    rintro ⟨u, v⟩ ⟨_, hc, _⟩
    simpa using (mem_filter.mp hc).2.symm.trans h

/-- Regroup with arbitrary prime-dependent weights. Each diagonal cell occurs once. -/
theorem regroup {M : Type*} [AddCommMonoid M] (N : ℕ) (f : ℕ → ℝ → M) :
    ∑ p ∈ pairs N, f p (correction N p) =
      ∑ b ∈ bins, ∑ p ∈ cell N b, f p (pairCorrection b.1 b.2) := by
  simp only [pairs, cell, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun p _ => ?_
  match h : low N (N-p) with
  | [] => simp
  | [_] => simp
  | [i, j] =>
    have he : ∀ b : ℕ × ℕ, [i, j] = [b.1, b.2] ↔ (i, j) = b := by
      rintro ⟨u, v⟩
      simp
    simp only [he, sum_ite_eq_of_mem _ _ _ (low_mem_bins h), correction_pair h]
    simp
  | _ :: _ :: _ :: _ => simp

theorem pairs_card (N : ℕ) : (pairs N).card = ∑ b ∈ bins, (cell N b).card := by
  simpa using regroup N (fun _ _ => (1 : ℕ))

theorem pair_sum (N : ℕ) (f : ℝ → ℝ) :
    ∑ p ∈ pairs N, f (correction N p) =
      ∑ b ∈ bins, ((cell N b).card : ℝ) * f (pairCorrection b.1 b.2) := by
  simpa only [sum_const, nsmul_eq_mul] using regroup N (fun _ x => f x)

theorem rest_split (N : ℕ) (g : ℕ → ℝ) :
    ∑ p ∈ rest N, g p = (∑ p ∈ pairs N, g p) + ∑ p ∈ rest3 N, g p := by
  simp only [rest, pairs, rest3, sum_filter, ← sum_add_distrib]
  refine sum_congr rfl fun p _ => ?_
  split_ifs <;> first | omega | simp

/-- Negate the signed correction only after evaluating the complete two-mark ledger. -/
def pairCost (N : ℕ) : ℝ :=
  ∑ b ∈ bins, ((cell N b).card : ℝ) * (-pairCorrection b.1 b.2)

theorem pairCost_eq (N : ℕ) : pairCost N = -∑ p ∈ pairs N, correction N p := by
  rw [← sum_neg_distrib]
  exact (pair_sum N (fun x => -x)).symm

theorem debit_split (N : ℕ) :
    Credit.debit N = singleCost N + pairCost N - ∑ p ∈ rest3 N, correction N p := by
  rw [Credit.debit, rest_split, pairCost_eq]
  ring

theorem pooled_iff_split (N : ℕ) (er : ℝ) :
    Pooled N er ↔ (R - 18 * er) * H N + singleCost N + pairCost N ≤
      (survivors N).card * (18 : ℝ) + ∑ p ∈ rest3 N, correction N p := by
  rw [V20.pooled_iff_split, rest_split, pairCost_eq]
  constructor <;> intro h <;> linarith only [h]

/-- Only full weights equal to zero may be omitted. Negative weights are retained. -/
def weightBins := bins.filter fun b => pairUnits b.1 b.2 ≠ -180000000

theorem weightBins_card : weightBins.card = 71 ∧
    (weightBins.filter fun b => pairUnits b.1 b.2 < -180000000).card = 16 := by
  decide +kernel

theorem pair_mass (N : ℕ) :
    (pairs N).card * (18 : ℝ) - pairCost N =
      ∑ b ∈ weightBins, ((cell N b).card : ℝ) * (18 + pairCorrection b.1 b.2) := by
  rw [pairs_card, Nat.cast_sum, sum_mul, pairCost, ← sum_sub_distrib, weightBins, sum_filter]
  refine sum_congr rfl fun b _ => ?_
  split
  · ring
  · rename_i hz
    have h : pairCorrection b.1 b.2 = -18 := by
      rw [pairCorrection, not_ne_iff.mp hz]
      norm_num
    rw [h, neg_neg, sub_self]

theorem pooled_iff_sparse (N : ℕ) (er : ℝ) :
    Pooled N er ↔ (R - 18 * er) * H N + singleCost N ≤
      ((survivors N).card - ((pairs N).card : ℝ)) * 18 +
      (∑ b ∈ weightBins, ((cell N b).card : ℝ) * (18 + pairCorrection b.1 b.2)) +
      ∑ p ∈ rest3 N, correction N p := by
  rw [pooled_iff_split, ← pair_mass]
  constructor <;> intro h <;> linarith only [h]

/-- The two-mark part of the pointwise budget already has the correct sign. -/
theorem budget_split (N : ℕ) :
    V20.budget N = singleCost N + pairCost N + ∑ p ∈ rest3 N, max (-(correction N p)) 0 := by
  rw [V20.budget, rest_split, ← add_assoc]
  have he : (∑ p ∈ pairs N, max (-(correction N p)) 0) = pairCost N := by
    rw [pair_sum N (fun x => max (-x) 0), pairCost]
    refine sum_congr rfl fun b hb => ?_
    have hn : 0 ≤ -pairCorrection b.1 b.2 :=
      neg_nonneg.mpr ((pair_bounds hb).2.trans (by norm_num))
    rw [max_eq_left hn]
  rw [he]

/-- All positive corrections discarded by the pointwise budget occur in the residual class. -/
theorem debit_add_credit (N : ℕ) :
    Credit.debit N + ∑ p ∈ rest3 N, max (correction N p) 0 = V20.budget N := by
  have he : (∑ p ∈ rest3 N, max (correction N p) 0) -
      (∑ p ∈ rest3 N, max (-(correction N p)) 0) = ∑ p ∈ rest3 N, correction N p := by
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => max_zero_sub_max_neg_zero_eq_self _
  rw [debit_split, budget_split, ← he]
  ring

/-- A rowwise upper bound is needed only for the residual class. Keep its positive credits. -/
theorem debit_le_rest3 (N : ℕ) :
    Credit.debit N ≤ singleCost N + pairCost N + (∑ p ∈ rest3 N, negativePart N p) -
      ∑ p ∈ rest3 N, max (correction N p) 0 := by
  rw [le_sub_iff_add_le, debit_add_credit, budget_split]
  exact add_le_add le_rfl (sum_le_sum fun p _ => (net_deduction N p).1)

/-- Any signed lower estimate on the residual sum suffices after the exact pair debit. -/
theorem pooled_of_rest3 {N : ℕ} (hn : threshold ≤ N) (he : Even N) {er : ℝ}
    (h : 18 * Credit.envelope N (fun _ => 1) + singleCost N + pairCost N -
      (940555/10000 + 18*er) * H N ≤ ∑ p ∈ rest3 N, correction N p) :
    Pooled N er := by
  apply Credit.pooled hn he
  rw [Credit.bound, debit_split]
  linarith only [h]

/-- Upper estimates for the cell counts have the correct direction in every bin. -/
theorem pairCost_le {N : ℕ} {u : ℕ × ℕ → ℝ}
    (hu : ∀ b ∈ bins, ((cell N b).card : ℝ) ≤ u b) :
    pairCost N ≤ ∑ b ∈ bins, u b * (-pairCorrection b.1 b.2) := by
  refine sum_le_sum fun b hb => mul_le_mul_of_nonneg_right (hu b hb) ?_
  exact neg_nonneg.mpr ((pair_bounds hb).2.trans (by norm_num))

theorem pooled_of_estimates {N : ℕ} (hn : threshold ≤ N) (he : Even N)
    {er L : ℝ} {u : ℕ × ℕ → ℝ}
    (hu : ∀ b ∈ bins, ((cell N b).card : ℝ) ≤ u b)
    (hl : L ≤ ∑ p ∈ rest3 N, correction N p)
    (h : 18 * Credit.envelope N (fun _ => 1) + singleCost N +
      (∑ b ∈ bins, u b * (-pairCorrection b.1 b.2)) - L ≤ (940555/10000 + 18*er) * H N) :
    Pooled N er := by
  apply pooled_of_rest3 hn he
  linarith only [pairCost_le hu, hl, h]

end Article169.Z20
