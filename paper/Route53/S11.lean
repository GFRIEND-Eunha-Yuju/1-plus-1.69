import Route53.Core53
import Route52.Relax52

/-! Signed error budgets for the marked rows of the relaxed ledger.
The row prices bound only the main terms. A single amplitude-weighted
remainder is charged before the final division by ten million. -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000
open scoped Classical
namespace Article169.S11
open Core53 Tables Sift Book52 Relax52

variable {N : ℕ}

/-- Total marked-row tolerance in units of one billionth of H, before
the common normalization of the marked sum. -/
def rowTicks : Strategy → ℤ
  | .standard => 2300062250970
  | .uniform => 4091322852483
  | .mixed => 2584141887850

theorem ticks_exact (s : Strategy) :
    unitsAt (Relax52.ticks s) marked = rowTicks s := by
  cases s <;> decide +kernel

private theorem split_units (s : Strategy) (xs : List Row) :
    unitsAt (Relax52.units s) xs =
      unitsAt (quote s) xs - unitsAt (Relax52.ticks s) xs * 70000000 := by
  induction xs with
  | nil => simp [unitsAt]
  | cons r rs ih =>
    have h (f : Row → ℤ) : unitsAt f (r :: rs) = (r.amp : ℤ) * f r + unitsAt f rs := rfl
    rw [h, h, h, ih, Relax52.units]
    ring

/-- Exact separation of the signed quote and the total error allowance. -/
theorem budget_split (s : Strategy) :
    (unitsAt (Relax52.units s) marked : ℝ) / Budget.den =
      (unitsAt (quote s) marked : ℝ) / Budget.den - (rowTicks s : ℝ) / 10^9 := by
  rw [split_units, ticks_exact, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
  unfold Budget.den
  ring

/-- The main estimate can be applied before summing the signed remainders.
The comparison with the observation is only needed on marked rows. -/
theorem total_split (N : ℕ) (xs : List Row) (t : Row → ℤ) (M E : Row → ℝ)
    (hm : ∀ r ∈ xs, (t r : ℝ) / Budget.den * H N ≤ M r)
    (ho : ∀ r ∈ xs, M r + E r ≤ Book52.obs N r) :
    (unitsAt t xs : ℝ) / Budget.den * H N + Book52.total E xs ≤ Book52.total (Book52.obs N) xs := by
  induction xs with
  | nil => simp [unitsAt, Book52.total]
  | cons r rs ih =>
    have head := mul_le_mul_of_nonneg_left
      ((add_le_add_left (hm r List.mem_cons_self) (E r)).trans (ho r List.mem_cons_self))
      (Nat.cast_nonneg (α := ℝ) r.amp)
    have tail := ih (fun p hp => hm p (List.mem_cons_of_mem _ hp))
      (fun p hp => ho p (List.mem_cons_of_mem _ hp))
    have ht (f : Row → ℝ) : Book52.total f (r :: rs) = r.amp * f r + Book52.total f rs := rfl
    have hu : unitsAt t (r :: rs) = (r.amp : ℤ) * t r + unitsAt t rs := rfl
    rw [ht, ht, hu, Int.cast_add, Int.cast_mul, Int.cast_natCast]
    refine le_trans (le_of_eq ?_) (add_le_add head tail)
    ring

/-- A signed aggregate lower bound suffices even if some individual errors
exceed their nominal row tolerances. -/
theorem marked_lower (s : Strategy) (N : ℕ) (M E : Row → ℝ)
    (ho : ∀ r ∈ marked, M r + E r ≤ Book52.obs N r)
    (hm : ∀ r ∈ marked, (quote s r : ℝ) / Budget.den * H N ≤ M r)
    (he : -((rowTicks s : ℝ) / 10^9 * H N) ≤ Book52.total E marked) :
    (unitsAt (Relax52.units s) marked : ℝ) / Budget.den * H N ≤
      Book52.total (Book52.obs N) marked := by
  rw [budget_split, sub_mul, sub_eq_add_neg]
  exact (add_le_add le_rfl he).trans (total_split N marked (quote s) M E hm ho)

/-- Transfer separate main terms and signed error estimates to the pooled sum. -/
theorem pooled_of_split (s : Strategy) (hn : threshold ≤ N) (M E : Row → ℝ)
    (ho : ∀ r ∈ marked, M r + E r ≤ Book52.obs N r)
    (h₀ : Relax52.main s * H N ≤ Book52.sift N ordinary)
    (h₁ : Relax52.next s * H N ≤ Book52.sift N shifted)
    (hm : ∀ r ∈ marked, (quote s r : ℝ) / Budget.den * H N ≤ M r)
    (he : -((rowTicks s : ℝ) / 10^9 * H N) ≤ Book52.total E marked) :
    Joint.Pooled N (Relax52.feeR s) := by
  refine ⟨(small N ordinary).card, ?_⟩
  rw [Joint.full_lower, Book52.ledger]
  have hb := mul_le_mul_of_nonneg_right (Relax52.budget s) (P13.hpos (above hn)).le
  linarith only [hb, h₀, h₁, marked_lower s N M E ho hm he]

/-- Count version for independently supplied lower estimates of the signed remainders. -/
theorem count_of_split (s : Strategy) (hn : threshold ≤ N) (M E : Row → ℝ)
    (ho : ∀ r ∈ marked, M r + E r ≤ Book52.obs N r)
    (h₀ : Relax52.main s * H N ≤ Book52.sift N ordinary)
    (h₁ : Relax52.next s * H N ≤ Book52.sift N shifted)
    (hm : ∀ r ∈ marked, (quote s r : ℝ) / Budget.den * H N ≤ M r)
    (he : -((rowTicks s : ℝ) / 10^9 * H N) ≤ Book52.total E marked)
    (ha : Transfer52.Active N (5/10^6)) (hu : Pricing.Upper N (1/10^5)) :
    Relax52.coef s * H N + (J07a.credit N + V17.saving N) / 18 < (D b170 N : ℝ) :=
  Transfer52.transfer hn (pooled_of_split s hn M E ho h₀ h₁ hm he) (by norm_num) ha hu
    (by cases s <;> norm_num [Relax52.coef, Relax52.feeR])

/-- Four budgets for the actual observations. Only their weighted net
deviation from the chosen main terms enters the fourth budget. -/
theorem pooled (s : Strategy) (hn : threshold ≤ N) (M : Row → ℝ)
    (h₀ : Relax52.main s * H N ≤ Book52.sift N ordinary)
    (h₁ : Relax52.next s * H N ≤ Book52.sift N shifted)
    (hm : ∀ r ∈ marked, (quote s r : ℝ) / Budget.den * H N ≤ M r)
    (he : -((rowTicks s : ℝ) / 10^9 * H N) ≤
      Book52.total (fun r => Book52.obs N r - M r) marked) :
    Joint.Pooled N (Relax52.feeR s) :=
  pooled_of_split s hn M (fun r => Book52.obs N r - M r)
    (fun _ _ => le_of_eq (add_sub_cancel _ _)) h₀ h₁ hm he

/-- The relaxed count coefficient and both savings survive the aggregation. -/
theorem count (s : Strategy) (hn : threshold ≤ N) (M : Row → ℝ)
    (h₀ : Relax52.main s * H N ≤ Book52.sift N ordinary)
    (h₁ : Relax52.next s * H N ≤ Book52.sift N shifted)
    (hm : ∀ r ∈ marked, (quote s r : ℝ) / Budget.den * H N ≤ M r)
    (he : -((rowTicks s : ℝ) / 10^9 * H N) ≤
      Book52.total (fun r => Book52.obs N r - M r) marked)
    (ha : Transfer52.Active N (5/10^6)) (hu : Pricing.Upper N (1/10^5)) :
    Relax52.coef s * H N + (J07a.credit N + V17.saving N) / 18 < (D b170 N : ℝ) :=
  count_of_split s hn M (fun r => Book52.obs N r - M r)
    (fun _ _ => le_of_eq (add_sub_cancel _ _)) h₀ h₁ hm he ha hu

end Article169.S11
