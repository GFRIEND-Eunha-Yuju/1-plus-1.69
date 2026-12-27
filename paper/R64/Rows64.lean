import Budget64
import R64A15

/-! A single signed error allowance. A fine-row error is kept each time its
bound was used, including the transfer to a coarser pair. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8500000
set_option maxRecDepth 32768
open scoped Classical
namespace Article169.Rows64
open Tables Book52 Sift R64A15
variable {N : ℕ}

private theorem split (xs : List Row) (six : Bool) (f : Row → ℝ) :
    Book52.total f xs = Book52.total f (xs.filter (keep six)) + Book52.total f (xs.filter fun r => !keep six r) := by
  induction xs with
  | nil => simp [Book52.total]
  | cons r xs ih =>
    unfold Book52.total at ih ⊢
    cases h : keep six r <;> simp [h, ih] <;> ring

private theorem centered (xs : List Row) (N : ℕ) :
    Book52.total (obs N) xs = Book52.total (marginAt N) xs + (unitsAt basic xs:ℝ) * (H N / Budget.den) := by
  induction xs with
  | nil => simp [Book52.total,unitsAt]
  | cons r xs ih =>
    change (r.amp:ℝ)*obs N r + Book52.total (obs N) xs =
      ((r.amp:ℝ)*marginAt N r + Book52.total (marginAt N) xs) +
        (((r.amp:ℤ) * basic r + unitsAt basic xs : ℤ):ℝ) * _
    rw [ih, Int.cast_add, Int.cast_mul, Int.cast_natCast,marginAt]
    ring

private theorem shift_eq (six : Bool) :
    unitsAt basic marked + credit six = unitsAt (target six) marked := by
  cases six <;> decide +kernel

theorem marked_lower (N : ℕ) (six : Bool) :
    Book52.total (marginAt N) (marked.filter (keep six)) + Book52.total (carry N) (dropped six) +
      (unitsAt (target six) marked:ℝ) * (H N / Budget.den) ≤ Book52.total (obs N) marked := by
  rw [centered,split marked six (marginAt N),← shift_eq,Int.cast_add,add_mul]
  have h := block_paid six N
  unfold dropped at *
  linarith only [h]

def deficit (N : ℕ) (six : Bool) :=
  12.6792453 * ((Budget.mainPrice - Budget.toll)*H N - sift N ordinary) +
  5.3207547 * ((Budget.nextPrice - Budget.toll)*H N - sift N shifted) -
  (Book52.total (marginAt N) (marked.filter (keep six)) + Book52.total (carry N) (dropped six)) / 10^7

/-- No row hypotheses or distribution estimates enter this inequality. -/
theorem signed_bound (N : ℕ) (six : Bool) :
    (R - 18 * feeR six) * H N ≤ Budget64.S N + deficit N six := by
  rw [budget, Budget64.S, ledger]
  unfold deficit
  have h := marked_lower N six
  unfold Budget.den at h ⊢
  linarith only [h]

theorem pooled (hn : threshold ≤ N) (six : Bool) (e : ℝ)
    (h : deficit N six ≤ 18 * (e - feeR six) * H N) :
    Joint.Pooled N e := by
  rw [Budget64.exact_rows hn e]
  unfold Budget64.rowFee
  have hs : R - 18 * e ≤ Budget64.S N / H N := by
    rw [le_div_iff₀ (P13.hpos (above hn))]
    linarith only [signed_bound N six,h]
  linarith only [hs]

/-- 181 retained marked rows, two cutoffs, and the standard angular and
exclusion prices. Signed deficits may be paid by any surplus in the sum. -/
theorem standard (hn : threshold ≤ N)
    (h : deficit N false ≤ 0.00613 * H N)
    (ha : Joint.Groups N (1/10^5)) (he : Pricing.Upper N (1/10^5)) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  refine Joint.from_groups hn (pooled hn false 0.00001999 ?_) ha he (by norm_num) (by norm_num)
  exact h.trans (mul_le_mul_of_nonneg_right (by norm_num [feeR]) (P13.hpos (above hn)).le)

/-- One more deletion is possible if the other prices are reduced. -/
theorem narrow (hn : threshold ≤ N)
    (h : deficit N true ≤ 0.0000026 * H N)
    (ha : Joint.Groups N 0.0000006) (he : Pricing.Upper N 0.0000006) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  refine Joint.from_groups hn (pooled hn true 0.000038799 ?_) ha he (by norm_num) (by norm_num)
  exact h.trans (mul_le_mul_of_nonneg_right (by norm_num [feeR]) (P13.hpos (above hn)).le)

#print axioms signed_bound
#print axioms standard
#print axioms narrow
end Article169.Rows64
