import Route52.J13a

/-! Exact combination of the 189 ordinary marked rows and the two rough counts. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 5000000
open scoped Classical
namespace Article169.Book52
open Finset Tables Sift Joint
variable {N : ℕ}

def marked := rows.filter fun r => decide (Budget.active false r)
def sift (N : ℕ) (c : ℝ) := sumAP N (small N c) (fun _ => 1)
def obs (N : ℕ) (r : Row) := sumAP N (small N ordinary) (weight N r)
def total (f : Row → ℝ) (xs : List Row) :=
  (xs.map fun r => (r.amp:ℝ) * f r).sum

theorem sum_eq (N : ℕ) (xs : List Row) :
    (∑ p ∈ pool N, indicator (small N ordinary) (N-p) *
       (xs.map (U04.rowCharge N p)).sum) = total (obs N) xs / 10^7 := by
  induction xs with
  | nil => simp [total]
  | cons r rs ih =>
    have h : total (obs N) (r::rs) = r.amp * obs N r + total (obs N) rs := rfl
    rw [h,add_div]
    simp only [List.map_cons,List.sum_cons,mul_add,sum_add_distrib,ih]
    congr 1
    rw [obs,expand _ _ _ (is_prime N ordinary),mul_sum,sum_div]
    refine sum_congr rfl fun p _ => ?_
    unfold U04.rowCharge
    ring

theorem ledger (N : ℕ) :
    sumAP N (small N ordinary) (combined N) =
      12.6792453 * sift N ordinary + 5.3207547 * sift N shifted +
      total (obs N) marked / 10^7 := by
  rw [J13a.combined_sumAP, expand _ _ (J13a.remaining N) (is_prime N ordinary)]
  exact congrArg (12.6792453 * sift N ordinary + 5.3207547 * sift N shifted + ·) (sum_eq N marked)

def unitsAt (t : Row → ℤ) (xs : List Row) := (xs.map fun r => (r.amp:ℤ) * t r).sum

theorem total_lower (N : ℕ) (xs : List Row) (t : Row → ℤ)
    (h : ∀ r ∈ xs, (t r:ℝ) / Budget.den * H N ≤ obs N r) :
    (unitsAt t xs:ℝ) / Budget.den * H N ≤ total (obs N) xs := by
  induction xs with
  | nil => simp [total,unitsAt]
  | cons r rs ih =>
    have h₁ := mul_le_mul_of_nonneg_left (h r List.mem_cons_self) (Nat.cast_nonneg (α:=ℝ) r.amp)
    have h₂ := ih (fun s hs => h s (List.mem_cons_of_mem _ hs))
    have hx : total (obs N) (r::rs) = r.amp * obs N r + total (obs N) rs := rfl
    have hu : unitsAt t (r::rs) = (r.amp:ℤ)*t r + unitsAt t rs := rfl
    rw [hx,hu,Int.cast_add,Int.cast_mul,Int.cast_natCast]
    refine le_trans (le_of_eq ?_) (add_le_add h₁ h₂)
    ring

theorem pooled (N : ℕ) (hh : 0 < H N) (t : Row → ℤ) (b c e : ℝ)
    (hb : b * H N ≤ sift N ordinary) (hc : c * H N ≤ sift N shifted)
    (h : ∀ r ∈ marked, (t r:ℝ) / Budget.den * H N ≤ obs N r)
    (he : R-18*e ≤ 12.6792453*b + 5.3207547*c + (unitsAt t marked:ℝ)/Budget.den/10^7) :
    Pooled N e := by
  refine ⟨(small N ordinary).card, ?_⟩
  rw [full_lower,ledger]
  linarith only [hb,hc,total_lower N marked t h,mul_le_mul_of_nonneg_right he hh.le]

end Article169.Book52
