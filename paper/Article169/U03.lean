import Article169.Progressions

/-! Elementary bounds for one residue class in the sieve pool. -/

namespace Article169.U03
open Sift

/-- Distinct admissible primes give distinct positive quotients at most ⌊N/d⌋. -/
theorem card_ap_le (N : ℕ) {d : ℕ} (hd : 0 < d) :
    ((pool N).filter fun p ↦ p ≡ N [MOD d]).card ≤ N / d := by
  let s := (pool N).filter fun p ↦ p ≡ N [MOD d]
  have recover (p : ℕ) (hp : p ∈ s) : p < N ∧ (N - p) / d * d = N - p := by
    obtain ⟨hpool, hmod⟩ := Finset.mem_filter.mp hp
    have hlt := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hpool).1).1
    exact ⟨hlt, Nat.div_mul_cancel ((Q10.dvd_sub_iff_modEq hlt.le).mpr hmod)⟩
  calc
    s.card ≤ (Finset.Ioc 0 (N / d)).card := by
      apply Finset.card_le_card_of_injOn (fun p ↦ (N - p) / d)
      · intro p hp
        obtain ⟨hlt, he⟩ := recover p hp
        refine Finset.mem_Ioc.mpr ⟨?_, (Nat.le_div_iff_mul_le hd).mpr (he.le.trans (Nat.sub_le N p))⟩
        apply Nat.pos_of_ne_zero
        intro hz
        change (N - p) / d = 0 at hz
        rw [hz, zero_mul] at he
        exact (Nat.sub_pos_of_lt hlt).ne he
      · intro p hp q hq he
        obtain ⟨hpl, hpe⟩ := recover p hp
        obtain ⟨hql, hqe⟩ := recover q hq
        have hsub : N - p = N - q := hpe.symm.trans ((congrArg (· * d) he).trans hqe)
        omega
    _ = N / d := by rw [Nat.card_Ioc, Nat.sub_zero]

/-- The strict endpoint excludes quotient zero, so no additive error is needed. -/
theorem ap_one_le (N : ℕ) {d : ℕ} (hd : 0 < d) :
    ap N (fun _ ↦ 1) d ≤ (N : ℝ) / d := by
  rw [ap, Finset.sum_boole]
  apply (le_div_iff₀ (by exact_mod_cast hd : (0 : ℝ) < d)).mpr
  exact_mod_cast (Nat.le_div_iff_mul_le hd).mp (card_ap_le N hd)

/-- Signed weights need only be bounded on the pool. -/
theorem abs_ap_le {N d : ℕ} {w : ℕ → ℝ} {B : ℝ} (hd : 0 < d) (hB : 0 ≤ B)
    (hw : ∀ p ∈ pool N, |w p| ≤ B) :
    |ap N w d| ≤ B * ((N : ℝ) / d) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (ap_one_le N hd) hB)
  unfold ap
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro p hp
  by_cases h : p ≡ N [MOD d]
  · simpa only [ite_eq_left h, mul_one] using hw p hp
  · simp only [ite_eq_right h, abs_zero, mul_zero, le_refl]

/-- A pointwise bound for the discrepancy appearing in the sieve remainder. -/
theorem abs_ap_sub_le {N d : ℕ} {w : ℕ → ℝ} {B : ℝ} (hd : 0 < d) (hB : 0 ≤ B)
    (hw : ∀ p ∈ pool N, |w p| ≤ B) (M : ℝ) :
    |ap N w d - M / Nat.totient d| ≤ B * ((N : ℝ) / d) + |M| / Nat.totient d := by
  refine (abs_sub _ _).trans (add_le_add (abs_ap_le hd hB hw) ?_)
  simp [abs_div]

end Article169.U03
