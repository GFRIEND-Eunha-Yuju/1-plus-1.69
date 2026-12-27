import Close91

/-! Check the power condition and the representation directly in ℕ. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000
open GoldbachBelowTwo
namespace Article169.Integer91

def good (m n N p : ℕ) : Prop :=
  Nat.Prime p ∧ (Nat.Prime (N-p) ∨
    ∃ r q : ℕ, Nat.Prime r ∧ Nat.Prime q ∧ r ≤ q ∧ N = p + r*q ∧ r^n ≤ q^m)

open scoped Classical in
def count (m n N : ℕ) :=
  ((Finset.range N).filter (good m n N)).card

theorem power {m n : ℕ} (hn : 0 < n) (r q : ℕ) :
    (r:ℝ) ≤ (q:ℝ) ^ ((m:ℝ)/n) ↔ r^n ≤ q^m := by
  have hr : 0 ≤ (r:ℝ) := Nat.cast_nonneg r
  have hq : 0 ≤ (q:ℝ) := Nat.cast_nonneg q
  have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  rw [← Real.rpow_le_rpow_iff hr (Real.rpow_nonneg hq ((m:ℝ)/n)) hp,
    ← Real.rpow_mul hq,div_mul_cancel₀ _ hp.ne',Real.rpow_natCast,Real.rpow_natCast]
  exact_mod_cast Iff.rfl

theorem convert {m n N p : ℕ} (hn : 0 < n) (hp : p < N) :
    (Nat.Prime p ∧ FactorOK ((m:ℝ)/n) (N-p)) ↔ good m n N p := by
  unfold good FactorOK
  simp only [power hn, Nat.sub_eq_iff_eq_add hp.le,add_comm p]

theorem count_eq {m n : ℕ} (hn : 0 < n) (N : ℕ) :
    GoldbachBelowTwo.D ((m:ℝ)/n) N = count m n N := by
  classical
  unfold GoldbachBelowTwo.D count
  congr 1
  apply Finset.filter_congr
  exact fun _ h ↦ convert hn (Finset.mem_range.mp h)

theorem exact_count (N : ℕ) (he : Even N) (hn : GoldbachBelowTwo.E 7 14000 ≤ N) :
    (3439258:ℝ)/10^12 * GoldbachBelowTwo.H N < (count 45444282831999 50000000000000 N:ℝ) := by
  rw [← count_eq (by decide : 0 < 50000000000000),
    show ((45444282831999:ℕ):ℝ)/((50000000000000:ℕ):ℝ) = 0.90888565663998 by norm_num]
  exact Best91.explicit_count N he hn

theorem representation (N : ℕ) (he : Even N) (hn : GoldbachBelowTwo.E 7 14000 ≤ N) :
    ∃ p : ℕ, p < N ∧ Nat.Prime p ∧
      (Nat.Prime (N-p) ∨ ∃ r q : ℕ, Nat.Prime r ∧ Nat.Prime q ∧ r ≤ q ∧
        N = p + r*q ∧ r^11 ≤ q^10) := by
  obtain ⟨p,hp,hl,h⟩ := Best91.one_plus_1p90888565663998 N he hn
  refine ⟨p,hl,hp,?_⟩
  rcases h with h|⟨r,q,hr,hq,hle,hprod,hpow⟩
  · exact Or.inl h
  · refine Or.inr ⟨r,q,hr,hq,hle,?_,(power (m:=10) (n:=11) (by decide) r q).mp ?_⟩
    · omega
    · exact hpow.trans (Real.rpow_le_rpow_of_exponent_le
        (by exact_mod_cast hq.one_lt.le) (by norm_num))

theorem article_count (N : ℕ) :
    GoldbachBelowTwo.D GoldbachBelowTwo.b170 N = count 349999 500000 N := by
  rw [← count_eq (by decide : 0 < 500000)]
  norm_num [GoldbachBelowTwo.b170]

#print axioms power
#print axioms convert
#print axioms count_eq
#print axioms exact_count
#print axioms representation
#print axioms article_count
end Article169.Integer91

