import Page151

/-! Finite smooth dyadic decomposition of positive-ray tests.
The factors telescope on the support of the input. No trace identity is used. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2200000
noncomputable section
open scoped ContDiff
open Set

namespace GoldbachBelowTwo.Hydra051.Independent.B14

variable {f : ℝ → ℂ} {X x : ℝ}

/-- A smooth step from zero at X to one at 2X for positive X. -/
def rise (X x : ℝ) : ℂ := Real.smoothTransition ((x - X) / X)

theorem rise_smooth (X : ℝ) : ContDiff ℝ ∞ (rise X) :=
  Complex.ofRealCLM.contDiff.comp
    (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const X))

theorem rise_zero (hX : 0 < X) (hx : x ≤ X) : rise X x = 0 := by
  have h : (x - X) / X ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) hX.le
  simp only [rise, Real.smoothTransition.zero_of_nonpos h, Complex.ofReal_zero]

theorem rise_one (hX : 0 < X) (hx : 2 * X ≤ x) : rise X x = 1 := by
  have h : 1 ≤ (x - X) / X := (le_div_iff₀ hX).mpr (by linarith only [hx])
  simp only [rise, Real.smoothTransition.one_of_one_le h, Complex.ofReal_one]

/-- A single term in the dyadic expansion, on the original domain ℝ. -/
def piece (X : ℝ) (f : ℝ → ℂ) (x : ℝ) : ℂ := (rise X x - rise (2 * X) x) * f x

theorem piece_subset (X : ℝ) (f : ℝ → ℂ) : tsupport (piece X f) ⊆ tsupport f :=
  tsupport_mul_subset_right (f := fun t => rise X t - rise (2 * X) t) (g := f)

theorem piece_test (hf : FoldPairs.test f) (X : ℝ) : FoldPairs.test (piece X f) :=
  ⟨((rise_smooth X).sub (rise_smooth (2 * X))).mul hf.1,
    hf.2.1.mul_left, (piece_subset X f).trans hf.2.2⟩

theorem piece_window (hX : 0 < X) (f : ℝ → ℂ) :
    tsupport (piece X f) ⊆ Icc X (4 * X) := by
  have h2 : 0 < 2 * X := by positivity
  refine closure_minimal ?_ isClosed_Icc
  intro t ht
  change piece X f t ≠ 0 at ht
  constructor
  · by_contra! h
    exact ht (by simp only [piece, rise_zero hX h.le,
      rise_zero h2 (show t ≤ 2 * X by linarith only [h, hX]), sub_self, zero_mul])
  · by_contra! h
    exact ht (by simp only [piece, rise_one hX (show 2 * X ≤ t by linarith only [h, hX]),
      rise_one h2 (show 2 * (2 * X) ≤ t by linarith only [h]), sub_self, zero_mul])

/-- A finite identity on all of ℝ, before imposing support conditions. -/
theorem telescope (a : ℝ) (n : ℕ) (f : ℝ → ℂ) (x : ℝ) :
    (∑ i ∈ Finset.range n, piece (2 ^ i * a) f) x =
      (rise a x - rise (2 ^ n * a) x) * f x := by
  rw [Finset.sum_apply]
  simpa only [piece, ← Finset.sum_mul, pow_succ', mul_assoc, pow_zero, one_mul] using
    congrArg (fun z : ℂ => z * f x)
      (Finset.sum_range_sub' (fun i : ℕ => rise (2 ^ i * a) x) n)

/-- Positive compact support supplies both endpoints, including the empty case. -/
theorem enclose (hf : FoldPairs.test f) :
    ∃ a : ℝ, 0 < a ∧ ∃ n : ℕ, tsupport f ⊆ Icc (2 * a) (2 ^ (n + 1) * a) := by
  by_cases hn : (tsupport f).Nonempty
  · obtain ⟨m, hm⟩ := hf.2.1.isCompact.exists_isLeast hn
    have hp : 0 < m := hf.2.2 hm.1
    have ha : 0 < m / 2 := half_pos hp
    obtain ⟨u, hu⟩ := hf.2.1.isCompact.bddAbove
    obtain ⟨n, hn'⟩ := pow_unbounded_of_one_lt (u / (m / 2)) (by norm_num : (1 : ℝ) < 2)
    refine ⟨m / 2, ha, n, ?_⟩
    intro t ht
    refine ⟨by rw [two_mul, add_halves]; exact hm.2 ht, ?_⟩
    exact (hu ht).trans (((div_lt_iff₀ ha).mp hn').le.trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
        (Nat.le_succ n)) ha.le))
  · exact ⟨1, one_pos, 0, fun t ht => (hn ⟨t, ht⟩).elim⟩

/-- Explicit dyadic reconstruction. The last index n is included. -/
theorem exists_dyadic (hf : FoldPairs.test f) :
    ∃ a : ℝ, 0 < a ∧ ∃ n : ℕ, f = ∑ i ∈ Finset.range (n + 1), piece (2 ^ i * a) f := by
  obtain ⟨a, ha, n, hs⟩ := enclose hf
  refine ⟨a, ha, n, ?_⟩
  funext t
  rw [telescope]
  by_cases ht : f t = 0
  · rw [ht, mul_zero]
  · have h := hs (subset_tsupport f (show t ∈ Function.support f from ht))
    rw [rise_one ha h.1, rise_zero (by positivity) h.2, sub_zero, one_mul]

/-- Finite sum with a positive scale for each summand and no added hypotheses. -/
theorem exists_narrow_sum (hf : FoldPairs.test f) :
    ∃ (n : ℕ) (g : ℕ → ℝ → ℂ), f = ∑ i ∈ Finset.range (n + 1), g i ∧
      ∀ i : ℕ, FoldPairs.test (g i) ∧ tsupport (g i) ⊆ tsupport f ∧
        ∃ X : ℝ, 0 < X ∧ tsupport (g i) ⊆ Icc X (8 * X) := by
  obtain ⟨a, ha, n, he⟩ := exists_dyadic hf
  refine ⟨n, fun i => piece (2 ^ i * a) f, he, fun i =>
    ⟨piece_test hf _, piece_subset _ _, 2 ^ i * a, ?_⟩⟩
  have hX : 0 < 2 ^ i * a := by positivity
  exact ⟨hX, (piece_window hX f).trans (Icc_subset_Icc_right
    (mul_le_mul_of_nonneg_right (by norm_num : (4 : ℝ) ≤ 8) hX.le))⟩

/-- Partial sums remain admissible positive-ray tests. -/
theorem test_add {g : ℝ → ℂ} (hf : FoldPairs.test f) (hg : FoldPairs.test g) :
    FoldPairs.test (f + g) :=
  ⟨hf.1.add hg.1, hf.2.1.add hg.2.1, (tsupport_add f g).trans (union_subset hf.2.2 hg.2.2)⟩

/-- Elimination principle for conclusions that use the proof of admissibility.
The sum is nonempty, so there is no separate zero case for callers. -/
theorem narrow_induction {P : ∀ g : ℝ → ℂ, FoldPairs.test g → Prop}
    (hf : FoldPairs.test f)
    (small : ∀ (X : ℝ), 0 < X → ∀ (g : ℝ → ℂ) (hg : FoldPairs.test g),
      tsupport g ⊆ Icc X (8 * X) → P g hg)
    (add : ∀ (g h : ℝ → ℂ) (hg : FoldPairs.test g) (hh : FoldPairs.test h),
      P g hg → P h hh → P (g + h) (test_add hg hh)) : P f hf := by
  obtain ⟨n, g, he, hw⟩ := exists_narrow_sum hf
  have single (i : ℕ) : P (g i) (hw i).1 := by
    obtain ⟨X, hX, hs⟩ := (hw i).2.2
    exact small X hX (g i) (hw i).1 hs
  have partial_sum (k : ℕ) :
      ∃ hk : FoldPairs.test (∑ i ∈ Finset.range (k + 1), g i),
        P (∑ i ∈ Finset.range (k + 1), g i) hk := by
    induction k with
    | zero =>
      rw [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      exact ⟨(hw 0).1, single 0⟩
    | succ k ih =>
      obtain ⟨hk, hp⟩ := ih
      rw [Finset.sum_range_succ]
      exact ⟨test_add hk (hw (k + 1)).1, add _ _ hk (hw (k + 1)).1 hp (single (k + 1))⟩
  obtain ⟨_, hp⟩ := partial_sum n
  subst f
  exact hp

end GoldbachBelowTwo.Hydra051.Independent.B14
