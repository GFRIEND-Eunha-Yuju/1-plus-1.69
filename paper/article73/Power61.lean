import PhaseRows61

/-! Positive growth of the actual standard rows. The BM diagonal at exponent 1/2
already bounds the bare W coefficients uniformly in n, after transport to the
fixed seed table and intersection of countably many full-measure sets. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4500000
noncomputable section
open scoped Classical Topology UpperHalfPlane Matrix ComplexConjugate
open MeasureTheory Filter GoldbachBelowTwo.V7Port.Spectral GoldbachBelowTwo.Zhu
open Review189 Review208 Review200.PrintedRaw Review161 DirichletCharacter
namespace GoldbachBelowTwo.Hydra051.Power61
open Projective59 FoldPairs.EKBlock MixedBlock60 PhaseRows61

/-- Cancel the factor n in the positive diagonal, not a Bessel value. -/
private lemma unscale {C t : ℝ} {q n d : ℕ} {z : ℂ} (hc : 0 < C) (hn : 0 < n) (hd : 0 < d)
    (h : (n:ℝ) / Real.cosh (Real.pi*t) * ‖z‖^2 ≤
      C * ((q:ℝ)*(n:ℝ)^2*(1+|t|))^(1/2:ℝ) * Nat.gcd n d / d) :
    ‖z‖ ≤ Real.sqrt (C * Real.sqrt ((q:ℝ)*(1+|t|)) * Real.cosh (Real.pi*t)) := by
  have h' : (n:ℝ) / Real.cosh (Real.pi*t) * ‖z‖^2 ≤
      C * ((q:ℝ)*(n:ℝ)^2*(1+|t|))^(1/2:ℝ) := by
    refine h.trans ((div_le_iff₀ (Nat.cast_pos.mpr hd)).mpr ?_)
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.gcd_le_right n hd) (by positivity)
  rw [div_mul_eq_mul_div, ← Real.sqrt_eq_rpow,
    show (q:ℝ)*(n:ℝ)^2*(1+|t|) = (q:ℝ)*(1+|t|)*(n:ℝ)^2 by ring,
    Real.sqrt_mul (by positivity), Real.sqrt_sq (Nat.cast_nonneg n)] at h'
  have hsq : ‖z‖^2 ≤ C * Real.sqrt ((q:ℝ)*(1+|t|)) * Real.cosh (Real.pi*t) := by
    apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hn : (0:ℝ) < n)
    exact ((div_le_iff₀ (Real.cosh_pos _)).mp h').trans_eq (by ring)
  exact (Real.sqrt_sq (norm_nonneg z)).symm.trans_le (Real.sqrt_le_sqrt hsq)

/-- A common bound for all rows, both branches and all strictly positive frequencies.
No symmetry in the parameter t, and no simultaneous BM enumeration, is assumed. -/
theorem bounded (cols : Column51.Columns) (q : ℕ) [NeZero q] :
    ∀ᵐ t : ℝ, 0 < t → ∃ K : ℝ, ∀ i : IndexB q × Bool, ∀ n : ℕ, 0 < n →
      ‖PhaseRows61.std q t i (n:ℤ)‖ ≤ K := by
  obtain ⟨C,hc,H⟩ := cols (1/2) (by norm_num)
  have hq := NeZero.pos q
  have all : ∀ᵐ u : ℝ, ∀ n : ℕ, 0 < n → ∀ j : IndexB q,
      ‖Scalar208.leftCol (seedEquiv q) n j u‖^2 ≤
        C * ((q:ℝ)*(n:ℝ)^2*(1+|u|))^(1/2:ℝ) * Nat.gcd n (Scalar208.root q) /
          Scalar208.root q := by
    apply ae_all_iff.mpr
    intro n
    by_cases hn : 0 < n
    · filter_upwards [((H q hq n hn).transport hq hn (seedEquiv q)).2] with u hu _ j
      exact (Finset.single_le_sum (f := fun a ↦ ‖Scalar208.leftCol (seedEquiv q) n a u‖^2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)).trans hu
    · exact Eventually.of_forall fun _ h ↦ (hn h).elim
  have neg := (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving
  filter_upwards [all, neg.ae all] with t hp hm ht
  refine ⟨Real.sqrt (C * Real.sqrt ((q:ℝ)*(1+|t|)) * Real.cosh (Real.pi*t)), fun i n hn ↦ ?_⟩
  have hi : branch i t ≠ 0 := by unfold branch; split <;> simp [ht.ne']
  have hb : ‖Scalar208.leftCol (seedEquiv q) n (turnI q i.1) (branch i t)‖^2 ≤
      C * ((q:ℝ)*(n:ℝ)^2*(1+|t|))^(1/2:ℝ) * Nat.gcd n (Scalar208.root q) /
        Scalar208.root q := by
    unfold branch
    split
    · simpa only [abs_neg] using hm n hn (turnI q i.1)
    · exact hp n hn _
  have he : Scalar208.leftCol (seedEquiv q) n (turnI q i.1) (branch i t) =
      wCol (PhaseRows61.std q) (n:ℤ) t i := by
    rw [PhaseRows61.atI]
    exact Regular60.read (turnI q i.1) 1 hi (Int.natCast_ne_zero.mpr hn.ne')
  rw [he, wCol, contScale, Int.natAbs_natCast, norm_mul, mul_pow, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt (div_nonneg (Nat.cast_nonneg n) (Real.cosh_pos _).le)] at hb
  exact unscale hc hn (Scalar208.root_pos hq) hb

theorem of_columns (cols : Column51.Columns) (q : ℕ) [NeZero q] :
    ∀ᵐ t : ℝ, 0 < t → ∀ i, PosPower (PhaseRows61.std q t i) := by
  filter_upwards [bounded cols q] with t hb ht i
  obtain ⟨K,hK⟩ := hb ht
  refine ⟨0, K, fun n hn ↦ ?_⟩
  simpa only [Real.rpow_zero, mul_one] using hK i n hn

theorem of_raw (raw : Axis53.RawInput) (q : ℕ) [NeZero q] :
    ∀ᵐ t : ℝ, 0 < t → ∀ i, PosPower (PhaseRows61.std q t i) :=
  of_columns (Axis53.recover raw) q

theorem of_grh (grh : ∀ (n : ℕ) [NeZero n] (χ : DirichletCharacter ℂ n) (z : ℂ),
    0 < z.re → z.re < 1 → LFunction χ z = 0 → z.re = 1 / 2) (q : ℕ) [NeZero q] :
    ∀ᵐ t : ℝ, 0 < t → ∀ i, PosPower (PhaseRows61.std q t i) :=
  of_raw (Cut59.raw60 grh) q

#print axioms bounded
#print axioms of_columns
#print axioms of_raw
#print axioms of_grh
end GoldbachBelowTwo.Hydra051.Power61
