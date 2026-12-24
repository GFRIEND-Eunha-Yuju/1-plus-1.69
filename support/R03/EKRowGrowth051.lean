import EKSplit051
/-! The weighted positive diagonal, not a bare large sieve inequality,
controls every row simultaneously. No exchange with the uncountable height variable. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 5200000
noncomputable section
open scoped UpperHalfPlane ENNReal
open MeasureTheory Filter GoldbachBelowTwo.V7Port.Spectral Review208
namespace GoldbachBelowTwo.Hydra051.FoldPairs.ReadLine.Row32
open RaySum

/-- A Tonelli bound for real nonnegative summands. -/
theorem dominate {μ : Measure ℝ} (F : ℕ → ℝ → ℝ)
    (nn : ∀ i x, 0 ≤ F i x) (hi : ∀ i, Integrable (F i) μ)
    (hs : Summable fun i => ∫ x, F i x ∂μ) :
    ∀ᵐ x ∂μ, ∃ A : ℝ, ∀ i : ℕ, F i x ≤ A := by
  let G := fun i x => ENNReal.ofReal (F i x)
  have hm (i : ℕ) : AEMeasurable (G i) μ := (hi i).aemeasurable.ennreal_ofReal
  have hu : (∫⁻ x, ∑' i, G i x ∂μ) ≠ ∞ := by
    rw [lintegral_tsum hm]
    have he (i : ℕ) : (∫⁻ x, G i x ∂μ) = ENNReal.ofReal (∫ x, F i x ∂μ) :=
      (ofReal_integral_eq_lintegral_ofReal (hi i) (Eventually.of_forall (nn i))).symm
    rw [funext he, ← ENNReal.ofReal_tsum_of_nonneg (fun i => integral_nonneg (nn i)) hs]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_lt_top' (AEMeasurable.tsum hm) hu] with x hx
  refine ⟨(∑' i, G i x).toReal,fun i => ?_⟩
  have hl : G i x ≤ ∑' j, G j x := le_tsum (fun j => G j x) i
  simpa only [G, ENNReal.toReal_ofReal (nn i x)] using ENNReal.toReal_mono hx.ne hl

/-- On a fixed window a square-root loss in k suffices. D 0 is unused. -/
theorem on_window {μ : Measure ℝ} (D : ℕ → ℝ → ℝ) (nn : ∀ i x, 0 ≤ D i x)
    (C : ℝ) (hd : ∀ k : ℕ, Integrable (D k) μ ∧
      (∫ x, D k x ∂μ) ≤ C * (k:ℝ)^(1/2:ℝ)) :
    ∀ᵐ t ∂μ, ∃ A : ℝ, ∀ i : ℕ, i ≠ 0 → D i t ≤ A * (i:ℝ)^2 := by
  let F : ℕ → ℝ → ℝ := fun k t => D k t / (k:ℝ)^2
  have hn (i : ℕ) (x : ℝ) : 0 ≤ F i x := div_nonneg (nn i x) (sq_nonneg _)
  have hi (i : ℕ) : Integrable (F i) μ := (hd i).1.div_const _
  have hp : Summable (fun i : ℕ => C * (i:ℝ)^((1/2:ℝ)-2)) :=
    (Real.summable_nat_rpow.mpr (by norm_num : (1/2:ℝ)-2 < -1)).mul_left _
  have hs : Summable fun i => ∫ x, F i x ∂μ := by
    refine hp.of_nonneg_of_le (fun i => integral_nonneg (hn i)) ?_
    intro i
    by_cases iz : i = 0
    · subst i; norm_num [F, Real.zero_rpow]
    have pos : (0:ℝ) < i := by exact_mod_cast Nat.pos_of_ne_zero iz
    dsimp [F]
    rw [integral_div, Real.rpow_sub pos,Real.rpow_two,←mul_div_assoc]
    exact div_le_div_of_nonneg_right (hd i).2 (sq_nonneg _)
  filter_upwards [dominate F hn hi hs] with t h
  obtain ⟨A,b⟩ := h
  refine ⟨A,fun i ine => ?_⟩
  have pos : (0:ℝ) < i := by exact_mod_cast Nat.pos_of_ne_zero ine
  exact (div_le_iff₀ (by positivity : 0 < (i:ℝ)^2)).mp (b i)

/-- Countable exhaustion gives one constant for all positive frequencies at t. -/
theorem positive_axis (D : ℕ → ℝ → ℝ) (nn : ∀ i x, 0 ≤ D i x)
    (hd : ∀ B : ℕ, 1 ≤ B → ∃ C : ℝ, ∀ k : ℕ,
      IntegrableOn (D k) (Set.Ioc (0:ℝ) B) ∧
      (∫ x in Set.Ioc (0:ℝ) B, D k x) ≤ C * (k:ℝ)^(1/2:ℝ)) :
    ∀ᵐ t : ℝ, 0 < t → ∃ A : ℝ, ∀ i : ℕ, i ≠ 0 → D i t ≤ A * (i:ℝ)^2 := by
  have hh (n : ℕ) : ∀ᵐ t : ℝ, t ∈ Set.Ioc (0:ℝ) (↑(n+1 : ℕ) : ℝ) →
      ∃ A : ℝ, ∀ i : ℕ, i ≠ 0 → D i t ≤ A * (i:ℝ)^2 := by
    obtain ⟨C,h⟩ := hd (n+1) (by omega)
    exact (ae_restrict_iff' measurableSet_Ioc).mp (on_window D nn C h)
  filter_upwards [ae_all_iff.mpr hh] with t ht hpos
  obtain ⟨n,hn⟩ := exists_nat_gt t
  exact ht n ⟨hpos,hn.le.trans (by push_cast; linarith)⟩

theorem horizontal_cont {w : ℍ → ℂ}
    (dif : ∀ y : ℍ, DifferentiableAt ℝ (↑ₕ w) (y : ℂ)) (a : SL2R) (t : ℝ) :
    Continuous (fun x => w (pt a t x)) := by
  have cw : Continuous w := by
    rw [continuous_iff_continuousAt]
    intro y
    have h := (dif y).continuousAt.comp (x := y) UpperHalfPlane.continuous_coe.continuousAt
    simpa only [Function.comp_def, UpperHalfPlane.ofComplex_apply] using h
  have hc : Continuous (horizontal (testHeight t)) := by
    rw [UpperHalfPlane.isEmbedding_coe.toIsInducing.continuous_iff]
    simp only [Function.comp_def, coe_horizontal (testHeight_pos t)]
    fun_prop
  exact cw.comp (hc.const_smul a)

/-- The diagonal majorizes the *unnormalized* positive W-coefficient squared.
It can be a sum of the two different true tables; no comparison of individual rows. -/
theorem actual_rows {q m : ℕ} {U : ℝ → Fin m → ℍ → ℂ}
    (D : ℕ → ℝ → ℝ) (nn : ∀ i x, 0 ≤ D i x)
    (hd : ∀ B : ℕ, 1 ≤ B → ∃ C : ℝ, ∀ k : ℕ,
      IntegrableOn (D k) (Set.Ioc (0:ℝ) B) ∧
      (∫ x in Set.Ioc (0:ℝ) B, D k x) ≤ C * (k:ℝ)^(1/2:ℝ))
    (rows : ∀ᵐ t : ℝ, 0 < t → ∀ w ∈ gens q t (U t),
      (∀ y : ℍ, w (rayGamma q • y) = w y) ∧
      (∀ y : ℍ, DifferentiableAt ℝ (↑ₕ w) (y : ℂ)) ∧
      ∃ (A : ℝ → ℤ → ℂ) (ρ : ℤ → ℂ) (p r : ℂ),
      (∀ v : ℍ, HasSum (fun d : ℤ => A v.im d * eAdd ((d:ℝ)*v.re)) (w v)) ∧
      (∀ y : ℝ, 0 < y → ∀ d : ℤ, d ≠ 0 → A y d = ρ d * Wzero t y d.natAbs) ∧
      (∀ y : ℝ, 0 < y → A y 0 = dc (1/2+(t:ℂ)*Complex.I) (1/2-(t:ℂ)*Complex.I) p r y) ∧
      (∀ i : ℕ, i ≠ 0 → ‖2 * (Real.sqrt i : ℂ) * ρ (Review101.idx false i)‖^2 ≤ D i t)) :
    ∀ᵐ t : ℝ, 0 < t → ∀ w ∈ gens q t (U t), Full q t w ∧
      Continuous (fun x => w (pt 1 t x)) ∧
      Continuous (fun x => w (pt (GoldbachBelowTwo.Zhu.sigmaOne q) t x)) := by
  filter_upwards [positive_axis D nn hd, rows] with t ht hw pos w mem
  obtain ⟨B,b⟩ := ht pos
  obtain ⟨inv,dif,A,ρ,p,r,hs,hW,h0,hD⟩ := hw pos w mem
  refine ⟨⟨inv,dif,p,r,Real.sqrt B,Split31.paired hs hW h0,?_⟩,
    horizontal_cont dif _ _, horizontal_cont dif _ _⟩
  intro i ine
  rw [Split31.mode_eq hs hW false (Nat.pos_of_ne_zero ine)]
  have hu := (hD i ine).trans (b i ine)
  have hz : 0 ≤ B := nonneg_of_mul_nonneg_left ((sq_nonneg _).trans hu)
    (by have : (0:ℝ) < i := by exact_mod_cast Nat.pos_of_ne_zero ine
        positivity)
  simpa only [Real.sqrt_mul hz,Real.sqrt_sq (Nat.cast_nonneg i)] using Real.le_sqrt_of_sq_le hu
#print axioms actual_rows
end GoldbachBelowTwo.Hydra051.FoldPairs.ReadLine.Row32
