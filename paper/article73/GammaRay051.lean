import CalibrationCleared051

/-! Appendix R.2–R.4: actual additive twists, absolute convergence and radial factors.
`c n` is the coefficient at signed frequency σ n (n ≥ 1). In contrast, `ρ i` is a W
column indexed from zero, at frequency σ (i+1). The two ray identities and analyticity
of the high integrals remain inputs, not consequences of coefficient bounds. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
noncomputable section
open Filter Set
namespace GoldbachBelowTwo.Hydra051.Calibration.GammaRay

/-- `e(ε σ n/q)`; allowing real signs includes both rays and either surviving side. -/
def phase (q : ℕ) (ε σ : ℝ) (n : ℕ) : ℂ :=
  Complex.exp (↑(2 * Real.pi * (ε * σ * n / q) : ℝ) * Complex.I)

@[simp] theorem norm_phase (q : ℕ) (ε σ : ℝ) (n : ℕ) : ‖phase q ε σ n‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

theorem phase_ne_zero (q : ℕ) (ε σ : ℝ) (n : ℕ) : phase q ε σ n ≠ 0 :=
  Complex.exp_ne_zero _

/-- R.3; division by √0 also gives the stipulated zero coefficient. -/
def a (q : ℕ) (ε σ : ℝ) (c : ℕ → ℂ) (n : ℕ) : ℂ :=
  c n / (Real.sqrt n : ℂ) * phase q ε σ n

@[simp] theorem a_zero (q : ℕ) (ε σ : ℝ) (c : ℕ → ℂ) : a q ε σ c 0 = 0 := by
  simp [a]

theorem norm_a (q : ℕ) (ε σ : ℝ) (c : ℕ → ℂ) (n : ℕ) :
    ‖a q ε σ c n‖ = ‖c n‖ / Real.sqrt n := by
  rw [a, norm_mul, norm_phase, mul_one, norm_div, Complex.norm_of_nonneg (Real.sqrt_nonneg _)]

private theorem sqrt_ne_zero {n : ℕ} (hn : n ≠ 0) : (Real.sqrt n : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (Real.sqrt_pos_of_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))).ne'

/-- The final `RayExpansion` field for the raw K-Bessel coefficients. -/
theorem weight (q : ℕ) (ε σ : ℝ) (c : ℕ → ℂ) (i : ℕ) :
    ∃ w : ℂ, w ≠ 0 ∧ a q ε σ c (i+1) = w * c (i+1) := by
  refine ⟨phase q ε σ (i+1) / (Real.sqrt (i+1 : ℕ) : ℂ),
    div_ne_zero (phase_ne_zero q ε σ (i+1)) (sqrt_ne_zero (Nat.succ_ne_zero i)), ?_⟩
  unfold a
  ring

/-- W column convention of R.4, with `ρ i = ρ(σ(i+1))`. -/
def ofW (ρ : ℕ → ℂ) (n : ℕ) : ℂ := 2 * (Real.sqrt n : ℂ) * ρ (n-1)

def kappa (q : ℕ) (ε σ : ℝ) (n : ℕ) : ℂ := 2 * phase q ε σ n

@[simp] theorem norm_kappa (q : ℕ) (ε σ : ℝ) (n : ℕ) : ‖kappa q ε σ n‖ = 2 := by
  simp [kappa]

theorem kappa_ne_zero (q : ℕ) (ε σ : ℝ) (n : ℕ) : kappa q ε σ n ≠ 0 :=
  mul_ne_zero two_ne_zero (phase_ne_zero q ε σ n)

theorem a_ofW (q : ℕ) (ε σ : ℝ) (ρ : ℕ → ℂ) (i : ℕ) :
    a q ε σ (ofW ρ) (i+1) = kappa q ε σ (i+1) * ρ i := by
  rw [a, ofW, Nat.add_sub_cancel, kappa, mul_right_comm (2 : ℂ),
    mul_div_cancel_right₀ _ (sqrt_ne_zero (Nat.succ_ne_zero i)), mul_right_comm]

theorem weightW (q : ℕ) (ε σ : ℝ) (ρ : ℕ → ℂ) (i : ℕ) :
    ∃ w : ℂ, w ≠ 0 ∧ a q ε σ (ofW ρ) (i+1) = w * ρ i :=
  ⟨kappa q ε σ (i+1), kappa_ne_zero q ε σ (i+1), a_ofW q ε σ ρ i⟩

/-! A single absolute line is independent of the additive twist. No evaluation
of a totalized `LSeries` is used to infer convergence. -/

theorem summable_iff (q : ℕ) (ε σ : ℝ) (c : ℕ → ℂ) (s : ℂ) :
    LSeriesSummable (a q ε σ c) s ↔
      Summable (fun i : ℕ ↦ ‖c (i+1)‖ / ((i+1 : ℕ) : ℝ) ^ (s.re + 1/2)) := by
  unfold LSeriesSummable
  rw [← summable_norm_iff, ← summable_nat_add_iff 1]
  refine iff_of_eq (congrArg (fun f : ℕ → ℝ ↦ Summable f) ?_)
  funext i
  have h : 0 < ((i+1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos i)
  rw [LSeries.norm_term_eq, ite_eq_right (Nat.succ_ne_zero i), norm_a, Real.sqrt_eq_rpow,
    div_div, Real.rpow_add h, mul_comm]

theorem abscissa_eq (q q' : ℕ) (ε σ ε' σ' : ℝ) (c : ℕ → ℂ) :
    LSeries.abscissaOfAbsConv (a q ε σ c) = LSeries.abscissaOfAbsConv (a q' ε' σ' c) := by
  unfold LSeries.abscissaOfAbsConv
  exact congrArg sInf (congrArg (Set.image Real.toEReal) (Set.ext fun x ↦
    (summable_iff q ε σ c x).trans (summable_iff q' ε' σ' c x).symm))

/-- An absolute convergence witness at just one complex point on either ray suffices. -/
theorem abscissa_lt_top_of_summable {q : ℕ} {ε σ : ℝ} {c : ℕ → ℂ} {s : ℂ}
    (ε' : ℝ) (h : LSeriesSummable (a q ε σ c) s) :
    LSeries.abscissaOfAbsConv (a q ε' σ c) < ⊤ := by
  rw [abscissa_eq q q ε' σ ε σ c]
  exact h.abscissaOfAbsConv_le.trans_lt (EReal.coe_lt_top _)

theorem abscissa_lt_top_of_line (q : ℕ) (ε σ : ℝ) {c : ℕ → ℂ} {x : ℝ}
    (h : Summable (fun i : ℕ ↦ ‖c (i+1)‖ / ((i+1 : ℕ) : ℝ) ^ (x + 1/2))) :
    LSeries.abscissaOfAbsConv (a q ε σ c) < ⊤ := by
  have hs := (summable_iff q ε σ c (x : ℂ)).mpr h
  exact hs.abscissaOfAbsConv_le.trans_lt (EReal.coe_lt_top _)

/-- Directly consume `Split.of_split`'s coefficient bound when it is already available. -/
theorem abscissa_lt_top_of_bound {u : ℕ → ℂ} {M : ℝ}
    (h : ∃ C : ℝ, ∀ n : ℕ, n ≠ 0 → ‖u n‖ ≤ C * (n : ℝ) ^ M) :
    LSeries.abscissaOfAbsConv u < ⊤ := by
  refine (LSeries.abscissaOfAbsConv_le_of_le_const_mul_rpow h).trans_lt ?_
  simpa only [EReal.coe_add, EReal.coe_one] using EReal.coe_lt_top (M+1)

/-- The half-power loss of R.1 is exactly cancelled, with the same constant. -/
theorem power (q : ℕ) (ε σ : ℝ) {c : ℕ → ℂ} {M : ℝ}
    (h : ∃ C : ℝ, ∀ n : ℕ, n ≠ 0 → ‖c n‖ ≤ C * (n : ℝ) ^ (M + 1/2)) :
    ∃ C : ℝ, ∀ n : ℕ, n ≠ 0 → ‖a q ε σ c n‖ ≤ C * (n : ℝ) ^ M := by
  obtain ⟨C, hC⟩ := h
  refine ⟨C, fun n hn ↦ ?_⟩
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  rw [norm_a, div_le_iff₀ (Real.sqrt_pos_of_pos hn'), Real.sqrt_eq_rpow,
    mul_assoc, ← Real.rpow_add hn']
  exact hC n hn

/-- R.1 literally has `(1+n)^(M+1/2)`; at positive frequencies `1+n ≤ 2n`. -/
theorem power_of_one_add {c : ℕ → ℂ} {M : ℝ} (hM : 0 ≤ M)
    (h : ∃ C : ℝ, ∀ n : ℕ, n ≠ 0 → ‖c n‖ ≤ C * (1 + (n : ℝ)) ^ (M + 1/2)) :
    ∃ C : ℝ, ∀ n : ℕ, n ≠ 0 → ‖c n‖ ≤ C * (n : ℝ) ^ (M + 1/2) := by
  obtain ⟨C, hC⟩ := h
  refine ⟨max C 0 * (2 : ℝ) ^ (M + 1/2), fun n hn ↦ (hC n hn).trans ?_⟩
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  rw [mul_assoc, ← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (Nat.cast_nonneg n)]
  exact mul_le_mul (le_max_left ..)
    (Real.rpow_le_rpow (by positivity) (by linarith) (by linarith))
    (Real.rpow_nonneg (by positivity) _) (le_max_right ..)

theorem abscissa_le_of_power (q : ℕ) (ε σ : ℝ) {c : ℕ → ℂ} {M : ℝ}
    (h : ∃ C : ℝ, ∀ n : ℕ, n ≠ 0 → ‖c n‖ ≤ C * (n : ℝ) ^ (M + 1/2)) :
    LSeries.abscissaOfAbsConv (a q ε σ c) ≤ ((M + 1 : ℝ) : EReal) := by
  simpa only [EReal.coe_add, EReal.coe_one] using
    LSeries.abscissaOfAbsConv_le_of_le_const_mul_rpow (power q ε σ h)

theorem abscissa_lt_top_of_power (q : ℕ) (ε σ : ℝ) {c : ℕ → ℂ} {M : ℝ}
    (h : ∃ C : ℝ, ∀ n : ℕ, n ≠ 0 → ‖c n‖ ≤ C * (n : ℝ) ^ (M + 1/2)) :
    LSeries.abscissaOfAbsConv (a q ε σ c) < ⊤ :=
  (abscissa_le_of_power q ε σ h).trans_lt (EReal.coe_lt_top _)

theorem summable_of_power (q : ℕ) (ε σ : ℝ) {c : ℕ → ℂ} {M : ℝ} {s : ℂ}
    (h : ∃ C : ℝ, ∀ n : ℕ, n ≠ 0 → ‖c n‖ ≤ C * (n : ℝ) ^ (M + 1/2))
    (hs : M + 1 < s.re) : LSeriesSummable (a q ε σ c) s :=
  LSeriesSummable_of_abscissaOfAbsConv_lt_re
    ((abscissa_le_of_power q ε σ h).trans_lt (EReal.coe_lt_coe_iff.mpr hs))

/-- In W coordinates the line test has no half-power shift and no factor 2. -/
theorem summable_W_iff (q : ℕ) (ε σ : ℝ) (ρ : ℕ → ℂ) (s : ℂ) :
    LSeriesSummable (a q ε σ (ofW ρ)) s ↔
      Summable (fun i : ℕ ↦ ‖ρ i‖ / ((i+1 : ℕ) : ℝ) ^ s.re) := by
  unfold LSeriesSummable
  rw [← summable_norm_iff, ← summable_nat_add_iff 1]
  simp only [LSeries.norm_term_eq, ite_eq_right (Nat.succ_ne_zero _), a_ofW, norm_mul,
    norm_kappa, mul_div_assoc]
  exact summable_mul_left_iff two_ne_zero

theorem abscissa_lt_top_of_W_line (q : ℕ) (ε σ : ℝ) {ρ : ℕ → ℂ} {x : ℝ}
    (h : Summable (fun i : ℕ ↦ ‖ρ i‖ / ((i+1 : ℕ) : ℝ) ^ x)) :
    LSeries.abscissaOfAbsConv (a q ε σ (ofW ρ)) < ⊤ :=
  ((summable_W_iff q ε σ ρ (x : ℂ)).mpr h).abscissaOfAbsConv_le.trans_lt (EReal.coe_lt_top _)

theorem powerW (q : ℕ) (ε σ : ℝ) {ρ : ℕ → ℂ} {M : ℝ}
    (h : ∃ C : ℝ, ∀ i : ℕ, ‖ρ i‖ ≤ C * ((i+1 : ℕ) : ℝ) ^ M) :
    ∃ C : ℝ, ∀ n : ℕ, n ≠ 0 → ‖a q ε σ (ofW ρ) n‖ ≤ C * (n : ℝ) ^ M := by
  obtain ⟨C, hC⟩ := h
  refine ⟨2 * C, fun n hn ↦ ?_⟩
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  rw [Nat.succ_eq_add_one, a_ofW, norm_mul, norm_kappa, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hC i) (by norm_num)

theorem abscissa_lt_top_of_W_power (q : ℕ) (ε σ : ℝ) {ρ : ℕ → ℂ} {M : ℝ}
    (h : ∃ C : ℝ, ∀ i : ℕ, ‖ρ i‖ ≤ C * ((i+1 : ℕ) : ℝ) ^ M) :
    LSeries.abscissaOfAbsConv (a q ε σ (ofW ρ)) < ⊤ :=
  abscissa_lt_top_of_bound (powerW q ε σ h)

/-! Real-axis factors from R.3. `B` does NOT include the clearing polynomial `Q`.
The normal derivative shifts only `B₀`, not `prefactor` or the L-series. -/

/-- The two shifts of R.3, including the purely imaginary and repeated-root cases. -/
theorem shifts {ν : ℂ} (hν : |ν.re| < 1/2) :
    0 < (1/2 + ν).re ∧ 0 < (1/2 - ν).re ∧
    max (-(1/2 + ν).re) (-(1/2 - ν).re) = |ν.re| - 1/2 := by
  obtain ⟨hm, hp⟩ := abs_lt.mp hν
  simp only [Complex.add_re, Complex.sub_re, Complex.div_ofNat_re, Complex.one_re]
  refine ⟨by linarith, by linarith, ?_⟩
  rcases le_total 0 ν.re with h | h
  · rw [abs_of_nonneg h, max_eq_right (by linarith)]; ring
  · rw [abs_of_nonpos h, max_eq_left (by linarith)]; ring

def B₀ (α β : ℂ) (x : ℝ) : ℂ := ↑((2 : ℝ) ^ (x - 3/2)) * Split.G α β x

def prefactor (q : ℕ) (x : ℝ) : ℂ :=
  ↑(((q : ℝ) / (2 * Real.pi)) ^ x / Real.sqrt (2 * Real.pi))

def B (q : ℕ) (α β : ℂ) (x : ℝ) : ℂ := prefactor q x * B₀ α β x

private theorem G_ne_zero {α β : ℂ} {x : ℝ} (hx : max (-α.re) (-β.re) < x) :
    Split.G α β x ≠ 0 := by
  intro e
  exact (Split.ratio hx).2 (by rw [Split.A, e, div_zero])

theorem B_ne_zero {q : ℕ} (hq : 0 < q) {α β : ℂ} {x : ℝ}
    (hx : max (-α.re) (-β.re) < x) : B q α β x ≠ 0 := by
  have hπ : 0 < 2 * Real.pi := mul_pos two_pos Real.pi_pos
  have hp : 0 < (q : ℝ) / (2 * Real.pi) := div_pos (Nat.cast_pos.mpr hq) hπ
  have hf := div_pos (Real.rpow_pos_of_pos hp x) (Real.sqrt_pos_of_pos hπ)
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hf.ne')
    (mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos two_pos _).ne') (G_ne_zero hx))

theorem cleared_B_ne_zero {q : ℕ} (hq : 0 < q) (α β : ℂ) :
    ∀ᶠ x : ℝ in atTop, Split.Q α β x * B q α β x ≠ 0 := by
  filter_upwards [Split.clear (α := α) (β := β) 0 0,
    eventually_gt_atTop (max (-α.re) (-β.re))] with x he hx
  exact mul_ne_zero he.1 (B_ne_zero hq hx)

theorem shift {α β : ℂ} {x : ℝ} (hx : max (-α.re) (-β.re) < x) :
    B₀ α β (x+1) = Split.A α β x * B₀ α β x := by
  unfold B₀ Split.A
  rw [show x + 1 - 3/2 = x - 3/2 + 1 by ring,
    Real.rpow_add_one (by norm_num : (2 : ℝ) ≠ 0), Complex.ofReal_mul, Complex.ofReal_ofNat]
  have hn := G_ne_zero hx
  field_simp

/-! Concrete interface to `Split.of_split` and `RayExpansion`. -/

/-- Only the two derivative identities and the positive-ray factorization are needed.
The minus ray need not have the same coefficients as the plus ray. -/
def Identities (q : ℕ) (σ : ℝ) (c : ℕ → ℂ) (α β p r : ℂ) (I J K L : ℝ → ℂ) : Prop :=
  ∀ᶠ x : ℝ in atTop,
    K x - L (-x) = Split.A α β x * (I x + J (-x) + Split.remainder α β p r x) ∧
    L x - K (-x) = Split.A α β x * (J x + I (-x) + Split.remainder α β p r x) ∧
    I x + J (-x) + Split.remainder α β p r x = B q α β x * LSeries (a q 1 σ c) x

/-- Unshifted and shifted Mellin evaluations of a *single* ray, before taking a ratio. -/
def Mellin (q : ℕ) (ε σ : ℝ) (c : ℕ → ℂ) (α β p r : ℂ) (I J K L : ℝ → ℂ) : Prop :=
  ∀ᶠ x : ℝ in atTop,
    I x + J (-x) + Split.remainder α β p r x = B q α β x * LSeries (a q ε σ c) x ∧
    K x - L (-x) = prefactor q x * B₀ α β (x+1) * LSeries (a q ε σ c) x

section
variable {q : ℕ} {σ : ℝ} {c ρ : ℕ → ℂ} {α β p r : ℂ} {I J K L : ℝ → ℂ}

/-- The exchange `(I,J,K,L) ↦ (J,I,L,K)` is essential for the reflected sign. -/
theorem identities_of_mellin (hp : Mellin q 1 σ c α β p r I J K L)
    (hm : Mellin q (-1) σ c α β p r J I L K) : Identities q σ c α β p r I J K L := by
  filter_upwards [hp, hm, eventually_gt_atTop (max (-α.re) (-β.re))] with x h₁ h₂ hx
  refine ⟨?_, ?_, h₁.1⟩
  · rw [h₁.1, h₁.2, shift hx, B]; ring
  · rw [h₂.1, h₂.2, shift hx, B]; ring

/-- A finite upper bound (even with abscissa `⊥`) gives the `hg` required by
`Split.of_split`. No separate growth hypothesis or coefficient endpoint is needed. -/
theorem growth_of_abscissa {u : ℕ → ℂ} (h : LSeries.abscissaOfAbsConv u < ⊤) :
    ∃ M C : ℝ, ∀ n : ℕ, n ≠ 0 → ‖u n‖ ≤ C * (n : ℝ) ^ M := by
  obtain ⟨x, hx, _⟩ := EReal.exists_between_coe_real h
  have hs : LSeriesSummable u (x : ℂ) := LSeriesSummable_of_abscissaOfAbsConv_lt_re hx
  exact ⟨x, hs.le_const_mul_rpow⟩

private theorem expand {row : ℕ → ℂ} (hq : 0 < q) (hα : 0 < α.re) (hβ : 0 < β.re)
    (hi : AnalyticOnNhd ℝ I univ) (hj : AnalyticOnNhd ℝ J univ)
    (hk : AnalyticOnNhd ℝ K univ) (hl : AnalyticOnNhd ℝ L univ)
    (hc : LSeries.abscissaOfAbsConv (a q 1 σ c) < ⊤)
    (hw : ∀ i : ℕ, ∃ w : ℂ, w ≠ 0 ∧ a q 1 σ c (i+1) = w * row i)
    (h : Identities q σ c α β p r I J K L) : RayExpansion row := by
  obtain ⟨M, hg⟩ := growth_of_abscissa hc
  apply Split.of_split p r (B := B q α β) hα hβ hi hj hk hl hg hw
  filter_upwards [h, eventually_gt_atTop (max (-α.re) (-β.re))] with x he hx
  exact ⟨he.1, he.2.1, B_ne_zero hq hx, he.2.2⟩

/-- R.3 with absolute frequencies indexed by `i+1` on the surviving side. -/
theorem rayExpansion (hq : 0 < q) (hα : 0 < α.re) (hβ : 0 < β.re)
    (hi : AnalyticOnNhd ℝ I univ) (hj : AnalyticOnNhd ℝ J univ)
    (hk : AnalyticOnNhd ℝ K univ) (hl : AnalyticOnNhd ℝ L univ)
    (hc : LSeries.abscissaOfAbsConv (a q 1 σ c) < ⊤)
    (h : Identities q σ c α β p r I J K L) : RayExpansion (fun i ↦ c (i+1)) :=
  expand hq hα hβ hi hj hk hl hc (weight q 1 σ c) h

/-- R.4: exactly the zero-based W row consumed by `RayExpansion.vanish` / `cross_only`. -/
theorem rayExpansionW (hq : 0 < q) (hα : 0 < α.re) (hβ : 0 < β.re)
    (hi : AnalyticOnNhd ℝ I univ) (hj : AnalyticOnNhd ℝ J univ)
    (hk : AnalyticOnNhd ℝ K univ) (hl : AnalyticOnNhd ℝ L univ)
    (hc : LSeries.abscissaOfAbsConv (a q 1 σ (ofW ρ)) < ⊤)
    (h : Identities q σ (ofW ρ) α β p r I J K L) : RayExpansion ρ :=
  expand hq hα hβ hi hj hk hl hc (weightW q 1 σ ρ) h

end
end GoldbachBelowTwo.Hydra051.Calibration.GammaRay
