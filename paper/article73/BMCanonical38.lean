import EndJournal37
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3500000
set_option maxRecDepth 90000
noncomputable section
open scoped UpperHalfPlane Classical
open MeasureTheory Filter GoldbachBelowTwo.V7Port.Spectral Review208
open GoldbachBelowTwo.Audit209.Budget (whittaker)
namespace GoldbachBelowTwo.Hydra051.Bridge38
open FoldPairs FoldPairs.ReadLine
variable {q : ℕ}

/-- A column indexed by actual cusp orbits. No choice of Eisenstein basis. -/
def canonical (S : Review205.Seeds q) (d : ℤ) (t : ℝ) : ℂ :=
  whittaker d.natAbs (fun i : Review205.Seeds q => observe critical i 1 d) S t

/-- The frequency-zero and spectral-zero values are immaterial here. -/
theorem identify (i : Both q) {t : ℝ} (ht : 0 < t)
    {A : ℝ → ℤ → ℂ} {ρ : ℤ → ℂ}
    (hs : ∀ v : ℍ, HasSum (fun d : ℤ => A v.im d * eAdd ((d:ℝ)*v.re)) (actual q t i v))
    (hw : ∀ y : ℝ, 0 < y → ∀ d : ℤ, d ≠ 0 → A y d = ρ d * Wzero t y d.natAbs)
    {d : ℤ} (hd : d ≠ 0) : canonical i.1 d (if i.2 then -t else t) = ρ d := by
  have hsamp : sampled 1 t d (actual q t i) (ρ d) :=
    (Split31.reads_at hs t d).2.trans (hw _ (Nat.cast_pos.mpr (testHeight_pos t)) d hd)
  have ev : col q 1 d t i = fromW d t (ρ d) := (read_col ht 1 hd i).trans (read_T hd hsamp)
  have em : measureFactor (if i.2 then -t else t) = measureFactor t := by
    split <;> simp [measureFactor, mul_neg]
  have hn : (Real.sqrt (d.natAbs:ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos_of_pos (Nat.cast_pos.mpr (Int.natAbs_pos.mpr hd))).ne'
  have hm : measureFactor t ≠ 0 := Complex.ofReal_ne_zero.mpr
    (Real.sqrt_pos_of_pos (Real.cosh_pos _)).ne'
  change col q 1 d t i * measureFactor (if i.2 then -t else t) / (Real.sqrt (d.natAbs:ℝ):ℂ) = _
  rw [ev, em, fromW, div_mul_cancel₀ _ hm, mul_comm, mul_div_cancel_right₀ _ hn]

/-- Both signs are supplied by the actual rows; no symmetry of a Fourier
coefficient or of an Eisenstein series is postulated. -/
def HasRows (w : ℍ → ℂ) (t : ℝ) (a : ℤ → ℂ) : Prop :=
  ∃ A : ℝ → ℤ → ℂ,
    (∀ v : ℍ, HasSum (fun d : ℤ => A v.im d * eAdd ((d:ℝ)*v.re)) (w v)) ∧
    ∀ y : ℝ, 0 < y → ∀ d : ℤ, d ≠ 0 → A y d = a d * Wzero t y d.natAbs

theorem both_rows {t : ℝ} (ht : 0 < t) (i : Both q)
    (h : ∃ a, HasRows (actual q t i) t a) :
    HasRows (actual q t i) (if i.2 then -t else t)
      (fun d => canonical i.1 d (if i.2 then -t else t)) := by
  obtain ⟨a,A,hs,hw⟩ := h
  refine ⟨A,hs,fun y hy d hd => ?_⟩
  dsimp only
  rw [identify i ht hs hw hd, hw _ hy d hd]
  split
  · simp only [Wzero, besselK, Complex.ofReal_neg, mul_neg, neg_mul, Complex.cosh_neg]
  · rfl

theorem unfold_rows (hp : ∀ᵐ t : ℝ, 0 < t → ∀ i : Both q, ∃ a, HasRows (actual q t i) t a) :
    ∀ᵐ t : ℝ, ∀ S : Review205.Seeds q,
      HasRows (Review205.wave critical S t) t (fun d => canonical S d t) := by
  have hr := (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving
  have hn : ∀ᵐ t : ℝ, t ≠ 0 := by rw [ae_iff]; simp
  filter_upwards [hp, hr.ae hp, hn] with t ht ht' hz
  intro S
  rcases lt_or_gt_of_ne hz with h|h
  · have htneg := neg_pos.mpr h
    have v := both_rows htneg (S,true) (ht' htneg (S,true))
    simpa only [actual, ite_true, neg_neg] using v
  · exact both_rows h (S,false) (ht h (S,false))

#print axioms identify
#print axioms both_rows
#print axioms unfold_rows
end GoldbachBelowTwo.Hydra051.Bridge38
