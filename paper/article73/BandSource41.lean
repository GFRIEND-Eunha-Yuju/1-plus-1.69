import BandTransfer40
/-! From two literal estimates at the T infinity chart to the two actual F forms.
The traces are simultaneous in the frequencies. The inputs below do not include
an estimate for either F band or a Gram identity. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 150000
noncomputable section
open scoped UpperHalfPlane MatrixGroups Classical ContDiff ComplexConjugate
open Filter Topology MeasureTheory Finset GoldbachBelowTwo.V7Port.Spectral
open Review207.Budget.Fold.Journal Review207.Budget.Fold.Journal.Book
open Review207.Budget.Fold.Print (root)
open Z216.Fold.Print.T17 Z216.Fold.Modes.Edge051 Review200.PrintedRaw Geo208.BookSieve
open Audit236 Geo208.BookSieve.Grid212 BesselPort214.Ord.T17Paper
namespace GoldbachBelowTwo.Hydra051.Band41
open Paper39 WitnessMove Transfer37 FoldPairs FoldPairs.EKBlock FoldPairs.ReadLine FoldPairs.RaySum Review208
open Calibration Calibration.Split Band40
variable {z m : ℕ} {T F : Maa} {H K : HolData}
  {U : ℝ → Fin m → ℍ → ℂ} {dt : (table T H).Discrete} {base : (table F K).BasisAt z}
  {d M P N R : ℝ}

def budget (M P : ℝ) : ℝ := max (4*M) (4*Real.pi*P)

theorem budget_pos (hm : 0 < M) (P : ℝ) : 0 < budget M P :=
  lt_of_lt_of_le (by positivity : 0 < 4*M) (le_max_left _ _)

theorem band_cost {u C : ℝ} (hz : 1 ≤ z) (hn : 1/2 ≤ N)
    (h : u*C ≤ budget M P) (a : Vector12 N) :
    u * (rhs26 C d R N z 1 z * l2sq N (extend12 a)) ≤
      budget M P * (R^2 + (z:ℝ)⁻¹*N^(1+d)) * ‖a‖^2 := by
  have hn0 : 0 < N := by linarith
  rw [← restrict12_norm hn,restrict12_extend,rhs26,den_gcd hz (Or.inl rfl),
    Nat.cast_one,Real.sqrt_one,one_mul,one_mul,inv_mul_eq_div,← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (by positivity)) (sq_nonneg _)

/-- A pair of actual bounds, at the infinity representative of width one, for
all complex coefficient vectors. No trace or large-sieve hypothesis at the other cusp. -/
theorem infinity (hz : 1 ≤ z)
    (et : Expansion T 1) (ef : Expansion F 1)
    (ct : ∀ i, ∃ κ : ℂ, IsMaassCuspForm z κ (T.form i))
    (cmp : ∀ h : ℕ, 0 < h → Windows T F h (fun j => product (column U 1 h)
      (column U 1 (Review101.idx true (j+1)))) (infinityCol z h))
    (rows : ∃ V : ℕ → ℝ → ℝ, (∀ i x, 0 ≤ V i x) ∧
            (∀ B : ℕ, 1 ≤ B → ∃ C : ℝ, ∀ k : ℕ,
            IntegrableOn (V k) (Set.Ioc (0:ℝ) B) ∧
            (∫ x in Set.Ioc (0:ℝ) B, V k x) ≤ C * (k:ℝ)^(1/2:ℝ)) ∧
            (∀ᵐ t : ℝ, 0 < t → ∀ w ∈ gens z t (U t),
            (∀ y : ℍ, w (rayGamma z • y) = w y) ∧
            (∀ y : ℍ, DifferentiableAt ℝ (↑ₕ w) (y : ℂ)) ∧
            ∃ (A : ℝ → ℤ → ℂ) (ρ : ℤ → ℂ) (p r : ℂ),
            (∀ v : ℍ, HasSum (fun j : ℤ => A v.im j * eAdd ((j:ℝ)*v.re)) (w v)) ∧
            (∀ y : ℝ, 0 < y → ∀ j : ℤ, j ≠ 0 → A y j = ρ j * Wzero t y j.natAbs) ∧
            (∀ y : ℝ, 0 < y → A y 0 = dc (1/2+(t:ℂ)*Complex.I) (1/2-(t:ℂ)*Complex.I) p r y) ∧
            (∀ i : ℕ, i ≠ 0 → ‖2 * (Real.sqrt i : ℂ) * ρ (Review101.idx false i)‖^2 ≤ V i t)))
    (tr : ∀ h l : ℕ, 0 < h → 0 < l → ∀ g : ℝ → ℂ, ContDiff ℝ ∞ g → HasCompactSupport g → tsupport g ⊆ Set.Ioi 0 →
      Tendsto (jointII T H dt (product (column U 1 h) (column U 1 l)) h l g) atTop (𝓝 (geomII z h l g)) ∧
      Tendsto (jointII F K base.discrete (sameII z h l) h l g) atTop (𝓝 (geomII z h l g)))
    (m26 : Band26 (mc17 dt) (mW (table T H)) (rm17 (table T H) 1 false) z z M d)
    (h26 : Band26 (hc17 (table T H)) (wh17 (table T H)) (rh17 (table T H) 1) z z P d)
    (hr : 1 ≤ R) (hn : 1/2 ≤ N) (a : Vector12 N) :
    let D := table F K
    let J := budget M P * (R^2 + (z:ℝ)⁻¹*N^(1+d)) * ‖a‖^2
    finiteForm (hc17 D R) (holWeight D) (holColumn F K 1) a ≤ J ∧
    finiteForm (mc17 base.discrete R) (mW D) (fun i n => D.rho i 1 n) a ≤ J := by
  obtain ⟨V,nn,hdV,series⟩ := rows
  have ok := Row32.actual_rows (q := z) (U := U) V nn hdV series
  obtain ⟨me,he⟩ := joint_band (base:=base) (dt:=dt) hz et ef ct cmp ok tr R N hn (extend12 a)
  have g : AtM (table F K) z 1 := ⟨base, fun i => ef.read (base.pos i) K⟩
  constructor
  · conv_lhs => rw [← restrict12_extend a,restrictForm _ _ _ hn,scaleH22 F K 1 R N hn,← he]
    exact (mul_le_mul_of_nonneg_left (h26 R hr N hn (extend12 a)) (by positivity : 0 ≤ 4*Real.pi)).trans
      (band_cost hz hn (le_max_right _ _) a)
  · conv_lhs => rw [← restrict12_extend a,restrictForm _ _ _ hn,scaleM22 g R N hn,← me]
    exact (mul_le_mul_of_nonneg_left (m26 R hr N hn (extend12 a)) (by norm_num : (0:ℝ) ≤ 4)).trans
      (band_cost hz hn (le_max_left _ _) a)

#print axioms budget_pos
#print axioms band_cost
#print axioms infinity
end GoldbachBelowTwo.Hydra051.Band41
