import PascadiTransfer37

/-! Change of phase in the two discrete bounds of P9. The phase is common to
both columns and is fixed before the vector, not chosen with the spectral data. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
noncomputable section
open scoped UpperHalfPlane MatrixGroups Classical
open GoldbachBelowTwo.V7Port.Spectral
open Review207.Budget.Fold.Journal Review207.Budget.Fold.Journal.Book
open Z216.Fold.Print.T17 Z216.Fold.Modes.Edge051 Review200.PrintedRaw Geo208.BookSieve
open Audit236 Geo208.BookSieve.Grid212 BesselPort214.Ord.T17Paper

namespace GoldbachBelowTwo.Hydra051.Bridge40
open Paper39 Transfer37

variable {N : ℝ} {u : ℕ → ℂ}

/-- Multiply the test vector frequency by frequency, without extending the band. -/
def phase12 (u : ℕ → ℂ) (a : Vector12 N) : Vector12 N :=
  WithLp.toLp 2 (fun n => a n * u n.val)

theorem phase12_apply (u : ℕ → ℂ) (a : Vector12 N) (n : ↥(band12 N)) :
    phase12 u a n = a n * u n.val := rfl

theorem phase12_norm (hu : ∀ n ∈ band12 N, ‖u n‖ = 1) (a : Vector12 N) :
    ‖phase12 u a‖ = ‖a‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [phase12_apply, norm_mul, hu n.val n.property, mul_one]

/-- Only the entries on the actual band must be units of norm one. -/
def phase12Equiv (hu : ∀ n ∈ band12 N, ‖u n‖ = 1) : Vector12 N ≃ₗᵢ[ℂ] Vector12 N := by
  have nz (n : ↥(band12 N)) : u n.val ≠ 0 := by
    apply norm_ne_zero_iff.mp
    rw [hu n.val n.property]
    exact one_ne_zero
  exact {
    toFun := phase12 u
    invFun := phase12 (fun n => (u n)⁻¹)
    left_inv := by
      intro a
      refine PiLp.ext fun n => ?_
      change a n * u n.val * (u n.val)⁻¹ = a n
      rw [mul_assoc, mul_inv_cancel₀ (nz n), mul_one]
    right_inv := by
      intro a
      refine PiLp.ext fun n => ?_
      change a n * (u n.val)⁻¹ * u n.val = a n
      rw [mul_assoc, inv_mul_cancel₀ (nz n), mul_one]
    map_add' := fun a b => PiLp.ext fun n => add_mul (a n) (b n) (u n.val)
    map_smul' := fun c a => PiLp.ext fun n => mul_assoc c (a n) (u n.val)
    norm_map' := phase12_norm hu }

theorem phase12_isometry (hu : ∀ n ∈ band12 N, ‖u n‖ = 1) :
    Isometry (phase12 (N := N) u) := (phase12Equiv hu).isometry

/-- The inner sum is bilinear. Moving a multiplier to the test does not conjugate it. -/
theorem finiteForm_phase (u : ℕ → ℂ) {ι : Type} (S : Finset ι) (w : ι → ℝ)
    (x : ι → ℕ → ℂ) (a : Vector12 N) :
    finiteForm S w (fun i n => u n * x i n) a = finiteForm S w x (phase12 u a) := by
  simp only [finiteForm, phase12_apply, mul_assoc]

/-- A single inverse test works for every finite row family, even one chosen later. -/
theorem finiteForm_unphase (hu : ∀ n ∈ band12 N, ‖u n‖ = 1) (a : Vector12 N) :
    ∃ b : Vector12 N, ‖b‖ = ‖a‖ ∧ ∀ {ι : Type} (S : Finset ι) (w : ι → ℝ)
      (x : ι → ℕ → ℂ), finiteForm S w (fun i n => u n * x i n) b = finiteForm S w x a := by
  refine ⟨(phase12Equiv hu).symm a, (phase12Equiv hu).symm.norm_map a, ?_⟩
  intro ι S w x
  have cancel : phase12 u ((phase12Equiv hu).symm a) = a :=
    (phase12Equiv hu).apply_symm_apply a
  rw [finiteForm_phase, cancel]

/-- P9 at fixed `q, σ, T, N`, with `A = C * (T^2 + (q:ℝ)⁻¹*N^(1+d))`.
The two bounds keep the same witnesses, which may depend on the test vector. -/
theorem p9_phase_iff (q : ℕ) (σ : SL2R) (T A : ℝ) (hu : ∀ n ∈ band12 N, ‖u n‖ = 1) :
    (∀ a : Vector12 N, ∃ (F : Maa) (K : HolData) (hb : (table F K).BasisAt q),
      Expansion F σ ∧ Petersson (areaAt q) q K ∧
      let D := table F K
      let R := A * ‖a‖^2
      finiteForm (hc17 D T) (holWeight D) (fun i n => u n * holColumn F K σ i n) a ≤ R ∧
      finiteForm (mc17 hb.discrete T) (mW D) (fun i n => u n * D.rho i σ n) a ≤ R) ↔
    (∀ a : Vector12 N, ∃ (F : Maa) (K : HolData) (hb : (table F K).BasisAt q),
      Expansion F σ ∧ Petersson (areaAt q) q K ∧
      let D := table F K
      let R := A * ‖a‖^2
      finiteForm (hc17 D T) (holWeight D) (holColumn F K σ) a ≤ R ∧
      finiteForm (mc17 hb.discrete T) (mW D) (fun i n => D.rho i σ n) a ≤ R) := by
  constructor
  · intro h a
    obtain ⟨b, hn, undo⟩ := finiteForm_unphase hu a
    obtain ⟨F, K, hb, he, hk, hh, hm⟩ := h b
    rw [undo _ _ (holColumn F K σ), hn] at hh
    rw [undo _ _ (fun i n => (table F K).rho i σ n), hn] at hm
    exact ⟨F, K, hb, he, hk, hh, hm⟩
  · intro h a
    obtain ⟨F, K, hb, he, hk, hh, hm⟩ := h (phase12 u a)
    rw [phase12_norm hu] at hh hm
    refine ⟨F, K, hb, he, hk, ?_, ?_⟩
    · rw [finiteForm_phase u _ _ (holColumn F K σ)]
      exact hh
    · rw [finiteForm_phase u _ _ (fun i n => (table F K).rho i σ n)]
      exact hm

#print axioms phase12_norm
#print axioms phase12_isometry
#print axioms finiteForm_phase
#print axioms finiteForm_unphase
#print axioms p9_phase_iff
end GoldbachBelowTwo.Hydra051.Bridge40
