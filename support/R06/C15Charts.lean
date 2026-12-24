import C15Scaling
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 125000
noncomputable section
open scoped Classical ComplexConjugate ContDiff UpperHalfPlane MatrixGroups
open MeasureTheory Filter Topology Set
open GoldbachBelowTwo.V7Port.Spectral Review207.Budget.Fold.Journal
open Review207.Budget.Fold.Journal.Book Audit236 Z216.Fold.Print.T17
namespace GoldbachBelowTwo.Hydra051.Independent
open FoldPairs FoldPairs.EKBlock Review208 Review189 Review161
open Z216.Fold.Print (holo)
open Z216.Fold.Modes.Edge051 Review200.PrintedRaw Geo208.BookSieve
open GoldbachBelowTwo.Zhu
open GoldbachBelowTwo.Hydra051.Cut59 Shift56 Column51 Single49 Axis53 PairRead60 Gauge62 RealCut68
open FoldPairs.ReadLine FoldPairs.RaySum EKUnique

open Projective59 SeriesBridge LongBar66 T17Bridge74

open GoldbachBelowTwo.Hydra051
namespace R6

namespace C15

/-! # A single expansion per cusp suffices

Transport directly in integral frames so the change of horizontal origin has a
known sign. No compatibility of independently chosen Fourier coefficients is assumed.
-/

variable {q : ℕ} {f : ℍ → ℂ}

theorem invariant_real
    (hi : ∀ γ ∈ CongruenceSubgroup.Gamma0 q, ∀ z : ℍ, f (γ • z) = f z)
    {g : SL2R} (hg : InGamma0 q g) (z : ℍ) : f (g • z) = f z := by
  obtain ⟨M, hM, hd⟩ := hg
  have det : ent g 0 0 * ent g 1 1 - ent g 0 1 * ent g 1 0 = 1 := by
    simpa only [Matrix.det_fin_two, ent] using g.property
  rw [hM, hM, hM, hM] at det
  let δ : SL(2, ℤ) := ⟨M, by rw [Matrix.det_fin_two]; exact_mod_cast det⟩
  have hδ : δ ∈ CongruenceSubgroup.Gamma0 q := by
    rw [CongruenceSubgroup.Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact hd
  have eg : g = (δ : SL2R) := by
    ext a b
    exact hM a b
  rw [eg, StripMatrix57.cast_smul, hi δ hδ]

/-- A representative and a single integral shift work simultaneously for every point. -/
theorem translated_frame [NeZero q]
    (hi : ∀ γ ∈ CongruenceSubgroup.Gamma0 q, ∀ z : ℍ, f (γ • z) = f z)
    (γ : SL(2, ℤ)) :
    ∃ (i : IndexB q) (b : ℤ), ∀ (x y : ℝ) (hy : 0 < y),
      f (γ • hpt x y hy) = f ((frame i).mat • hpt (x + b) y hy) := by
  let u : Review200.PrintedRaw.Lift :=
    ⟨γ 0 0, γ 0 1, γ 1 0, γ 1 1, by simpa only [Matrix.det_fin_two] using γ.property⟩
  have eu : u.mat = (γ : SL2R) := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  obtain ⟨i, ⟨j, hj⟩, _⟩ := Projective59.unique (q := q) u
  let v := frame i
  let T := Review205.shift (j : ℝ)
  have hT : ent T 1 0 = 0 := rfl
  have h1 : InGamma0 1 T := by
    simpa using ((isScalingMatrix_one 1 T).mpr ⟨j, hT, rfl, Or.inl ⟨rfl, rfl⟩⟩).2
  have hg : InGamma0 q (u.mat * T * v.mat⁻¹) := by
    obtain ⟨M, hM, _⟩ := inGamma0_mul
      (inGamma0_mul (Projective59.integral u) h1) (inGamma0_inv (Projective59.integral v))
    have he := (hM 1 0).symm.trans (Projective59.entry u v T 1 j hT
      (by rw [Int.cast_one]; rfl) (by rw [Int.cast_one]; rfl) rfl)
    have hm := Int.cast_injective (α := ℝ) he
    simp only [mul_one] at hm
    exact ⟨M, hM, by rw [hm]; exact hj⟩
  refine ⟨i, -j, fun x y hy ↦ ?_⟩
  have hmove : T • hpt (x + ((-j : ℤ) : ℝ)) y hy = hpt x y hy := by
    have move : T • hpt (x + ((-j : ℤ) : ℝ)) y hy =
        hpt (x + ((-j : ℤ) : ℝ) + j) y hy :=
      Review208.line_shift hy (x + ((-j : ℤ) : ℝ)) j
    simpa only [Int.cast_neg, add_assoc, neg_add_cancel, add_zero] using move
  have h := invariant_real hi hg (v.mat • hpt (x + ((-j : ℤ) : ℝ)) y hy)
  rw [← mul_smul, inv_mul_cancel_right, mul_smul, hmove, eu, StripMatrix57.cast_smul] at h
  exact h

/-- Only one normalized Fourier expansion per arithmetic cusp label. -/
theorem cuspidal_of_charts
    (hi : ∀ γ ∈ CongruenceSubgroup.Gamma0 q, ∀ z : ℍ, f (γ • z) = f z)
    (hexp : ∀ i : IndexB q, ∀ y : ℝ, ∀ hy : 0 < y, ∃ c : ℤ → ℂ, c 0 = 0 ∧
        ∀ t : ℝ, HasSum (fun m : ℤ ↦ c m * eAdd ((m : ℝ) * t))
          (f (chart i • hpt t y hy))) :
    ∀ γ : SL(2, ℤ), ∀ y : ℝ, ∀ hy : 0 < y,
      (∫ x in (0 : ℝ)..(q : ℝ), f (γ • hpt x y hy)) = 0 := by
  rcases Nat.eq_zero_or_pos q with hq | hq
  · simp [hq]
  let : NeZero q := ⟨hq.ne'⟩
  apply cuspidal_of_hasSum
  intro γ
  obtain ⟨i, b, he⟩ := translated_frame hi γ
  let w := OrbitRead59.height i.1
  have hw : 0 < (w : ℤ) := (width_formula i).1
  have hd : w ∣ q := Int.natCast_dvd_natCast.mp
    (((width_formula i).2 q).mp (dvd_mul_left _ _))
  have hp : 0 < (w : ℝ) := by exact_mod_cast hw
  refine ⟨w, by exact_mod_cast hw, hd, fun y hy ↦ ?_⟩
  obtain ⟨c, h0, hs⟩ := hexp i (y / w) (div_pos hy hp)
  refine ⟨fun m ↦ c m * eAdd ((m : ℝ) * b / w), by simp [h0], fun x ↦ ?_⟩
  rw [he]
  have h := hs ((x + b) / w)
  rw [Projective59.chart, mul_smul, diag_unscale w hw (x + b) y hy] at h
  have phase (m : ℤ) : (m : ℝ) * ((x + b) / w) = m * (b : ℝ) / w + m * x / w := by ring
  simp only [phase, Kl.eAdd_add, ← mul_assoc] at h
  exact h

/-- Finite chart version of T17 §2.3 at positive eigenvalue. -/
theorem cuspidal_of_T17_charts {a : ℝ} (ha : 0 < a)
    (hi : ∀ γ ∈ CongruenceSubgroup.Gamma0 q, ∀ z : ℍ, f (γ • z) = f z)
    (hexp : ∀ i : IndexB q, ∃ (t : ℂ) (r : ℤ → ℂ), 1/4 + t ^ 2 = (a : ℂ) ∧
      B9.Fourier t r (fun z ↦ f (chart i • z))) :
    ∀ γ : SL(2, ℤ), ∀ y : ℝ, ∀ hy : 0 < y,
      (∫ x in (0 : ℝ)..(q : ℝ), f (γ • hpt x y hy)) = 0 := by
  apply cuspidal_of_charts hi
  intro i y hy
  obtain ⟨t, r, ht, hf⟩ := hexp i
  refine ⟨mode150 a r y, by simp [mode150], fun x ↦ ?_⟩
  simpa [hpt] using (B9.sym_of_fourier ht hf).sum ha (hpt x y hy)

#print axioms invariant_real
#print axioms translated_frame
#print axioms cuspidal_of_charts
#print axioms cuspidal_of_T17_charts
end C15
end R6
end GoldbachBelowTwo.Hydra051.Independent
