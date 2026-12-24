import One6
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
namespace R7
open R6 R6.Sources R6.Page Article4 Article5 FullTest

namespace Geometry07
open scoped Matrix
#print SameCusp
#print fricke
#print Review101.idx
#print modulusSet
#print doubleCosetReps
#print kloostermanSum
#print eAdd
#print InGamma0

/-- The level-one Fricke change belongs to the modular group itself. -/
theorem wOne : InGamma0 1 (fricke 1 one_pos) := by
  refine ⟨!![0, -1; 1, 0], ?_, by simp⟩
  intro i j
  fin_cases i <;> fin_cases j <;> simp [fricke, ent]

/-- At level one, right multiplication by W permutes the entire group. -/
theorem rightOne (F : SL2R → Prop) :
    (∃ g : SL2R, InGamma0 1 g ∧ F ((1 : SL2R)⁻¹ * g * fricke 1 one_pos)) ↔
    (∃ g : SL2R, InGamma0 1 g ∧ F ((1 : SL2R)⁻¹ * g * 1)) := by
  simp only [inv_one, one_mul, mul_one]
  constructor
  · rintro ⟨g, hg, he⟩
    exact ⟨_, inGamma0_mul hg wOne, he⟩
  · rintro ⟨g, hg, he⟩
    refine ⟨_, inGamma0_mul hg (inGamma0_inv wOne), ?_⟩
    rwa [inv_mul_cancel_right]

theorem levelOne_moduli : modulusSet 1 1 (fricke 1 one_pos) = modulusSet 1 1 1 := by
  apply Set.ext
  intro γ
  exact and_congr Iff.rfl (rightOne (fun M ↦ ent M 1 0 = γ))

theorem levelOne_reps (γ : ℝ) :
    doubleCosetReps 1 1 (fricke 1 one_pos) γ = doubleCosetReps 1 1 1 γ := by
  apply Set.ext
  intro p
  refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl ?_)))
  exact rightOne (fun M ↦ ent M 1 0 = γ ∧ ent M 0 0 = p.1 ∧ ent M 1 1 = p.2)

/-- Includes both signs and equal frequencies, with no further contribution. -/
theorem levelOne_side (m n : ℤ) (f : ℝ → ℂ) :
    kloostermanSide 1 1 (fricke 1 one_pos) m n f = kloostermanSide 1 1 1 m n f := by
  unfold kloostermanSide
  rw [levelOne_moduli]
  simp only [kloostermanSum, levelOne_reps]

/-- The zero lower-left cell can occur exactly at level one. -/
theorem same_iff (q : ℕ) [NeZero q] :
    SameCusp q 1 (fricke q (NeZero.pos q)) ↔ q = 1 := by
  constructor
  · rintro ⟨g, ⟨M, hM, hd⟩, he⟩
    have hs : Real.sqrt (q : ℝ) ≠ 0 := (Real.sqrt_pos.mpr
      (Nat.cast_pos.mpr (NeZero.pos q))).ne'
    rw [inv_one, one_mul, lsEnt_mul, hM, hM] at he
    have hz : M 1 1 = 0 := by
      simpa [fricke, ent, hs] using he
    have hdet := Review200.PrintedRaw.det_one g
    simp only [hM, hz, Int.cast_zero, mul_zero, zero_sub] at hdet
    have hi : -(M 0 1 * M 1 0) = (1 : ℤ) := by exact_mod_cast hdet
    apply Nat.dvd_one.mp
    apply Int.ofNat_dvd.mp
    rw [Nat.cast_one, ← hi]
    exact dvd_neg.mpr (dvd_mul_of_dvd_right hd _)
  · rintro rfl
    exact (rightOne (fun M ↦ ent M 1 0 = 0)).mpr
      ⟨1, Review200.PrintedRaw.gamma_one 1, by simp [ent]⟩

/-- Locate the simultaneous cusp and frequency coincidence. This is a
criterion for coincidence only, independent of any spectral identity. -/
theorem coincidence (q : ℕ) [NeZero q] (b : Bool) {h n : ℕ} (hn : 0 < n) :
    SameCusp q 1 (fricke q (NeZero.pos q)) ∧ (h : ℤ) = Review101.idx b n ↔
      q = 1 ∧ b = false ∧ h = n := by
  rw [same_iff]
  cases b <;> simp [Review101.idx]
  omega

/-- Arbitrary, unreduced lifts are identical for both level-one charts. -/
theorem levelOne_admits (γ a d : ℝ) :
    B10.Admits 1 (fricke 1 one_pos) γ a d ↔ B10.Admits 1 1 γ a d := by
  simpa only [B10.Admits, inv_one, one_mul] using
    rightOne (fun M ↦ ent M 1 0 = γ ∧ ent M 0 0 = a ∧ ent M 1 1 = d)

theorem levelOne_system (γ : ℝ) (D : Finset ℝ) (A : ℝ → ℝ) :
    B10.DeltaSystem 1 (fricke 1 one_pos) γ D A ↔ B10.DeltaSystem 1 1 γ D A := by
  constructor
  · intro s
    exact ⟨fun d hd ↦ (levelOne_admits _ _ _).mp (s.valid d hd), s.unique,
      fun a d ha ↦ s.covers a d ((levelOne_admits _ _ _).mpr ha)⟩
  · intro s
    exact ⟨fun d hd ↦ (levelOne_admits _ _ _).mpr (s.valid d hd), s.unique,
      fun a d ha ↦ s.covers a d ((levelOne_admits _ _ _).mp ha)⟩

/-- Use any printed ∞,∞ residue system directly in the geometric side of One. -/
theorem levelOne_raw (b : Bool) (h n : ℕ) {f : ℝ → ℂ} (hf : FoldPairs.test f)
    {Ds : ℝ → Finset ℝ} {As : ℝ → ℝ → ℝ}
    (s : ∀ γ ∈ Geometry17.moduli 1 h n hf, B10.DeltaSystem 1 1 γ (Ds γ) (As γ)) :
    B10.rawSide 1 b h n hf Ds As =
      kloostermanSide 1 1 (fricke 1 one_pos) h (Review101.idx b n) f := by
  rw [Geometry17.finite_side 1 b h n hf]
  exact B10.rawW b h n hf (fun γ hγ ↦ (levelOne_system _ _ _).mpr (s γ hγ))

theorem levelOne_exists (h n : ℕ) {f : ℝ → ℂ} (hf : FoldPairs.test f) :
    ∃ (Ds : ℝ → Finset ℝ) (As : ℝ → ℝ → ℝ),
      ∀ γ ∈ Geometry17.moduli 1 h n hf, B10.DeltaSystem 1 1 γ (Ds γ) (As γ) := by
  obtain ⟨Ds, As, s⟩ := Article5.systems 1 h n hf
  exact ⟨Ds, As, fun γ hγ ↦ (levelOne_system _ _ _).mp (s γ hγ)⟩

#print kloostermanSide
#print GoldbachBelowTwo.Spectral.R1.poissonKl
#print GoldbachBelowTwo.Spectral.ePhase
#print FoldPairs.test
#print axioms same_iff
#print axioms coincidence
#print axioms levelOne_side
#print axioms levelOne_raw
#print axioms levelOne_exists
#print axioms Geometry17.finite_side
#print axioms Geometry17.fricke_kl
#print axioms B10.rawW
#print axioms B7.scalingW
end Geometry07
end R7
end GoldbachBelowTwo.Hydra051.Independent
