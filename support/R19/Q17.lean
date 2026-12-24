import Finish18
import Matrices18
import Local18
import Anchor17
import Printed17
import Final17
import Pinned16
import Disjoint15
import Article15
import Journal14
import Printed13
import I14
import H13
import H18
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
namespace R19
open R18
open R17
open R16
open R15
open R14
open R13
open R12
open R9 R10 R11
open R7 R7.Published
open R6 R6.Sources R6.Page Article4 Article5 FullTest

open GoldbachBelowTwo.External.Zhu.A10.CuspPair
open GoldbachBelowTwo.Spectral.R1
open Reverse64.Phase R8 R10.Journal R10.Kuz R11.Sampling R11.H10 R14.Fixed14
open Pairing ClassicalSeries Moves Papers

namespace Q17

open GoldbachBelowTwo DirichletCharacter

/-- Reflect a strip zero back to the original modulus, including imprimitive levels. -/
theorem reflect_at_level {n : ℕ} [NeZero n] (χ : DirichletCharacter ℂ n)
    {z : ℂ} (h₀ : 0 < z.re) (h₁ : z.re < 1) (hL : LFunction χ z = 0) :
    LFunction χ⁻¹ (1 - z) = 0 := by
  let : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have hz : z ≠ 1 := by rintro rfl; simp at h₁
  have hw : 1 - z ≠ 1 := by
    intro e
    have he := congrArg Complex.re e
    rw [Complex.sub_re, Complex.one_re] at he
    linarith
  have hp := (Audit217.zero_iff_primitive χ h₀ hz).mp hL
  have hr := Audit217.reflect_zero χ.primitiveCharacter χ.primitiveCharacter_isPrimitive h₀ h₁ hp
  have lift := LFunction_changeLevel χ.conductor_dvd_level χ.primitiveCharacter⁻¹ (.inr hw)
  rw [map_inv, changeLevel_primitiveCharacter, hr, zero_mul] at lift
  exact lift

/-- At each positive modulus the inverse character stays in the same family. -/
theorem level_iff_right_strip (n : ℕ) [NeZero n] :
    (∀ (χ : DirichletCharacter ℂ n) (z : ℂ),
      0 < z.re → z.re < 1 → LFunction χ z = 0 → z.re = 1 / 2) ↔
    (∀ (χ : DirichletCharacter ℂ n) (z : ℂ),
      1 / 2 < z.re → z.re < 1 → LFunction χ z ≠ 0) := by
  constructor
  · intro h χ z hr h₁ hL
    exact hr.ne' (h χ z (by linarith) h₁ hL)
  · intro h χ z h₀ h₁ hL
    apply le_antisymm
    · exact le_of_not_gt fun hr ↦ h χ z hr h₁ hL
    · apply le_of_not_gt
      intro hl
      have hr : 1 / 2 < (1 - z).re := by rw [Complex.sub_re, Complex.one_re]; linarith
      have ht : (1 - z).re < 1 := by rw [Complex.sub_re, Complex.one_re]; linarith
      exact h χ⁻¹ (1 - z) hr ht (reflect_at_level χ h₀ h₁ hL)

/-- No restriction on the conductor, parity, or imaginary part. -/
theorem grh_iff_right_strip : R7.GRH ↔
    ∀ (n : ℕ) [NeZero n] (χ : DirichletCharacter ℂ n) (z : ℂ),
      1 / 2 < z.re → z.re < 1 → LFunction χ z ≠ 0 :=
  ⟨fun h n _ ↦ (level_iff_right_strip n).mp (h n),
   fun h n _ ↦ (level_iff_right_strip n).mpr (h n)⟩

/-- Extend across Re = 1, omitting exactly the principal pole. -/
theorem grh_iff_half_plane : R7.GRH ↔
    ∀ (n : ℕ) [NeZero n] (χ : DirichletCharacter ℂ n) (z : ℂ),
      1 / 2 < z.re → (χ ≠ 1 ∨ z ≠ 1) → LFunction χ z ≠ 0 := by
  constructor
  · intro h n _ χ z hr hreg
    rcases lt_or_ge z.re 1 with h₁ | h₁
    · exact grh_iff_right_strip.mp h n χ z hr h₁
    · exact LFunction_ne_zero_of_one_le_re χ hreg h₁
  · intro h
    apply grh_iff_right_strip.mpr
    intro n _ χ z hr h₁
    exact h n χ z hr (.inr (by rintro rfl; simp at h₁))

/-- Bind the GRH input of Cut59.mixed23_b170 only after proving the direct equivalence. -/
theorem standard_iff_right_strip : Audit217.StandardGRH ↔
    ∀ (n : ℕ) [NeZero n] (χ : DirichletCharacter ℂ n) (z : ℂ),
      1 / 2 < z.re → z.re < 1 → LFunction χ z ≠ 0 :=
  (show Audit217.StandardGRH ↔ R7.GRH from R7.d14_grh_iff).trans grh_iff_right_strip

#print R7.GRH
#print Audit217.StandardGRH
#print Audit217.HalfPlaneGRH
#check R7.d14_grh_iff
#check Cut59.mixed23_b170
#check (show R7.GRH ↔ Audit217.HalfPlaneGRH from grh_iff_half_plane)
#check fun h : Audit217.HalfPlaneGRH ↦
  Cut59.mixed23_b170 (grh := R7.d14_grh_iff.mpr (grh_iff_half_plane.mpr h))
#check grh_iff_right_strip
#check grh_iff_half_plane
#check standard_iff_right_strip
#print axioms R7.d14_grh_iff
#print axioms reflect_at_level
#print axioms level_iff_right_strip
#print axioms grh_iff_right_strip
#print axioms grh_iff_half_plane
#print axioms standard_iff_right_strip

end Q17
end R19
end GoldbachBelowTwo.Hydra051.Independent
