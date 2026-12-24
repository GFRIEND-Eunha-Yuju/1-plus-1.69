import PublishedR40
import PublishedR39
import PublishedR38
import PublishedR37
import PublishedR36
import LimitR36
import GroundR35
import GroundR34
import SplitR33
import SourcesR32
import Z30U24
import FinalR30
import FinalR29
import FinalR28
import UnitGateR27
import GreenFrontR26
import FrontR25
import Front23
import Finish22
import Push21
import Finish20
import R26
import R22
import Joint20
import Opposite20
import Positive20
import OrbitSum19
import Common19
import Read19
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
namespace R41
open R40
open R39
open R38
open R37
open R36
open R35
open R34
open R33
open R32 R31
open R30
open R29
open R28
open R27
open R26
open R25
open R24
open R23
open R22
open R21
open R20
open R19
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
namespace Lemma14
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x

variable {q : ℕ} {σ τ γ g : SL2R}

/-- A unit translation in the second chart gives an integral translation in the first. -/
theorem width_lower (hs : IsScalingMatrix q σ) (ht : IsScalingMatrix q τ)
    (hγ : InGamma0 q γ) (he : g = σ⁻¹ * γ * τ) (hc : ent g 1 0 = 0)
    (ha : ent g 0 0 ≠ 0) : 1 ≤ ent g 0 0 ^ 2 := by
  let T := Review205.shift 1
  have t00 : ent T 0 0 = 1 := rfl
  have t01 : ent T 0 1 = 1 := rfl
  have t10 : ent T 1 0 = 0 := rfl
  have t11 : ent T 1 1 = 1 := rfl
  have hT := ((ht T).mpr ⟨(1 : ℤ), t10, by rw [Int.cast_one, t01], Or.inl ⟨t00, t11⟩⟩).2
  have hmem : InGamma0 q (σ * (g * T * g⁻¹) * σ⁻¹) := by
    rw [show σ * (g * T * g⁻¹) * σ⁻¹ = γ * (τ * T * τ⁻¹) * γ⁻¹ by rw [he]; group]
    exact inGamma0_mul (inGamma0_mul hγ hT) (inGamma0_inv hγ)
  have hc' := Projective59.triangle (Projective59.triangle hc t10) (Projective59.reverse hc)
  obtain ⟨n, _, hn, _⟩ := (hs _).mp ⟨hc', hmem⟩
  have hsq : ent g 0 0 ^ 2 = (n : ℝ) := by
    rw [← hn]
    simp only [lsEnt_mul, (lsEnt_inv g).2.1, (lsEnt_inv g).2.2.2, t00, t01, t10, t11]
    ring
  have hnpos : 0 < (n : ℝ) := hsq ▸ sq_pos_of_ne_zero ha
  have hn' : (0 : ℤ) < n := by exact_mod_cast hnpos
  rw [hsq]
  exact_mod_cast (show (1 : ℤ) ≤ n by omega)

/-- The transition between two width-one scalings has diagonal entries of equal sign. -/
theorem normalized_diag (hs : IsScalingMatrix q σ) (ht : IsScalingMatrix q τ)
    (hγ : InGamma0 q γ) (he : g = σ⁻¹ * γ * τ) (hc : ent g 1 0 = 0) :
    (ent g 0 0 = 1 ∧ ent g 1 1 = 1) ∨ (ent g 0 0 = -1 ∧ ent g 1 1 = -1) := by
  have hdet : ent g 0 0 * ent g 1 1 = 1 := by
    have h := lsEnt_mul g g⁻¹ 0 0
    rw [mul_inv_cancel, (lsEnt_inv g).1, (lsEnt_inv g).2.2.1, hc, neg_zero, mul_zero,
      add_zero] at h
    exact h.symm
  have ha := left_ne_zero_of_mul_eq_one hdet
  have hd := right_ne_zero_of_mul_eq_one hdet
  have hl := width_lower hs ht hγ he hc ha
  have he' : g⁻¹ = τ⁻¹ * γ⁻¹ * σ := by rw [he]; group
  have hr := width_lower ht hs (inGamma0_inv hγ) he' (Projective59.reverse hc)
    (by rw [(lsEnt_inv g).1]; exact hd)
  rw [(lsEnt_inv g).1] at hr
  have hu : ent g 0 0 ^ 2 ≤ 1 := by
    have h := le_mul_of_one_le_right (sq_nonneg (ent g 0 0)) hr
    rwa [← mul_pow, hdet, one_pow] at h
  rcases sq_eq_one_iff.mp (le_antisymm hu hl) with h | h
  · exact Or.inl ⟨h, by simpa [h] using hdet⟩
  · exact Or.inr ⟨h, by rw [h, neg_one_mul] at hdet; exact neg_eq_iff_eq_neg.mp hdet⟩

/-- The same real shift works at every height and for both signs of the matrix. -/
theorem shift {q : ℕ} [NeZero q] {σ τ : SL2R} (hs : IsScalingMatrix q σ)
    (ht : IsScalingMatrix q τ) (h : SameCusp q σ τ) {G : ℍ → ℂ}
    (hi : Space23.invariant q G) :
    ∃ a : ℝ, ∀ (x y : ℝ) (hy : 0 < y), G (τ • hpt x y hy) = G (σ • hpt (x + a) y hy) := by
  obtain ⟨γ, hγ, hc⟩ := h
  let g := σ⁻¹ * γ * τ
  change ent g 1 0 = 0 at hc
  have hdiag := normalized_diag hs ht hγ (g := g) rfl hc
  let a := ent g 0 1 * ent g 1 1
  refine ⟨a, fun x y hy ↦ ?_⟩
  have hact : g • hpt x y hy = hpt (x + a) y hy := by
    apply UpperHalfPlane.ext
    rw [UpperHalfPlane.coe_specialLinearGroup_apply]
    change ((ent g 0 0 : ℂ) * (↑x + ↑y * Complex.I) + ↑(ent g 0 1)) /
      ((ent g 1 0 : ℂ) * (↑x + ↑y * Complex.I) + ↑(ent g 1 1)) =
      ↑(x + a) + ↑y * Complex.I
    rcases hdiag with ⟨ha, hd⟩ | ⟨ha, hd⟩ <;> simp [a, ha, hc, hd] <;> ring
  rw [← hi γ hγ (τ • hpt x y hy), ← mul_smul,
    show γ * τ = σ * g by unfold g; group, mul_smul, hact]

#print axioms width_lower
#print axioms normalized_diag
#print axioms shift

end Lemma14
end R41
end GoldbachBelowTwo.Hydra051.Independent
