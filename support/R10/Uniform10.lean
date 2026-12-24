import Same9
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
namespace R10
open R9
open R7 R7.Published
open R6 R6.Sources R6.Page Article4 Article5 FullTest

namespace Journal
open BesselPort214.Ord.T17Paper

/-- Both signs, a single implicit constant and a single threshold in each comparison. -/
def Kernels : Prop :=
  ∃ M : ℝ, 1 ≤ M ∧ ∀ b : Bool, ∀ X Y : ℝ, 0 < X → 0 < Y → M*Y < X →
    ∀ f : ℝ → ℂ, BesselPort214.Ord.T17Paper.Test X Y f →
    ∀ t : ℝ, 0 < t →
      ‖formula 0 b f t‖ ≤ M * ((1 + |Real.log Y|) / (1 + Y)) ∧
      (M * max X 1 < t →
        ‖formula 0 b f t‖ ≤ M * (X/Y)^2 * (1/t^(5/2:ℝ) + X/t^3))

theorem kernels : Kernels ↔ Topa24 := by
  constructor
  · rintro ⟨M,_,p⟩
    have j (b : Bool) : Audit235.Printed2 b :=
      ⟨M,M,fun X Y x y g f h t a => (p b X Y x y g f h t a).1⟩
    have k (b : Bool) : Audit235.Printed3 b :=
      ⟨M,M,M,fun X Y x y g f h t a => (p b X Y x y g f h t a).2⟩
    exact ⟨j false,j true,k false,k true⟩
  · rintro ⟨j₀,j₁,k₀,k₁⟩
    have j : ∀ b : Bool, Audit235.Printed2 b := by rintro (_|_); exact j₀; exact j₁
    have k : ∀ b : Bool, Audit235.Printed3 b := by rintro (_|_); exact k₀; exact k₁
    unfold Audit235.Printed2 at j
    unfold Audit235.Printed3 at k
    choose A L h using j
    choose B G H p using k
    let cost (b : Bool) := max (max (A b) (L b)) (max (B b) (max (G b) (H b)))
    let M := max 1 (max (cost false) (cost true))
    have up (b : Bool) : cost b ≤ M := by cases b <;> simp [M]
    refine ⟨M, le_max_left _ _,?_⟩
    intro b X Y hx hy s f hf t ht
    have u := up b
    simp only [cost,max_le_iff] at u
    constructor
    · exact (h b X Y hx hy ((mul_le_mul_of_nonneg_right u.1.1 hy.le).trans_lt s)
        f hf t ht).trans (mul_le_mul_of_nonneg_right u.1.2 (by positivity))
    · intro ht'
      refine (p b X Y hx hy ((mul_le_mul_of_nonneg_right u.2.1 hy.le).trans_lt s)
        f hf t ht ((mul_le_mul_of_nonneg_right u.2.2.1 (by positivity)).trans_lt ht')).trans ?_
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right u.2.2.2 (by positivity))
        (by positivity)

#print axioms kernels
end Journal
end R10
end GoldbachBelowTwo.Hydra051.Independent
