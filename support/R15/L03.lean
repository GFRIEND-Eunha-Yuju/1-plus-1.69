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
namespace R15
open R14
open R13
open R12
open R9 R10 R11
open R7 R7.Published
open R6 R6.Sources R6.Page Article4 Article5 FullTest

namespace L03
open scoped ModularForm
open UpperHalfPlane (petersson)
open H11

variable {q : ℕ} {w : ℕ} {f g : ℍ → ℂ}

private theorem petersson_invar (hf : IsHoloCuspForm q w f) (hg : IsHoloCuspForm q w g) :
    R6.Invar q (petersson w f g) := by
  intro γ hγ z
  have fixed (u : ℍ → ℂ) (hu : IsHoloCuspForm q w u) :
      (u ∣[(w : ℤ)] (γ : GL (Fin 2) ℝ)) = u := by
    obtain ⟨U, rfl⟩ := hu
    exact U.slash_action_eq' _ ⟨γ, hγ, rfl⟩
  rw [← UpperHalfPlane.petersson_slash_SL, ModularForm.SL_slash, ModularForm.SL_slash,
    fixed f hf, fixed g hg]

variable [NeZero q] {H : HolData}

/-- Simultaneous Fricke translation preserves the Petersson product of cusp forms. -/
theorem holInner_fricke (hf : IsHoloCuspForm q w f) (hg : IsHoloCuspForm q w g) :
    holInner (areaAt q) w (slashH (fricke q (NeZero.pos q)) w f)
      (slashH (fricke q (NeZero.pos q)) w g) = holInner (areaAt q) w f g := by
  have hi : Integrable (petersson w f g) (areaAt q) := by
    simpa only [map_one, SlashAction.slash_one] using I22.mixed_int (NeZero.pos q) hf hg 1 1
  unfold holInner
  rw [← R12.Hol.atW, ← R12.Hol.atW]
  refine Eq.trans ?_ (I06.integral_fricke (NeZero.pos q) (petersson_invar hf hg) hi)
  exact integral_congr_ae (Eventually.of_forall fun z ↦
    I22.petersson_slash (fricke q (NeZero.pos q)) w f g z)

/-- The Fricke translates are orthonormal in the conjugate-first convention of holInner. -/
theorem fricke_gram (a : B2.AreaHol q H) (k : Weights false) (i j : Ix H k) :
    holInner (areaAt q) k.val (slashH (fricke q (NeZero.pos q)) k.val (H.form k.val i))
      (slashH (fricke q (NeZero.pos q)) k.val (H.form k.val j)) =
        if i = j then 1 else 0 :=
  (holInner_fricke ((a k).1 i) ((a k).1 j)).trans (I23.gram a k i j)

/-- The same Gram identity in the printed slot order of B2.AreaHol. -/
theorem integral_fricke_gram (a : B2.AreaHol q H) (k : Weights false) (i j : Ix H k) :
    (∫ z, slashH (fricke q (NeZero.pos q)) k.val (H.form k.val i) z *
      conj (slashH (fricke q (NeZero.pos q)) k.val (H.form k.val j) z) *
      (z.im : ℂ) ^ k.val ∂areaAt q) = if i = j then 1 else 0 := by
  simpa only [holInner, petersson, zpow_natCast, mul_comm, eq_comm] using fricke_gram a k j i

theorem level_fricke_gram (C : R7.Level q) (k : Weights false) (i j : Ix C.H k) :
    (∫ z, slashH (fricke q (NeZero.pos q)) k.val (C.H.form k.val i) z *
      conj (slashH (fricke q (NeZero.pos q)) k.val (C.H.form k.val j) z) *
      (z.im : ℂ) ^ k.val ∂areaAt q) = if i = j then 1 else 0 :=
  integral_fricke_gram C.area k i j

#print axioms holInner_fricke
#print axioms fricke_gram
#print axioms integral_fricke_gram
#print axioms level_fricke_gram
end L03
end R15
end GoldbachBelowTwo.Hydra051.Independent
