import C19Incident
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

namespace C19
variable {q : ℕ} [NeZero q]

omit [NeZero q] in
theorem pull_orbit (U : SL2R) (hu : Review205.Normal q U) :
    Review205.pull U '' Review205.orbit q U = Review205.orbit q 1 := by
  ext f
  constructor
  · rintro ⟨g, ⟨γ, hg, rfl⟩, rfl⟩
    refine ⟨U⁻¹ * γ * U, (hu γ).mpr hg, ?_⟩
    funext z
    simp [Review205.pull, mul_smul]
  · rintro ⟨γ,hg,rfl⟩
    let δ := U * γ * U⁻¹
    have h : U⁻¹ * δ * U = γ := by unfold δ; group
    have hd := (hu δ).mp (by rw [h]; exact hg)
    refine ⟨_, ⟨δ,hd,rfl⟩,?_⟩
    funext z
    simp [Review205.pull, δ, mul_smul]

theorem fricke_delta (i : IndexB q) :
    deltaInf (frickePerm q i) =
      if SameCusp q (chart i) (fricke q (NeZero.pos q)) then 1 else 0 := by
  let W := fricke q (NeZero.pos q)
  let U := sigmaOne q * Review205.shift (-1 / (q : ℝ))
  let T := Review205.shift 1
  have he : U = T * W := (charts (NeZero.pos q)).2.2.2
  have ht : InGamma0 q T :=
    (Geo208.BookSieve.chart_periods (NeZero.pos q) 1).1.mpr ⟨1, by simp⟩
  have hu : Review205.Normal q U :=
    (Review205.standard_chart (right_chart (NeZero.pos q))).2.2.1
  have ho : Review205.orbit q U = Review205.orbit q W := by
    ext f
    rw [he]
    constructor
    · rintro ⟨γ,hg,rfl⟩
      refine ⟨T⁻¹ * γ, inGamma0_mul (inGamma0_inv ht) hg,?_⟩
      simp [mul_assoc]
    · rintro ⟨γ,hg,rfl⟩
      refine ⟨T * γ, inGamma0_mul ht hg,?_⟩
      simp [mul_assoc]
  have hperm : Review205.orbit q (chart (frickePerm q i)) =
      Review205.pull U '' Review205.orbit q (chart i) :=
    congrArg Subtype.val (seed_frickePerm i)
  have hi : Function.Injective (Review205.pull U) := by
    intro f g h
    funext z
    simpa [Review205.pull] using congrFun h (U⁻¹ • z)
  have hh : SameCusp q (chart (frickePerm q i)) 1 ↔ SameCusp q (chart i) W := by
    rw [same_iff_orbit (chart_ok _).1 (isScalingMatrix_one q),
      same_iff_orbit (chart_ok _).1 (B7.scalingW (NeZero.pos q)), hperm,
      ← pull_orbit U hu, ho]
    exact (Set.image_injective.mpr hi).eq_iff
  unfold deltaInf
  exact if_congr hh rfl rfl

#print axioms fricke_delta

/-- At every regular parameter of the actual source both deltas are now
    literally the comparisons with the two observation cusps. -/
theorem incident_geometric (J : Article5.Incident q) (j : J.ι) (t : ℝ)
    (ht : ∀ z, AnalyticAt ℂ (J.E j z) (spectral t)) :
    ∃ r u : ℂ, ∀ (k : ℝ) (hk : 0 < k),
      (∫ x in (0:ℝ)..1, J.E j (upperLine k hk x) (spectral t)) =
        dc (1/2 + (t : ℂ)*Complex.I) (1/2 - (t : ℂ)*Complex.I)
          (if SameCusp q (J.σ j) 1 then 1 else 0) r k ∧
      (∫ x in (0:ℝ)..1, J.E j (fricke q (NeZero.pos q) • upperLine k hk x) (spectral t)) =
        dc (1/2 + (t : ℂ)*Complex.I) (1/2 - (t : ℂ)*Complex.I)
          (if SameCusp q (J.σ j) (fricke q (NeZero.pos q)) then 1 else 0) u k := by
  obtain ⟨e,h⟩ := incident_columns J
  have ho := (same_iff_orbit (J.hs j) (chart_ok (e j)).1).mp (h j).1
  have he : SameCusp q (J.σ j) (fricke q (NeZero.pos q)) ↔
      SameCusp q (chart (e j)) (fricke q (NeZero.pos q)) := by
    rw [same_iff_orbit (J.hs j) (B7.scalingW (NeZero.pos q)),
      same_iff_orbit (chart_ok (e j)).1 (B7.scalingW (NeZero.pos q)), ho]
  simpa only [fricke_delta,he] using (h j).2 t ht

#print axioms incident_geometric
end C19
