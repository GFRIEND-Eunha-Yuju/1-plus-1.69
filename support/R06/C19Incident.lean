import C19Delta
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
open Article5
variable {q : ℕ} [NeZero q]
attribute [local instance] Incident.fin

/-- The incoming column on both charts, for any actual Value23 incident family,
    with a single geometric permutation and no hypotheses on the outgoing values. -/
theorem incident_columns (J : Incident q) :
    ∃ e : J.ι ≃ IndexB q, ∀ j, SameCusp q (J.σ j) (chart (e j)) ∧
    ∀ t : ℝ, (∀ z, AnalyticAt ℂ (J.E j z) (spectral t)) →
      ∃ r u : ℂ, ∀ (k : ℝ) (hk : 0 < k),
        (∫ x in (0:ℝ)..1, J.E j (upperLine k hk x) (spectral t)) =
          dc (1/2 + (t : ℂ)*Complex.I) (1/2 - (t : ℂ)*Complex.I)
            (if SameCusp q (J.σ j) 1 then 1 else 0) r k ∧
        (∫ x in (0:ℝ)..1, J.E j (fricke q (NeZero.pos q) • upperLine k hk x) (spectral t)) =
          dc (1/2 + (t : ℂ)*Complex.I) (1/2 - (t : ℂ)*Complex.I)
            (deltaInf (frickePerm q (e j))) u k := by
  obtain ⟨e,he,_⟩ := B20.trace_reindex J.hs J.hc J.hi
  refine ⟨e,fun j ↦ ⟨(he j).1, ?_⟩⟩
  intro t ht
  have ho := (same_iff_orbit (J.hs j) (chart_ok (e j)).1).mp (he j).1
  have hiff : SameCusp q (J.σ j) 1 ↔ SameCusp q (chart (e j)) 1 := by
    rw [same_iff_orbit (J.hs j) (isScalingMatrix_one q),
      same_iff_orbit (chart_ok (e j)).1 (isScalingMatrix_one q),ho]
  have extE : ContinuesCosets (seed (e j)) (J.E j) :=
    ⟨J.σ j, J.hs j, ho.symm, fun z ↦ ⟨(J.cont j z).1, fun s ↦
      ((J.cont j z).2 s).tsum_eq.symm⟩⟩
  have eq (z : ℍ) : J.E j z (spectral t) = Regular60.E (e j) z (spectral t) :=
    (extE.at_regular z (ht z)).symm.trans (Regular60.wave _ _ _)
  obtain ⟨r,hr⟩ := constant_all (e j) t
  obtain ⟨u,hu⟩ := constant_fricke (e j) t
  refine ⟨r,u,fun k hk ↦ ?_⟩
  simp only [eq, hiff]
  exact ⟨hr k hk,hu k hk⟩

#print axioms incident_columns
end C19
