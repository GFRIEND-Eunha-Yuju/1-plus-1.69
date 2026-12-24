import Balance6
import Average6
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

variable {q : ℕ} {u v : ℍ → ℂ}

def FixedMass : Prop := ∀ r : ℝ, 0 < r → ∀ x y : ℍ, mass r x = mass r y

section
variable [Measure.IsOpenPosMeasure (volume : Measure ℍ)]

theorem limit_prod (fixed : FixedMass) (hq : 0 < q)
    (hu : Nice u) (hv : Nice v) (anchor : ℍ) :
    Tendsto (fun n : ℕ =>
      (∫ z, u z * act (bump (radius n)) v z ∂areaAt q) / (mass (radius n) anchor : ℂ))
      atTop (𝓝 (∫ z, u z * v z ∂areaAt q)) := by
  haveI : IsFiniteMeasure (areaAt q) := area_finite hq
  obtain ⟨A,hA⟩ := hu.bounded
  obtain ⟨B,hB⟩ := hv.bounded
  simp_rw [← integral_div]
  refine tendsto_integral_of_dominated_convergence (fun _ => A * B) ?_ (integrable_const _) ?_ ?_
  · intro n
    exact ((hu.cont.stronglyMeasurable.mul (measure_act (bump_profile (rpos n)) hv.cont)).div
      stronglyMeasurable_const).aestronglyMeasurable
  · intro n
    filter_upwards with z
    rw [fixed _ (rpos n) anchor z, mul_div_assoc, norm_mul]
    exact mul_le_mul (hA z) (av_norm (rpos n) z (v:=v) (fun w _ => hB w))
      (norm_nonneg _) ((norm_nonneg _).trans (hA z))
  · filter_upwards with z
    refine ((av_tendsto z hv.cont).const_mul (u z)).congr' (Eventually.of_forall ?_)
    intro n
    dsimp only
    rw [av,mul_div_assoc,fixed _ (rpos n) anchor z]

theorem orthogonal {a b : ℂ} (hab : b ≠ a) (hq : 0 < q)
    (fixed : FixedMass) (ex : Exchange q) (pr : ProdBound q)
    (hu : Nice u) (hv : Nice v) (iu : Invar q u) (iv : Invar q v)
    (eu : Transfers u a) (ev : Transfers v b) :
    (∫ z, u z * v z ∂areaAt q) = 0 := by
  have t := limit_prod fixed hq hu hv (hpt 0 1 one_pos)
  exact tendsto_nhds_unique t (tendsto_const_nhds.congr'
    (Eventually.of_forall (fun n => by
      dsimp only
      rw [dual_zero hab ex pr (bump_profile (rpos n)) hu hv iu iv eu ev,zero_div])))
end
#print axioms orthogonal
end R6
end GoldbachBelowTwo.Hydra051.Independent
