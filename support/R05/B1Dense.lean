import Page151
import B1Square
import T17Extend214
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2200000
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
namespace B1
open BesselPort214.Ord.T17Paper Audit235 T24Projection
open BesselPort214.Ord
variable {X Y t A : ℝ} {g : ℝ → ℝ} {b : Bool}

/-- Dense sampling on an open ray, including a nonconstant majorant. -/
theorem rat_le {u v : ℝ → ℝ} (hu : ContinuousAt u t) (hv : ContinuousAt v t)
    (ht : A < t) (h : ∀ r : ℚ, A < (r:ℝ) → u r ≤ v r) : u t ≤ v t := by
  by_contra! hn
  have hm : {s : ℝ | A < s ∧ v s < u s} ∈ 𝓝 t :=
    inter_mem (Ioi_mem_nhds ht) (hv.eventually_lt hu hn)
  obtain ⟨U,hs,ho,hm⟩ := mem_nhds_iff.mp hm
  obtain ⟨r,hr⟩ := Rat.denseRange_cast.exists_mem_open ho ⟨t,hm⟩
  exact (hs hr).2.not_ge (h r (hs hr).1)

theorem ext_eq (b : Bool) (f : ℝ → ℂ) (t : ℝ) :
    T17Paper.formula 0 b f t = T24Projection.row b (T17Paper.extend f) t := by
  rw [formula_zero]
  cases b <;> simp [T24Projection.row, BesselPort214.Ord.raw, extend_K, extend_J]

theorem scalar_ext (b : Bool) (g : ℝ → ℝ) (t : ℝ) :
    T24Projection.scalar b g t =
    (T24Projection.row b (T17Paper.extend (Complex.ofRealCLM ∘ g)) t).re := by
  rw [← ext_eq,printed_scalar,Complex.ofReal_re]

theorem cont_scalar (hx : 0 < X) (hg : RealTest X Y g) (b : Bool) (ht : 0 < t) :
    ContinuousAt (T24Projection.scalar b g) t := by
  rw [show T24Projection.scalar b g = fun s => (T24Projection.row b
    (T17Paper.extend (Complex.ofRealCLM ∘ g)) s).re from funext (scalar_ext b g)]
  have hf := of_test ((lift_test hg).extend24 hx)
  cases b
  · exact Complex.continuous_re.continuousAt.comp (hf.continuous_J hx ht.ne')
  · exact Complex.continuous_re.continuousAt.comp (hf.continuous_K hx).continuousAt

/-- The ratio in the third line is fixed before selecting X. -/
def TailQ (b : Bool) (S G H : ℝ) : Prop :=
  ∀ X : ℝ, 0 < X → ∀ g, RealTest X (X/S) g → ∀ r : ℚ, 0 < (r:ℝ) →
    G * max X 1 < (r:ℝ) → T24Projection.scalar b g r ≤
      H * (X/(X/S))^2 * T24Projection.D X r

theorem far_rat {S G H : ℝ} (p : TailQ b S G H) : Far b S G H := by
  intro X hx g hg t ht hgt
  have hc : ContinuousAt (fun s => H * (X/(X/S))^2 * T24Projection.D X s) t := by
    unfold T24Projection.D
    fun_prop (disch := positivity)
  apply rat_le (cont_scalar hx hg b ht) hc (max_lt ht hgt)
  exact fun r h => p X hx g hg r (max_lt_iff.mp h).1 (max_lt_iff.mp h).2

/-- Positive-axis tests suffice even in the reverse direction to R4. -/
theorem recover (h : LockTrace60.expectedT) : Topa24 := by
  obtain ⟨C,G,L,H,u⟩ := h
  refine ⟨⟨C,L,?_⟩,⟨C,L,?_⟩,⟨C,G,H,?_⟩,⟨C,G,H,?_⟩⟩
  all_goals
    intro X Y hx hy hxy f hf t ht
    rw [ext_eq]
    have hh := u X Y hx hy hxy _ (hf.extend24 hx) t ht
  · exact hh.1.1
  · exact hh.2.1
  · exact hh.1.2
  · exact hh.2.2
end B1
end GoldbachBelowTwo.Hydra051.Independent
