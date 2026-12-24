import JointFrames
import A11Sieve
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

open Projective59 SeriesBridge
open WitnessMove Paper39 Finset

namespace P39

/-- A fixed spectral parameter keeps the Whittaker factor common to all generators.
The same coefficients work at every point of the chart. -/
theorem expansion_of_mem_space {B : Book} {σ : SL2R} {x : ℝ} {f : ℍ → ℂ}
    (rows : ∀ i, MSeries B i σ) (hf : f ∈ B.Space x) :
    ∃ r : ℤ → ℂ, ∀ z : ℍ,
      HasSum (fun m : ℤ ↦ r m * maassWhittaker (spec x) m z) (f (σ • z)) := by
  unfold Book.Space at hf
  induction hf using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨i, rfl⟩ := hg
    have hi : B.ev i.val = x := i.property
    have h := rows i.val
    unfold Audit236.MSeries at h
    rw [hi] at h
    exact ⟨B.rho i.val σ, h⟩
  | zero =>
    refine ⟨fun _ ↦ 0, fun z ↦ ?_⟩
    simp only [zero_mul, Pi.zero_apply]
    exact hasSum_zero
  | add g h _ _ hg hh =>
    obtain ⟨r, hr⟩ := hg
    obtain ⟨s, hs⟩ := hh
    refine ⟨fun m ↦ r m + s m, fun z ↦ ?_⟩
    exact ((hr z).add (hs z)).congr_fun fun m ↦ add_mul _ _ _
  | smul c g _ hg =>
    obtain ⟨r, hr⟩ := hg
    refine ⟨fun m ↦ c * r m, fun z ↦ ?_⟩
    exact ((hr z).mul_left c).congr_fun fun m ↦ mul_assoc _ _ _

/-- Both DI charts follow from the same frame. Completeness is only needed
inside the eigenspace of the given cusp form. -/
theorem di15_of_frames (tr : Frames4) : DI15 := by
  intro q hq w σ chart _ x hx f hf
  obtain ⟨F, K, b, e₁, e₂, _⟩ := frame4 tr q hq
  have e : Audit236.Expansion F σ := by
    rcases chart with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact e₁
    · exact e₂
  exact expansion_of_mem_space (fun i ↦ e.read (b.pos i) K) (b.span x hx f hf)

/-- The sieve reduction no longer needs a separate DI expansion hypothesis. -/
theorem lemma39_of_frames (tr : Frames4) (sieve : Pascadi39) : Projection.Lemma39 :=
  toLemma39 (di15_of_frames tr) sieve

theorem bands_of_pascadi39 (tr : Frames4) (sieve : Pascadi39) : TwoBand62 :=
  bands4 tr (lemma39_of_frames tr sieve)

#print axioms expansion_of_mem_space
#print axioms di15_of_frames
#print axioms lemma39_of_frames
#print axioms bands_of_pascadi39

end P39
end GoldbachBelowTwo.Hydra051.Independent
