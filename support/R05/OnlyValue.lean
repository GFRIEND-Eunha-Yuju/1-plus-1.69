import Journal151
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

variable {q : ℕ} [NeZero q]


namespace Article5
open Article4

/-- All witnesses other than the equality, at once. There is no use of a
Kuznetsov-type assertion, a pointwise estimate, or GRH here. -/
theorem witnesses (s : B2.Printed39) (q : ℕ) [NeZero q] :
    ∃ (_S : Spectra q) (_J : Incident q),
      ∀ (h n : ℕ) (f : ℝ → ℂ) (hf : FoldPairs.test f),
      ∃ (Ds : ℝ → Finset ℝ) (As : ℝ → ℝ → ℝ),
        ∀ γ ∈ Geometry17.moduli q h n hf,
          B10.DeltaSystem q (fricke q (NeZero.pos q)) γ (Ds γ) (As γ) := by
  obtain ⟨J⟩ := hasIncident q
  exact ⟨actualSpectra (pick (B2.selected_of_printed s) q),J,fun h n _ hf => systems q h n hf⟩

/-- The value equation itself, with every object already supplied. No
existence, positivity of spectral density, or summability conclusion. -/
def Value23 : Prop :=
  ∀ (q : ℕ) [NeZero q] (S : Spectra q) (J : Incident q)
    (b : Bool) (h n : ℕ), 0 < h → 0 < n →
    ∀ X : ℝ, 0 < X → ∀ f : ℝ → ℂ, ∀ hf : FoldPairs.test f,
      tsupport f ⊆ Ioo X (8*X) → (∀ x, 0 ≤ (f x).re ∧ (f x).im = 0) →
      ∀ (Ds : ℝ → Finset ℝ) (As : ℝ → ℝ → ℝ),
      (∀ γ ∈ Geometry17.moduli q h n hf,
        B10.DeltaSystem q (fricke q (NeZero.pos q)) γ (Ds γ) (As γ)) →
      B10.rawSide q b h n hf Ds As = (∑' i, S.maass b h n f i) +
        J.axis b h n f + (if b then 0 else ∑' k, B7.qBlock S.A S.B h n f k)

theorem paper_of_value (s : B2.Printed39) (v : Value23) : Kuznetsov23 := by
  intro q hq b h n hh hn X hx f hf hw hr
  obtain ⟨S,J,L⟩ := witnesses s q
  obtain ⟨Ds,As,a⟩ := L h n f hf
  exact ⟨S,J,Ds,As,a,v q S J b h n hh hn X hx f hf hw hr Ds As a⟩

/-- One choice of spectral bases per test suffices for the universal
version. The simultaneous choice needed above costs no extra identity. -/
theorem value_of_paper (u : Topa24) (s : P39.Selected39)
    (g : Audit217.StandardGRH) (k : Exceptional17) (p : Kuznetsov23) : Value23 := by
  have z := scalar u (trace_of_paper p) s g k
  intro q hq S J b h n hh hn X _ f hf _ _ Ds As a
  rw [B10.rawW b h n hf a,S.maass_eq b h n hf,
    J.axis_eq b hh hn f,(actualWaves q).axis_eq u g b hh hn hf,S.hol_eq b hh hn f]
  exact (z q b h n hh hn f hf).trans (main_eq u s g k (pick s q) S.frame b hh hn hf)

theorem value_iff (u : Topa24) (s : B2.Printed39)
    (g : Audit217.StandardGRH) (k : Exceptional17) : Value23 ↔ Concrete23 := by
  have t := B2.selected_of_printed s
  exact (Iff.intro (paper_of_value s) (value_of_paper u t g k)).trans (paper_iff u t g k)

theorem numerical_mixed (u : B1.HighEnergy) (v : Value23) (s : B2.Printed39)
    (g : Audit217.StandardGRH) (k : Floor17) : Concrete23 :=
  mixed u (trace_of_paper (paper_of_value s v))
    (sieve_of_paper (P39.all_bases (B2.selected_of_printed s))) g k

theorem value_b170 (u : B1.HighEnergy) (v : Value23) (s : B2.Printed39)
    (r : Point27) (m : Maass215) (h : Hol215)
    (g : Audit217.StandardGRH) (k : Floor17) :
    ∃ T : ℕ, ∀ N : ℕ, Even N → T ≤ N → LiLiu b170 N :=
  single_b170 u (trace_of_paper (paper_of_value s v))
    (sieve_of_paper (P39.all_bases (B2.selected_of_printed s))) r m h g k

theorem value_strict (u : B1.HighEnergy) (v : Value23) (s : B2.Printed39)
    (r : Point27) (m : Maass215) (h : Hol215)
    (g : Audit217.StandardGRH) (k : Floor17) :
    StrictPair.pairs :=
  single_strict u (trace_of_paper (paper_of_value s v))
    (sieve_of_paper (P39.all_bases (B2.selected_of_printed s))) r m h g k

#print axioms witnesses
#print axioms paper_of_value
#print axioms value_of_paper
#print axioms value_iff
#print axioms numerical_mixed
#print axioms value_b170
#print axioms value_strict
end Article5
end GoldbachBelowTwo.Hydra051.Independent
