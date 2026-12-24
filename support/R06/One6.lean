import Literal6
import Route6
import C19Right
import C20Bridge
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

namespace Page
open Article4 Article5 FullTest Sources
variable {q : ℕ} [NeZero q]
attribute [local instance] Incident.fin

/-- Only one realization for each test. Neither an assertion for arbitrary
bases nor any project-specific identity involving raw lifts is required.
Ordinary partial sums and integrals are as on page 151. -/
def One : Prop :=
  ∀ (q : ℕ) [NeZero q] (b : Bool) (h n : ℕ), 0 < h → 0 < n →
    ∀ X : ℝ, 0 < X → ∀ f : ℝ → ℂ, FoldPairs.test f →
    tsupport f ⊆ Ioo X (8*X) → (∀ x, 0 ≤ (f x).re ∧ (f x).im = 0) →
    ∃ (S : Bare q) (H : HolData) (J : Incident q), B2.AreaHol q H ∧
    (UnitIncoming J → (∀ j, Integrable (wave J b h n f j)) →
    ∀ M L : ℂ,
      Tendsto (Ordered23.maassPrefix (Sources.wt S b h n f)) atTop (𝓝 M) →
      Tendsto (Hsum S H b h n f) atTop (𝓝 L) →
      kloostermanSide q 1 (fricke q (NeZero.pos q)) h (Review101.idx b n) f =
        M + continuous J b h n f + L)

theorem one_to_source (u : Topa24) (s : P39.Selected39)
    (g : Audit217.StandardGRH) (k : Exceptional17) (p : One) : Sources.T17 := by
  intro q hq b h n hh hn X hx f hf hd hr
  obtain ⟨S,H,J,hol,v⟩ := p q b h n hh hn X hx f hf hd hr
  obtain ⟨Ds,As,valid⟩ := systems q h n hf
  have hi := wave_integrable u g J b hh hn hf
  have he := v (unit J) hi _ _ (mlimit u s k S hol b hh hn hf) (hlimit s S hol b hh hn hf)
  refine ⟨S,H,J,Ds,As,hol,valid,?_⟩
  rw [Geometry17.finite_side q b h n hf,swap J b h n f hi] at he
  rw [B10.rawW b h n hf valid]
  exact he

/-- Universal change of basis follows from one equality per test.
It does not use the pointwise or either BHM estimate. -/
theorem one_to_all (u : Topa24) (s : P39.Selected39)
    (g : Audit217.StandardGRH) (k : Exceptional17) (p : One) : Equality :=
  of_concrete u s g k ((paper_iff u s g k).mp
    (mixed_to_kuznetsov (Sources.to_mixed (one_to_source u s g k p))))

theorem all_to_one (m : Sources.Maass) (p : Equality) : One := by
  intro q hq b h n hh hn X hx f hf hd hr
  obtain ⟨S⟩ := nonempty_of_maass m q
  obtain ⟨H,hol,_⟩ := holomorphic (q:=q)
  obtain ⟨J⟩ := hasIncident q
  exact ⟨S,H,J,hol,fun unitJ => p q S H hol J unitJ b h n hh hn X hx f hf hd hr⟩

theorem one_iff (u : Topa24) (s : P39.Selected39) (m : Sources.Maass)
    (g : Audit217.StandardGRH) (k : Exceptional17) : One ↔ Concrete23 :=
  (Iff.intro (one_to_all u s g k) (all_to_one m)).trans (equality_iff u s m g k)

theorem upgrade (u : Topa24) (v : One) (s : Sources.DI) (m : Sources.Maass)
    (g : Audit217.StandardGRH) (k : Sources.Gap) : Equality := by
  have sel := B2.selected_of_printed (Sources.to_sieve s)
  exact one_to_all u sel g (B6.exceptional17_of_gap sel
    (B6.laplacian_iff_gap.mp (Sources.gap_from_rows m k))) v

/-- These roots use the direct construction, without changing back to the
universal formulation or passing through a converse. -/
theorem assemble (u : Topa24) (v : One) (s : Sources.DI) (m : Sources.Maass)
    (g : Audit217.StandardGRH) (k : Sources.Gap) : Sources.T17 := by
  have sel := B2.selected_of_printed (Sources.to_sieve s)
  exact one_to_source u sel g (B6.exceptional17_of_gap sel
    (B6.laplacian_iff_gap.mp (Sources.gap_from_rows m k))) v

theorem one_b170 (u : Topa24) (v : One) (s : Sources.DI) (r : Sources.Point)
    (m : Sources.Maass) (h : Sources.Hol) (g : Audit217.StandardGRH) (k : Sources.Gap) :
    ∃ T : ℕ, ∀ N : ℕ, Even N → T ≤ N → LiLiu b170 N :=
  Sources.route_b170 u (assemble u v s m g k) s r m h g k

theorem one_strict (u : Topa24) (v : One) (s : Sources.DI) (r : Sources.Point)
    (m : Sources.Maass) (h : Sources.Hol) (g : Audit217.StandardGRH) (k : Sources.Gap) :
    StrictPair.pairs :=
  Sources.route_strict u (assemble u v s m g k) s r m h g k

#print axioms one_to_source
#print axioms one_to_all
#print axioms one_iff
#print axioms one_b170
#print axioms one_strict
end Page
end R6
end GoldbachBelowTwo.Hydra051.Independent
