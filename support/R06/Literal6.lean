import Incoming6
import Partial6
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

/-- Only the equality of p.151, weight zero, at the two normalized charts.
The geometry is the Kloosterman sum of the two cusps, with signed second
frequency. Both ordinary limits and integrability are inputs to this
implication, hence the formula makes no assertion of their existence. -/
def Equality : Prop :=
  ∀ (q : ℕ) [NeZero q] (S : Bare q) (H : HolData), B2.AreaHol q H →
  ∀ J : Incident q, UnitIncoming J →
  ∀ (b : Bool) (h n : ℕ), 0 < h → 0 < n →
  ∀ X : ℝ, 0 < X → ∀ f : ℝ → ℂ, FoldPairs.test f →
    tsupport f ⊆ Ioo X (8*X) → (∀ x, 0 ≤ (f x).re ∧ (f x).im = 0) →
    (∀ j, Integrable (wave J b h n f j)) →
    ∀ M L : ℂ,
      Tendsto (Ordered23.maassPrefix (Sources.wt S b h n f)) atTop (𝓝 M) →
      Tendsto (Hsum S H b h n f) atTop (𝓝 L) →
      kloostermanSide q 1 (fricke q (NeZero.pos q)) h (Review101.idx b n) f =
        M + continuous J b h n f + L

/-- The Maass bound at a single frequency supplies the basis. None of the
choices in this proof consume Equality. -/
theorem to_T17 (u : Topa24) (s : P39.Selected39) (m : Sources.Maass)
    (g : Audit217.StandardGRH) (k : Exceptional17) (p : Equality) : Sources.T17 := by
  intro q hq b h n hh hn X hx f hf hd hr
  obtain ⟨S⟩ := nonempty_of_maass m q
  obtain ⟨H,hol,_⟩ := holomorphic (q:=q)
  obtain ⟨J⟩ := hasIncident q
  obtain ⟨Ds,As,valid⟩ := systems q h n hf
  have hi := wave_integrable u g J b hh hn hf
  have he := p q S H hol J (unit J) b h n hh hn X hx f hf hd hr hi _ _
    (mlimit u s k S hol b hh hn hf) (hlimit s S hol b hh hn hf)
  refine ⟨S,H,J,Ds,As,hol,valid,?_⟩
  rw [Geometry17.finite_side q b h n hf,swap J b h n f hi] at he
  rw [B10.rawW b h n hf valid]
  exact he

/-- Reverse transport requires no choice from the Maass estimate. -/
theorem of_concrete (u : Topa24) (s : P39.Selected39) (g : Audit217.StandardGRH)
    (k : Exceptional17) (c : Concrete23) : Equality := by
  intro q hq S H hol J _ b h n hh hn X hx f hf hd hr hi M L hM hL
  obtain ⟨a,d⟩ := B7.canonical_IW (B2.hol_of_area hol)
  let D := (S.extend H hol _ _ a d).toSpectra
  obtain ⟨Ds,As,valid⟩ := systems q h n hf
  have he := value_of_paper u s g k ((paper_iff u s g k).mpr c)
    q D J b h n hh hn X hx f hf hd hr Ds As valid
  rw [B10.rawW b h n hf valid] at he
  rw [Geometry17.finite_side q b h n hf,swap J b h n f hi,
    tendsto_nhds_unique hM (mlimit u s k S hol b hh hn hf),
    tendsto_nhds_unique hL (hlimit s S hol b hh hn hf)]
  exact he

theorem equality_iff (u : Topa24) (s : P39.Selected39) (m : Sources.Maass)
    (g : Audit217.StandardGRH) (k : Exceptional17) : Equality ↔ Concrete23 :=
  ⟨fun p => (paper_iff u s g k).mp
    (mixed_to_kuznetsov (Sources.to_mixed (to_T17 u s m g k p))),
    of_concrete u s g k⟩

theorem bridge (u : Topa24) (v : Equality) (s : Sources.DI) (m : Sources.Maass)
    (g : Audit217.StandardGRH) (k : Sources.Gap) : Sources.T17 := by
  have sel := B2.selected_of_printed (Sources.to_sieve s)
  exact to_T17 u sel m g (B6.exceptional17_of_gap sel
    (B6.laplacian_iff_gap.mp (Sources.gap_from_rows m k))) v

theorem literal_b170 (u : Topa24) (v : Equality) (s : Sources.DI) (r : Sources.Point)
    (m : Sources.Maass) (h : Sources.Hol) (g : Audit217.StandardGRH) (k : Sources.Gap) :
    ∃ T : ℕ, ∀ N : ℕ, Even N → T ≤ N → LiLiu b170 N :=
  Sources.route_b170 u (bridge u v s m g k) s r m h g k

theorem literal_strict (u : Topa24) (v : Equality) (s : Sources.DI) (r : Sources.Point)
    (m : Sources.Maass) (h : Sources.Hol) (g : Audit217.StandardGRH) (k : Sources.Gap) :
    StrictPair.pairs :=
  Sources.route_strict u (bridge u v s m g k) s r m h g k

#print axioms to_T17
#print axioms of_concrete
#print axioms equality_iff
#print axioms literal_b170
#print axioms literal_strict
end Page
end R6
end GoldbachBelowTwo.Hydra051.Independent
