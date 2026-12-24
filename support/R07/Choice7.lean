import Spectrum7
import One6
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
namespace R7
open R6 R6.Sources R6.Page Article4 Article5 FullTest

variable {q : ℕ} [NeZero q]

/-- All three spectra for one fixed level, independently of test function,
frequency, sign, and height. The Maass rows have the conventional spectral
branch. The continuous part uses actual cusp representatives. -/
structure Level (q : ℕ) [NeZero q] where
  S : Bare q
  branch : S.t = spec ∘ S.F.ev
  spatial : ∀ σ, IsScalingMatrix q σ → ∀ i,
    B9.Fourier (S.t i) (S.F.rhoW i σ) (fun w => S.F.form i (σ • w))
  H : HolData
  area : B2.AreaHol q H
  holI : B7.Ordered H 1 (P39.slashCoeff H 1)
  holW : B7.Ordered H (fricke q (NeZero.pos q)) (P39.slashCoeff H (fricke q (NeZero.pos q)))
  J : Incident q
  unit : UnitIncoming J

theorem at_level (D : ListData q) : ∃ A : Level q, A.S.F.ev = D.ev ∧ A.S.F.form = D.form := by
  obtain ⟨S,e,h,t,f⟩ := D.realize
  obtain ⟨H,hp,i,w⟩ := holomorphic (q:=q)
  obtain ⟨J⟩ := hasIncident q
  exact ⟨⟨S,by rw [t,e],f,H,hp,i,w,J,Page.unit J⟩,e,h⟩

theorem levels (s : Large) (q : ℕ) [NeZero q] : Nonempty (Level q) := by
  obtain ⟨D⟩ := list_at s q (NeZero.pos q)
  obtain ⟨A,_⟩ := at_level D
  exact ⟨A⟩

/-- A choice for each level that cannot depend on the test. -/
def fixed (s : Large) (q : ℕ) [NeZero q] : Level q := Classical.choice (levels s q)

theorem Level.common (A : Level q) :
    ∃ e : A.J.ι ≃ IndexB q, ∀ j, ∀ᵐ t : ℝ, ∀ k : ℤ, k ≠ 0 →
      A.J.X t j k = infinityW q t (e j) k ∧
      A.J.Y t j k = frickeRows (infinityW q) t (e j) k :=
  A.J.matching

/-- The sole point of contact with Theorem 2.3. The only output required
from the identity is the equality of three already defined scalar values.
This proposition contains no spectral existence assumption. -/
def Value : Prop :=
  ∀ (q : ℕ) [NeZero q] (A : Level q) (b : Bool) (h n : ℕ), 0 < h → 0 < n →
  ∀ X : ℝ, 0 < X → ∀ f : ℝ → ℂ, FoldPairs.test f →
    tsupport f ⊆ Ioo X (8*X) → (∀ x, 0 ≤ (f x).re ∧ (f x).im = 0) →
    (∀ j, Integrable (Page.wave A.J b h n f j)) →
    ∀ M L : ℂ,
      Tendsto (Ordered23.maassPrefix (Sources.wt A.S b h n f)) atTop (𝓝 M) →
      Tendsto (Hsum A.S A.H b h n f) atTop (𝓝 L) →
      kloostermanSide q 1 (fricke q (NeZero.pos q)) h (Review101.idx b n) f =
        M + Page.continuous A.J b h n f + L

theorem one (s : Large) (p : Value) : Page.One := by
  intro q hq b h n hh hn X hx f hf hd hr
  let A := fixed s q
  exact ⟨A.S,A.H,A.J,A.area,fun _ => p q A b h n hh hn X hx f hf hd hr⟩

theorem from_equality (e : Page.Equality) : Value := by
  intro q hq A
  exact e q A.S A.H A.area A.J A.unit

theorem selected (s : Large) : P39.Selected39 :=
  B2.selected_of_printed (Sources.to_sieve (large_di s))

/-- Equivalence without the BHM Maass inequality, the holomorphic
inequality, or Lemma 2.7, in both directions. -/
theorem value_iff_concrete (u : Topa24) (s : Large)
    (g : Audit217.StandardGRH) (k : Exceptional17) : Value ↔ Concrete23 := by
  have t := selected s
  refine ⟨fun p => (paper_iff u t g k).mp
    (mixed_to_kuznetsov (Sources.to_mixed (one_to_source u t g k (one s p)))),?_⟩
  exact fun c => from_equality (of_concrete u t g k c)

theorem value_iff_one (u : Topa24) (s : Large)
    (g : Audit217.StandardGRH) (k : Exceptional17) : Value ↔ Page.One :=
  ⟨one s,fun p => from_equality (one_to_all u (selected s) g k p)⟩

#print axioms levels
#print axioms Level.common
#print axioms value_iff_concrete
#print axioms value_iff_one
end R7
end GoldbachBelowTwo.Hydra051.Independent
