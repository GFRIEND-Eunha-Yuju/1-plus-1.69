import Journal7
import Match14
import D17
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

/-- Explicit numerical endpoint in the original LiLiu convention. -/
theorem journal_1697 (u : Topa24) (v : Page.One) (s : DI82) (r : Sources.Point)
    (m : Sources.Maass) (h : Sources.Hol) (g : GRH) (k : First) :
    ∃ T : ℕ, ∀ N : ℕ, Even N → T ≤ N → LiLiu ((1.69719243072854 : ℝ)-1) N :=
  d14_pairs_iff.mp (journal_strict u v s r m h g k)

/-- A single set of rows, cusp representatives and eigenvalue branches
per level. Both signs, all shifts, and all compactly supported tests in
the stated class. All limits here are conclusions. -/
theorem fixed_mixed (u : Topa24) (v : Page.One) (s : DI82) (g : GRH) (k : First)
    (q : ℕ) [NeZero q] :
    ∃ A : Level q,
      (∀ σ, IsScalingMatrix q σ → ∀ i,
         B9.Fourier (A.S.t i) (A.S.F.rhoW i σ) (fun w => A.S.F.form i (σ • w))) ∧
      ∀ (b : Bool) (h n : ℕ), 0 < h → 0 < n → ∀ X : ℝ, 0 < X →
      ∀ f : ℝ → ℂ, FoldPairs.test f → tsupport f ⊆ Ioo X (8*X) →
      (∀ x, 0 ≤ (f x).re ∧ (f x).im = 0) →
      (∀ j, Integrable (Page.wave A.J b h n f j)) ∧
      Summable (fun i => ‖Sources.wt A.S b h n f i‖) ∧
      ∃ M L : ℂ, Tendsto (Ordered23.maassPrefix (Sources.wt A.S b h n f)) atTop (𝓝 M) ∧
        Tendsto (Hsum A.S A.H b h n f) atTop (𝓝 L) ∧
        kloostermanSide q 1 (fricke q (NeZero.pos q)) h (Review101.idx b n) f =
          M + Page.continuous A.J b h n f + L := by
  let A := fixed (classical_large s) q
  let t := selected (classical_large s)
  have e := gap (classical_large s) k
  refine ⟨A,A.spatial,?_⟩
  intro b h n hh hn X hx f hf hd hr
  obtain ⟨_,hi,M,L,hm,hl⟩ := D17.guards u t (d14_grh_iff.mpr g) e A.S A.area A.J b hh hn hf
  exact ⟨hi,D17.absoluteM u t e A.S A.area b hh hn hf,M,L,hm,hl,
    journal_value u v s k q A b h n hh hn X hx f hf hd hr hi M L hm hl⟩

#check @journal_1697
#check @fixed_mixed
#print axioms journal_1697
#print axioms fixed_mixed

end R7
end GoldbachBelowTwo.Hydra051.Independent
