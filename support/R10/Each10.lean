import Chart10
import Same9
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
namespace R10
open R9
open R7 R7.Published
open R6 R6.Sources R6.Page Article4 Article5 FullTest

set_option maxHeartbeats 1200000
namespace Kuz.Fiber
open GoldbachBelowTwo.External.Zhu.A10.CuspPair
open GoldbachBelowTwo.Spectral.R1
open Reverse64.Phase
attribute [local instance] Incident.fin

/-- The three choices may vary with every argument, including the test. -/
def OneTest : Prop :=
  ∀ (q : ℕ) [NeZero q] (b : Bool) (h n : ℕ), 0 < h → 0 < n →
    ∀ X : ℝ, 0 < X → ∀ f, FoldPairs.test f →
    tsupport f ⊆ Ioo X (8*X) → (∀ x, 0 ≤ (f x).re ∧ (f x).im = 0) →
    ∃ (C : Spatial.CuspBasis q) (H : HolData) (J : Incident q), B2.AreaHol q H ∧
      geo q b h n f = maass C b h n (transform b f) +
        continuous J b h n (transform b f) + hol q H b h n f

theorem one (u : Topa24) (s : Sieve) (v : OneTest) : Page.One := by
  intro q hq b h n hh hn X hx f hf hd hr
  obtain ⟨C,H,J,a,e⟩ := v q b h n hh hn X hx f hf hd hr
  let A := level C H J a
  have bnd : Paper.line A b h n f hf := (raw C H J a b hh hn hf).mpr e
  refine ⟨A.S,H,J,a,?_⟩
  intro _ _ d k hd' hk'
  obtain ⟨hm,hk⟩ := Paper.limits u s A b hh hn hf
  rw [tendsto_nhds_unique hd' hm,tendsto_nhds_unique hk' hk]
  exact (Geometry17.finite_side q b h n hf).trans bnd

def AllTests : Prop := ∀ (q : ℕ) [NeZero q] (b : Bool) (h n : ℕ), 0 < h → 0 < n →
    ∀ f, FoldPairs.test f → ∀ (C : Spatial.CuspBasis q) (H : HolData) (J : Incident q),
      B2.AreaHol q H →
      geo q b h n f = maass C b h n (transform b f) +
        continuous J b h n (transform b f) + hol q H b h n f

theorem all (u : Topa24) (s : Sieve) (v : OneTest) : AllTests := by
  intro q hq b h n hh hn f hf C H J a
  exact (raw C H J a b hh hn hf).mp
    (Paper.on_all u s (one u s v) (level C H J a) b hh hn hf)

theorem from_fixed (D : Original.Bases) (v : Restricted D) : OneTest := by
  intro q hq b h n hh hn X hx f hf hd hr
  exact ⟨D q,(D.atQ q).H,(D.atQ q).J,(D.atQ q).area,v q b h n hh hn X hx f hf hd hr⟩

theorem fixed_iff (D : Original.Bases) (u : Topa24) (s : Sieve) : Restricted D ↔ OneTest := by
  refine ⟨from_fixed D, fun v => ?_⟩
  intro q hq b h n hh hn X hx f hf hd hr
  exact all u s v q b h n hh hn f hf (D q) (D.atQ q).H (D.atQ q).J (D.atQ q).area

#print axioms from_fixed
#print axioms one
#print axioms all
#print axioms fixed_iff
end Kuz.Fiber
end R10
end GoldbachBelowTwo.Hydra051.Independent
