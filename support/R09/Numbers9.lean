import F06
import Finish8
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
namespace R9
open R7 R7.Published
open R6 R6.Sources R6.Page Article4 Article5 FullTest

namespace Paper
variable {q h n : ℕ} [NeZero q] {f : ℝ → ℂ}

def M (S : Bare q) (b : Bool) (h n : ℕ) (f : ℝ → ℂ) :=
  ∑' i, Sources.wt S b h n f i

def H (K : HolData) (q : ℕ) [NeZero q] (b : Bool) (h n : ℕ) (f : ℝ → ℂ) : ℂ :=
  if b then 0 else ∑' k, B7.qBlock (P39.slashCoeff K 1)
      (P39.slashCoeff K (fricke q (NeZero.pos q))) h n f k

def line (A : R7.Level q) (b : Bool) (h n : ℕ) (f : ℝ → ℂ) (hf : FoldPairs.test f) : Prop :=
  Geometry17.finiteSide q b h n hf = M A.S b h n f + Page.continuous A.J b h n f + H A.H q b h n f

def Mixed (s : Sieve) : Prop :=
  ∀ (q : ℕ) [NeZero q] (b : Bool) (h n : ℕ), 0 < h → 0 < n →
    ∀ X : ℝ, 0 < X → ∀ f, ∀ hf : FoldPairs.test f,
    tsupport f ⊆ Ioo X (8*X) → (∀ x, 0 ≤ (f x).re ∧ (f x).im = 0) →
    line (R7.fixed (classical_large (unpack s)) q) b h n f hf

theorem summable (u : Topa24) (s : Sieve) (A : R7.Level q)
    (b : Bool) (hh : 0 < h) (hn : 0 < n) (hf : FoldPairs.test f) :
    Summable (Sources.wt A.S b h n f) := by
  have hsum := R8.NoGap.summable_wm u (selected (classical_large (unpack s))) A.toPair b hh hn hf
  apply hsum.congr
  intro i
  obtain ⟨e₁,e₂⟩ := parameter_eq hf b (A.S.eig i)
  rw [Sources.wt,e₁,e₂]
  rfl

theorem limits (u : Topa24) (s : Sieve) (A : R7.Level q)
    (b : Bool) (hh : 0 < h) (hn : 0 < n) (hf : FoldPairs.test f) :
    Tendsto (Ordered23.maassPrefix (Sources.wt A.S b h n f)) atTop (𝓝 (M A.S b h n f)) ∧
    Tendsto (Hsum A.S A.H b h n f) atTop (𝓝 (H A.H q b h n f)) :=
  ⟨Ordered23.maassPrefix_limit (summable u s A b hh hn hf),
    hlimit (selected (classical_large (unpack s))) A.S A.area b hh hn hf⟩

theorem to_one (u : Topa24) (s : Sieve) (v : Mixed s) : Page.One := by
  intro q hq b h n hh hn X hx f hf hd hr
  let A := R7.fixed (classical_large (unpack s)) q
  refine ⟨A.S,A.H,A.J,A.area,?_⟩
  intro _ _ d k hd' hk'
  obtain ⟨hm,hk⟩ := limits u s A b hh hn hf
  rw [tendsto_nhds_unique hd' hm,tendsto_nhds_unique hk' hk]
  exact (Geometry17.finite_side q b h n hf).trans (v q b h n hh hn X hx f hf hd hr)

theorem on_all (u : Topa24) (s : Sieve) (v : Page.One) (A : R7.Level q)
    (b : Bool) (hh : 0 < h) (hn : 0 < n) (hf : FoldPairs.test f) :
    line A b h n f hf := by
  let t := selected (classical_large (unpack s))
  have eq := F06.scalar_fixed u v t A.toPair b h n hh hn f hf
  obtain ⟨hm,hk⟩ := limits u s A b hh hn hf
  have hi := F06.waves u A.J b hh hn hf
  rw [line,tendsto_nhds_unique hm (R8.NoGap.mt u t A.S A.area A.toPair b hh hn hf),
    tendsto_nhds_unique hk (R7.D19.ht t A.S A.area A.toPair b hh hn hf),
    Page.swap A.J b h n f hi,A.J.axis_eq b hh hn f,F06.axis (q:=q) u b hh hn hf]
  cases b <;> exact eq

theorem mixed_iff (u : Topa24) (s : Sieve) : Page.One ↔ Mixed s :=
  ⟨fun v _ _ b _ _ hh hn _ _ _ hf _ _ => on_all u s v _ b hh hn hf, to_one u s⟩

#print axioms to_one
#print axioms on_all
#print axioms mixed_iff
end Paper

end R9
end GoldbachBelowTwo.Hydra051.Independent
