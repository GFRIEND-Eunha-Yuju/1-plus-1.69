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

/-- Positive holomorphic coefficients in the journal convention, not raw q-coefficients. -/
def psi (S : Bare q) (H : HolData) (σ : SL2R) : B7.Columns H :=
  fun k i n => (table S.F H).psi k.val i σ n

def Hsum (S : Bare q) (H : HolData) (b : Bool) (h n : ℕ) (f : ℝ → ℂ) (N : ℕ) : ℂ :=
  if b then 0 else ∑ k ∈ below false (N+1), ∑ i,
    B7.term151 k.val h n f (psi S H 1 k i h)
      (psi S H (fricke q (NeZero.pos q)) k i n)

/-- Ordinary partial sums, in the two signs of Theorem 2.3. -/
theorem hlimit (s : P39.Selected39) (S : Bare q) {H : HolData} (p : B2.AreaHol q H)
    (b : Bool) {h n : ℕ} (hh : 0 < h) (hn : 0 < n) {f : ℝ → ℂ} (hf : FoldPairs.test f) :
    Tendsto (Hsum S H b h n f) atTop (𝓝 (if b then 0 else
      ∑' k, B7.qBlock (P39.slashCoeff H 1)
        (P39.slashCoeff H (fricke q (NeZero.pos q))) h n f k)) := by
  have P := B2.hol_of_area p
  have hp (σ : SL2R) (hs : IsScalingMatrix q σ) :
      B7.Printed H σ (psi S H σ) :=
    (B7.printed_iff P hs S.F).mpr (fun _ _ _ _ => rfl)
  obtain ⟨a,c⟩ := B7.canonical_IW P
  cases b
  · simp only [Bool.false_eq_true,↓reduceIte,B7.tsum_eq P a c S.F hh hn f]
    exact B7.limit_printed s P (hp 1 (charts (NeZero.pos q)).1)
      (hp _ (B7.scalingW (NeZero.pos q))) S.F hh hn hf.1.continuous hf.2.1
  · exact tendsto_const_nhds

theorem mlimit (u : Topa24) (s : P39.Selected39) (k : Exceptional17)
    (S : Bare q) {H : HolData} (p : B2.AreaHol q H)
    (b : Bool) {h n : ℕ} (hh : 0 < h) (hn : 0 < n) {f : ℝ → ℂ} (hf : FoldPairs.test f) :
    Tendsto (Ordered23.maassPrefix (Sources.wt S b h n f)) atTop (𝓝 (∑' i, Sources.wt S b h n f i)) := by
  have frames := P39.frames_of_selected s
  have bands := P39.bands_of_pascadi39 frames (P39.all_bases s)
  have gap := gap_frames frames (parameterBound_of_topa15 k)
  have w : Expansion S.F (fricke q (NeZero.pos q)) :=
    B9.expansion_of_fourier (fun i => ⟨S.t i,S.eig i,S.right i⟩)
  have hm := (TwoRoot75.sums (estimate24 u) bands gap (S.base H) S.exp w
    (B2.hol_of_area p) b hf.1 hf.2.1 hf.2.2 hh hn).1
  apply Ordered23.maassPrefix_limit
  apply hm.congr
  intro i
  obtain ⟨e1,e2⟩ := parameter_eq hf b (S.eig i)
  rw [Sources.wt,e1,e2]
  rfl

theorem nonempty_of_maass (m : Maass) (q : ℕ) [NeZero q] : Nonempty (Bare q) := by
  obtain ⟨_,h⟩ := m 1 one_pos
  obtain ⟨S,_⟩ := h q 1 le_rfl 1 le_rfl
  exact ⟨S⟩

#print axioms nonempty_of_maass
#print axioms hlimit
#print axioms mlimit
end Page
end R6
end GoldbachBelowTwo.Hydra051.Independent
