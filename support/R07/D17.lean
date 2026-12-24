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

#print R6.Page.One
#print FoldPairs.test
#print Review101.idx
#print HolData
#print B9.Fourier
#print R6.Bare
#print Article5.Incident
#print B2.AreaHol
#print table
#print Book.psi
#print R6.Page.psi
#print R6.Page.Hsum
#print R6.Page.wave
#print R6.Sources.wt
#check R6.Page.hlimit
#check R6.Page.mlimit
#check R6.Page.unit
#check R6.Page.wave_integrable
#check B7.absolute
#check B7.canonical_IW
#check TwoRoot75.sums
#check Summable.norm
#print axioms R6.Page.assemble
#print axioms R6.Page.one_to_source
#print axioms Article5.hasIncident
#print axioms R6.holomorphic

namespace D17
variable {q : ℕ} [NeZero q]

-- The apparent dependence of the holomorphic partial sums on the Maass book is absent.
theorem sameH (S T : Bare q) (H : HolData) (b : Bool) (h n : ℕ) (f : ℝ → ℂ) :
    Hsum S H b h n f = Hsum T H b h n f := rfl

-- This statement has neither a trace identity nor an existence hypothesis for a choice of basis.
theorem guards (u : Topa24) (s : P39.Selected39) (g : Audit217.StandardGRH)
    (k : Exceptional17) (S : Bare q) {H : HolData} (p : B2.AreaHol q H)
    (J : Incident q) (b : Bool) {h n : ℕ} (hh : 0 < h) (hn : 0 < n)
    {f : ℝ → ℂ} (hf : FoldPairs.test f) :
    UnitIncoming J ∧ (∀ j, Integrable (Page.wave J b h n f j)) ∧
    ∃ M L : ℂ, Tendsto (Ordered23.maassPrefix (Sources.wt S b h n f)) atTop (𝓝 M) ∧
      Tendsto (Hsum S H b h n f) atTop (𝓝 L) :=
  ⟨Page.unit J, wave_integrable u g J b hh hn hf, _, _,
    mlimit u s k S p b hh hn hf, hlimit s S p b hh hn hf⟩

theorem absoluteM (u : Topa24) (s : P39.Selected39) (k : Exceptional17)
    (S : Bare q) {H : HolData} (p : B2.AreaHol q H)
    (b : Bool) {h n : ℕ} (hh : 0 < h) (hn : 0 < n) {f : ℝ → ℂ} (hf : FoldPairs.test f) :
    Summable (fun i => ‖Sources.wt S b h n f i‖) := by
  suffices Summable (Sources.wt S b h n f) from this.norm
  have frames := P39.frames_of_selected s
  have bands := P39.bands_of_pascadi39 frames (P39.all_bases s)
  have gap := gap_frames frames (parameterBound_of_topa15 k)
  have w : Expansion S.F (fricke q (NeZero.pos q)) :=
    B9.expansion_of_fourier (fun i => ⟨S.t i,S.eig i,S.right i⟩)
  have hm := (TwoRoot75.sums (estimate24 u) bands gap (S.base H) S.exp w
    (B2.hol_of_area p) b hf.1 hf.2.1 hf.2.2 hh hn).1
  apply hm.congr
  intro i
  obtain ⟨e1,e2⟩ := parameter_eq hf b (S.eig i)
  rw [Sources.wt,e1,e2]
  rfl

theorem absoluteH (s : P39.Selected39) {H : HolData} (p : B2.AreaHol q H)
    {h n : ℕ} (hh : 0 < h) (hn : 0 < n) {f : ℝ → ℂ} (hf : FoldPairs.test f) :
    Summable (fun k : Weights false => ∑ i, ‖B7.qTerm k.val h n f
      (P39.slashCoeff H 1 k i h) (P39.slashCoeff H (fricke q (NeZero.pos q)) k i n)‖) := by
  obtain ⟨a,c⟩ := B7.canonical_IW (B2.hol_of_area p)
  exact B7.absolute s (B2.hol_of_area p) a c hh hn hf.1.continuous hf.2.1

-- Put H first and demand actual limits and equality.
def Actual : Prop :=
  ∀ (q : ℕ) [NeZero q] (b : Bool) (h n : ℕ), 0 < h → 0 < n →
    ∀ X : ℝ, 0 < X → ∀ f : ℝ → ℂ, FoldPairs.test f →
    tsupport f ⊆ Ioo X (8*X) → (∀ x, 0 ≤ (f x).re ∧ (f x).im = 0) →
    ∃ (H : HolData) (S : Bare q) (J : Incident q) (M L : ℂ), B2.AreaHol q H ∧
      UnitIncoming J ∧ (∀ j, Integrable (Page.wave J b h n f j)) ∧
      Tendsto (Ordered23.maassPrefix (Sources.wt S b h n f)) atTop (𝓝 M) ∧
      Tendsto (Hsum S H b h n f) atTop (𝓝 L) ∧
      kloostermanSide q 1 (fricke q (NeZero.pos q)) h (Review101.idx b n) f =
        M + Page.continuous J b h n f + L

theorem actual_to_one (w : Actual) : Page.One := by
  intro q hq b h n hh hn X hx f hf hd hr
  obtain ⟨H,S,J,M,L,p,_,_,hm,hl,e⟩ := w q b h n hh hn X hx f hf hd hr
  refine ⟨S,H,J,p,?_⟩
  intro _ _ A B ha hb
  rw [tendsto_nhds_unique ha hm, tendsto_nhds_unique hb hl]
  exact e

theorem one_iff_actual (u : Topa24) (s : P39.Selected39) (g : Audit217.StandardGRH)
    (k : Exceptional17) : Page.One ↔ Actual := by
  refine ⟨?_,actual_to_one⟩
  intro w q hq b h n hh hn X hx f hf hd hr
  obtain ⟨S,H,J,p,v⟩ := w q b h n hh hn X hx f hf hd hr
  obtain ⟨j,i,M,L,a,c⟩ := guards u s g k S p J b hh hn hf
  exact ⟨H,S,J,M,L,p,j,i,a,c,v j i M L a c⟩

#print axioms sameH
#print axioms guards
#print axioms absoluteM
#print axioms absoluteH
#print axioms actual_to_one
#print axioms one_iff_actual
end D17
end R7
end GoldbachBelowTwo.Hydra051.Independent
