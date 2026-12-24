import TwoRoot75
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


/-- Ordinary spectral series at the pair of infinity cusps, positive sign.
The equality is between complete series and the geometric side. -/
def Plus (T : Maa) (H : HolData) (q h : ℕ) (C : ℕ → ℝ → ℂ) : Prop :=
  ∀ l : ℕ, 0 < l → ∀ f : ℝ → ℂ, test f →
    ∃ d k : ℂ, HasSum (fun i => pair T h 1 l i * wII h l f (T.ev i)) d ∧
      HasSum (fun j : Weights false => massII H h l j * holo f j.val) k ∧
      IntegrableOn (fun t => C l t * Scalar208.kernel false f t) (Set.Ioi (0:ℝ)) ∧
      geomII q h l f = (d + k) + halfValue (C l) false f

theorem same {T : Maa} {H : HolData} {q h : ℕ} {C : ℕ → ℝ → ℂ}
    (dt : (table T H).Discrete) (p : Plus T H q h C) :
    TwoTables75.Same T H dt q h C := by
  intro l hl f hf hc hs
  obtain ⟨d,k,hd,hk,i,e⟩ := p l hl f ⟨hf,hc,hs⟩
  rw [e]
  exact ((hd.comp (mc17_nat_top dt)).add (hk.comp (below_top false))).add (window_limit i)

/-- Mixed cusp formula on a single table. Neither a common cut with a
second basis nor any identification of Eisenstein rows is assumed. -/
def Across (q : ℕ) [NeZero q] (T : Maa) (H : HolData) (b : Bool)
    (h n : ℕ) (f D : ℝ → ℂ) : Prop :=
  ∃ d k : ℂ, HasSum (Fricke64.wm q T b h n f) d ∧
    (if b then k = 0 else HasSum (fun j : Weights b => ∑ i, Fricke64.wk q T H h n f j.val i) k) ∧
    IntegrableOn (fun t => D t * Scalar208.kernel b f t) (Set.Ioi (0:ℝ)) ∧
    kloostermanSide q 1 (fricke q (NeZero.pos q)) h (Review101.idx b n) f =
      (d + halfValue D b f) + k

theorem mixed {q : ℕ} [NeZero q] {T : Maa} {H : HolData} {b : Bool}
    {h n : ℕ} {f D : ℝ → ℂ} (dt : (table T H).Discrete) (p : Across q T H b h n f D) :
    Tendsto (TwoRoot75.jointW (q:=q) T H dt D b h n f) atTop
      (𝓝 (kloostermanSide q 1 (fricke q (NeZero.pos q)) h (Review101.idx b n) f)) := by
  obtain ⟨d,k,hd,hk,i,e⟩ := p
  have th : Tendsto (fun j : ℕ => if b then (0:ℂ) else
      ∑ w ∈ below b j, ∑ a, Fricke64.wk q T H h n f w.val a) atTop (𝓝 k) := by
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte] at hk
      exact hk.comp (below_top false)
    · simp only [↓reduceIte] at hk
      rw [hk]
      exact tendsto_const_nhds
  rw [e]
  exact ((hd.comp (mc17_nat_top dt)).add (window_limit i)).add th

#print axioms same
#print axioms mixed
end GoldbachBelowTwo.Hydra051.Independent
