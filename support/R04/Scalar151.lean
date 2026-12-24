import SelectedFrames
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
open FoldPairs.ReadLine FoldPairs.RaySum EKUnique

open Projective59 SeriesBridge LongBar66 T17Bridge74

variable {q : ℕ} [NeZero q]


namespace Article4
/-- A common discrete frame with both coefficient columns. -/
structure Pair (q : ℕ) [NeZero q] where
  F : Maa
  K : HolData
  base : (table F K).BasisAt q
  ei : Audit236.Expansion F 1
  ew : Audit236.Expansion F (fricke q (NeZero.pos q))
  hol : Petersson (areaAt q) q K

def pick (s : P39.Selected39) (q : ℕ) [NeZero q] : Pair q := Classical.choice (by
  obtain ⟨F,K,b,ei,ew,p⟩ := P39.frames_of_selected s q
  exact ⟨⟨F,K,b,ei,ew,p⟩⟩)

def mainValue (D : Pair q) (b : Bool) (h n : ℕ) (f : ℝ → ℂ) : ℂ :=
  (∑' i, Fricke64.wm q D.F b h n f i) +
  SeriesBridge.full b h n f (infinityW q) (frickeRows (infinityW q)) +
  (if b then 0 else ∑' k : Weights b, ∑ i, Fricke64.wk q D.F D.K h n f k.val i)

/-- Both discrete sums and the unbounded integral are justified without
invoking any Kloosterman identity. This holds for every admissible frame. -/
theorem converge (u : Topa24) (s : P39.Selected39) (g : Audit217.StandardGRH)
    (k : Exceptional17) (D : Pair q) (b : Bool) {h n : ℕ} (hh : 0 < h) (hn : 0 < n)
    {f : ℝ → ℂ} (hf : FoldPairs.test f) :
    Tendsto (truncation4 D.F D.K D.base b h n f) atTop (𝓝 (mainValue D b h n f)) := by
  have frames := P39.frames_of_selected s
  have bands := P39.bands_of_pascadi39 frames (P39.all_bases s)
  have gap := gap_frames frames (parameterBound_of_topa15 k)
  have hi := mixed_integrable (q:=q) (estimate24 u) g b hh hn hf
  obtain ⟨hm,hk⟩ := TwoRoot75.sums (estimate24 u) bands gap D.base D.ei D.ew D.hol
    b hf.1 hf.2.1 hf.2.2 hh hn
  unfold mainValue
  refine truncation4_limit D.base hm.hasSum hi ?_
  cases b
  · exact (hk rfl).hasSum
  · rfl

/-- The sole trace assertion at a preselected frame. It asserts only equality
of complex numbers. All four terms have their own convergence proofs. -/
def Scalar151 (s : P39.Selected39) : Prop :=
  ∀ (q : ℕ) [NeZero q] (b : Bool) (h n : ℕ), 0 < h → 0 < n →
    ∀ f : ℝ → ℂ, ∀ hf : FoldPairs.test f,
    Geometry17.finiteSide q b h n hf = mainValue (pick s q) b h n f

def residual (D : Pair q) (b : Bool) (h n : ℕ) (f : ℝ → ℂ) (j : ℕ) : ℂ :=
  truncation4 D.F D.K D.base b h n f j - Geometry17.arithmetic q b h n f j

theorem residual_limit (u : Topa24) (s : P39.Selected39) (g : Audit217.StandardGRH)
    (k : Exceptional17) (D : Pair q) (b : Bool) {h n : ℕ} (hh : 0 < h) (hn : 0 < n)
    {f : ℝ → ℂ} (hf : FoldPairs.test f) :
    Tendsto (residual D b h n f) atTop
      (𝓝 (mainValue D b h n f - Geometry17.finiteSide q b h n hf)) := by
  have ha : Tendsto (Geometry17.arithmetic q b h n f) atTop
      (𝓝 (Geometry17.finiteSide q b h n hf)) := by
    rw [← Geometry17.finite_side q b h n hf]
    apply tendsto_const_nhds.congr'
    filter_upwards [Geometry17.stabilizes q h n hf] with j hj
    exact (hj b).symm
  exact (converge u s g k D b hh hn hf).sub ha

/-- A different, arbitrarily sparse sequence of cutoffs may be used in
each individual test. No rate, common sequence or uniform bound is required. -/
def OnSubsequence (s : P39.Selected39) : Prop :=
  ∀ (q : ℕ) [NeZero q] (b : Bool) (h n : ℕ), 0 < h → 0 < n →
    ∀ f : ℝ → ℂ, FoldPairs.test f →
    ∃ φ : ℕ → ℕ, Tendsto φ atTop atTop ∧
      Tendsto (residual (pick s q) b h n f ∘ φ) atTop (𝓝 0)

theorem subsequence_iff (u : Topa24) (s : P39.Selected39) (g : Audit217.StandardGRH)
    (k : Exceptional17) : OnSubsequence s ↔ Scalar151 s := by
  constructor
  · intro p q hq b h n hh hn f hf
    obtain ⟨φ,hφ,e⟩ := p q b h n hh hn f hf
    have a := residual_limit u s g k (pick s q) b hh hn hf
    exact (sub_eq_zero.mp (tendsto_nhds_unique (a.comp hφ) e)).symm
  · intro p q hq b h n hh hn f hf
    have a := residual_limit u s g k (pick s q) b hh hn hf
    rw [p q b h n hh hn f hf,sub_self] at a
    exact ⟨id,tendsto_id,a⟩

theorem joint_of_scalar (u : Topa24) (s : P39.Selected39) (p : Scalar151 s)
    (g : Audit217.StandardGRH) (k : Exceptional17) : Joint23 := by
  intro q hq
  let D := pick s q
  refine ⟨D.F,D.K,D.base,D.ei,D.ew,D.hol,?_⟩
  intro b h n hh hn f hf
  rw [Geometry17.finite_side q b h n hf,p q b h n hh hn f hf]
  exact converge u s g k D b hh hn hf

theorem article_of_scalar (u : Topa24) (s : P39.Selected39) (p : Scalar151 s)
    (g : Audit217.StandardGRH) (k : Exceptional17) : Formula151 := by
  exact (error_iff_formula u s g k).mp
    (joint_iff_error.mp (joint_of_scalar u s p g k))

theorem scalar_b170 (u : Topa24) (s : P39.Selected39) (p : Scalar151 s)
    (r : Transfer38.Printed27) (m : MichelA13.ENS215) (h : Upper215)
    (g : Audit217.StandardGRH) (k : Exceptional17) :
    ∃ T : ℕ, ∀ N : ℕ, Even N → T ≤ N → LiLiu b170 N :=
  reconstructed_b170 u (joint_of_scalar u s p g k) (P39.all_bases s) r m h g k

theorem scalar_strict (u : Topa24) (s : P39.Selected39) (p : Scalar151 s)
    (r : Transfer38.Printed27) (m : MichelA13.ENS215) (h : Upper215)
    (g : Audit217.StandardGRH) (k : Exceptional17) : StrictPair.pairs :=
  reconstructed_strict u (joint_of_scalar u s p g k) (P39.all_bases s) r m h g k

#print axioms converge
#print axioms residual_limit
#print axioms subsequence_iff
#print axioms joint_of_scalar
#print axioms article_of_scalar
#print axioms scalar_b170
#print axioms scalar_strict
end Article4
end GoldbachBelowTwo.Hydra051.Independent
