import JointFrames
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


/-- Common truncation of the printed mixed identity. The continuous piece
uses a finite cusp sum inside the integral and the whole interval [-j,j]. -/
def truncation4 (F : Maa) (K : HolData) (base : (table F K).BasisAt q)
    (b : Bool) (h n : ℕ) (f : ℝ → ℂ) (j : ℕ) : ℂ :=
  (∑ i ∈ mc17 base.discrete (j:ℝ), Fricke64.wm q F b h n f i) +
    (1/(4*Real.pi):ℂ) * (∫ t in Set.Icc (-(j:ℝ)) (j:ℝ),
      T17Bridge74.density b h n f (infinityW q) (frickeRows (infinityW q)) t) +
    (if b then 0 else ∑ k ∈ below b j, ∑ i, Fricke64.wk q F K h n f k.val i)

def Joint23 : Prop := ∀ (q : ℕ) [NeZero q],
    ∃ (F : Maa) (K : HolData) (base : (table F K).BasisAt q),
      Expansion F 1 ∧ Expansion F (fricke q (NeZero.pos q)) ∧ Petersson (areaAt q) q K ∧
      ∀ (b : Bool) (h n : ℕ), 0 < h → 0 < n → ∀ f : ℝ → ℂ, test f →
        Tendsto (truncation4 F K base b h n f) atTop
          (𝓝 (kloostermanSide q 1 (fricke q (NeZero.pos q)) h (Review101.idx b n) f))

theorem joint_frames (p : Joint23) : Frames4 := by
  intro q hq
  obtain ⟨F,K,base,ei,ew,h,_⟩ := p q
  exact ⟨F,K,base,ei,ew,h⟩

theorem truncation4_limit {F : Maa} {K : HolData} (base : (table F K).BasisAt q)
    {b : Bool} {h n : ℕ} {f : ℝ → ℂ} {u v : ℂ}
    (hm : HasSum (Fricke64.wm q F b h n f) u)
    (he : ∀ i, Integrable (sourceTerm b h n f (infinityW q) (frickeRows (infinityW q)) i))
    (hk : if b then v = 0 else HasSum (fun k : Weights b =>
          ∑ i, Fricke64.wk q F K h n f k.val i) v) :
    Tendsto (truncation4 F K base b h n f) atTop
      (𝓝 (u + SeriesBridge.full b h n f (infinityW q) (frickeRows (infinityW q)) + v)) := by
  obtain ⟨ai,ae⟩ := SeriesBridge.integrate _ _ _ _ _ _ he
  have tm := hm.comp (mc17_nat_top base.discrete)
  have ti := (SeriesBridge.fullAxis ai).const_mul (1/(4*Real.pi):ℂ)
  have th : Tendsto (fun j : ℕ => if b then (0:ℂ) else
      ∑ k ∈ below b j, ∑ i, Fricke64.wk q F K h n f k.val i) atTop (𝓝 v) := by
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte] at hk ⊢
      exact hk.comp (below_top false)
    · simp only [↓reduceIte] at hk ⊢
      subst v
      exact tendsto_const_nhds
  rw [← ae]
  exact (tm.add ti).add th

theorem concrete_of_joint
    (a : LockTrace60.expectedT) (s : Projection.Lemma39) (g : Audit217.StandardGRH)
    (ks : ParameterBound) (p : Joint23) : Concrete23 := by
  have frame := joint_frames p
  have bands := bands4 frame s
  have gap := gap_frames frame ks
  intro q hq
  obtain ⟨F,K,base,ei,ew,pe,lim⟩ := p q
  refine ⟨F,K,base,infinityW q,frickeRows (infinityW q),ei,ew,pe,spatial_constructed q,?_⟩
  intro b h n hh hn f hf
  have hi := mixed_integrable (q:=q) a g b hh hn hf
  obtain ⟨hm,hk⟩ := TwoRoot75.sums a bands gap base ei ew pe b hf.1 hf.2.1 hf.2.2 hh hn
  let v : ℂ := if b then 0 else ∑' k : Weights b, ∑ i, Fricke64.wk q F K h n f k.val i
  have hv : if b then v = 0 else HasSum (fun k : Weights b =>
          ∑ i, Fricke64.wk q F K h n f k.val i) v := by
    cases b
    · exact (hk rfl).hasSum
    · rfl
  exact ⟨_,v,hm.hasSum,hi,hv,tendsto_nhds_unique (lim b h n hh hn f hf)
    (truncation4_limit base hm.hasSum hi hv)⟩

#print axioms truncation4_limit
#print axioms concrete_of_joint
end GoldbachBelowTwo.Hydra051.Independent
