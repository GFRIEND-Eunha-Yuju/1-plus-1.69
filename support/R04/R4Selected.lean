import SelectedSieve
import Back151
import Joint17
import Delta17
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


/-- Simultaneously truncated spectral side minus the elementary arithmetic sum.
The continuous contribution is still an integral on a compact interval. -/
def Error23 : Prop := ∀ (q : ℕ) [NeZero q],
    ∃ (F : Maa) (K : HolData) (base : (table F K).BasisAt q),
      Expansion F 1 ∧ Expansion F (fricke q (NeZero.pos q)) ∧ Petersson (areaAt q) q K ∧
      ∀ (b : Bool) (h n : ℕ), 0 < h → 0 < n → ∀ f : ℝ → ℂ, test f →
        Tendsto (fun j => truncation4 F K base b h n f j -
            Geometry17.arithmetic q b h n f j) atTop (𝓝 0)

theorem joint_iff_error : Joint23 ↔ Error23 := by
  constructor
  · intro p q hq
    obtain ⟨F,K,base,ei,ew,pe,lim⟩ := p q
    refine ⟨F,K,base,ei,ew,pe,?_⟩
    intro b h n hh hn f hf
    have ha : Tendsto (Geometry17.arithmetic q b h n f) atTop
        (𝓝 (kloostermanSide q 1 (fricke q (NeZero.pos q)) h (Review101.idx b n) f)) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [Geometry17.stabilizes q h n hf] with j hj
      exact (hj b).symm
    simpa only [sub_self] using (lim b h n hh hn f hf).sub ha
  · intro e q hq
    obtain ⟨F,K,base,ei,ew,pe,lim⟩ := e q
    refine ⟨F,K,base,ei,ew,pe,?_⟩
    intro b h n hh hn f hf
    exact Geometry17.joint_limit_of_error base b h n hf (lim b h n hh hn f hf)

namespace Article4
theorem selected_b170 (u : Topa24) (p : Formula151) (s : P39.Selected39)
    (r : Transfer38.Printed27) (m : MichelA13.ENS215) (h : Upper215)
    (g : Audit217.StandardGRH) (k : Exceptional17) :
    ∃ T : ℕ, ∀ N : ℕ, Even N → T ≤ N → LiLiu b170 N :=
  b170_from_articles u p (P39.all_bases s) r m h g k

theorem selected_strict (u : Topa24) (p : Formula151) (s : P39.Selected39)
    (r : Transfer38.Printed27) (m : MichelA13.ENS215) (h : Upper215)
    (g : Audit217.StandardGRH) (k : Exceptional17) : StrictPair.pairs :=
  strict_from_articles u p (P39.all_bases s) r m h g k

theorem error_iff_formula (u : Topa24) (s : P39.Selected39)
    (g : Audit217.StandardGRH) (k : Exceptional17) : Error23 ↔ Formula151 := by
  refine ⟨fun e => ?_, fun f => joint_iff_error.mp (joint u f (P39.all_bases s) g k)⟩
  have j := joint_iff_error.mpr e
  exact formula_of_concrete (concrete_of_joint (estimate24 u)
    (P39.lemma39_of_frames (joint_frames j) (P39.all_bases s)) g (parameterBound_of_topa15 k) j)

#print axioms joint_iff_error
#print axioms error_iff_formula
#print axioms selected_b170
#print axioms selected_strict
end Article4
end GoldbachBelowTwo.Hydra051.Independent
