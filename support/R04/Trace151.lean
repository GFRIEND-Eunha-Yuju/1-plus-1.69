import R4JointRoot
import Geometry17
import Ordered23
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
open Ordered23

/-- The unscaled continuous contribution of one incoming cusp in the
notation of Theorem 2.3 at weight zero. -/
def continuous151 (c d : Unscaled q) (b : Bool) (h n : ℕ) (f : ℝ → ℂ) (i : IndexB q) :=
  (1/(4*Real.pi):ℂ) * ∫ t : ℝ,
    ((Real.sqrt ((h:ℝ)*n):ℂ) * conj (c t i h) * d t i (Review101.idx b n)) /
      (Real.cosh (Real.pi*t):ℂ) * Scalar208.kernel b f t

theorem continuous_eq (c d : Unscaled q) (b : Bool) (h n : ℕ) (f : ℝ → ℂ) (i : IndexB q) :
    continuous151 c d b h n f i =
      (1/(4*Real.pi):ℂ) * ∫ t, sourceTerm b h n f c d i t := by
  unfold continuous151
  congr 1
  apply integral_congr_ae
  filter_upwards with t
  unfold sourceTerm
  ring

theorem unique_mix (c d : Unscaled q) (e : SpatialRows c d)
    (b : Bool) {h n : ℕ} (hh : 0 < h) (hn : 0 < n) (f : ℝ → ℂ) :
    (∑ i, continuous151 c d b h n f i) =
      ∑ i, (1/(4*Real.pi):ℂ) * ∫ t,
        sourceTerm b h n f (infinityW q) (frickeRows (infinityW q)) i t := by
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [continuous_eq]
  congr 1
  apply integral_congr_ae
  filter_upwards [e] with t ht
  obtain ⟨hl,hr⟩ := ht i
  have left := fourier_infinityW hl (Int.natCast_ne_zero.mpr hh.ne')
  simp only [regular_fricke] at hr
  have right := fourier_infinityW hr (idx_ne b hn)
  rw [sourceTerm,sourceTerm,left,right]
  rfl

/-- The remaining analytic input. The Eisenstein rows are arguments in
the Fourier convention of §2.3, not extra existence hypotheses. -/
def Formula151 : Prop := ∀ (q : ℕ) [NeZero q],
  ∃ (F : Maa) (K : HolData), (table F K).BasisAt q ∧
    Expansion F 1 ∧ Expansion F (fricke q (NeZero.pos q)) ∧ Petersson (areaAt q) q K ∧
    ∀ c d : Unscaled q, SpatialRows c d →
    ∀ (b : Bool) (h n : ℕ), 0 < h → 0 < n → ∀ f : ℝ → ℂ, ∀ hf : test f,
    ∃ u v : ℂ,
      Tendsto (maassPrefix (Fricke64.wm q F b h n f)) atTop (𝓝 u) ∧
      (if b then v = 0 else
        Tendsto (holPrefix (fun k => ∑ i, Fricke64.wk q F K h n f k i)) atTop (𝓝 v)) ∧
      Geometry17.finiteSide q b h n hf = u + v + ∑ i, continuous151 c d b h n f i

/-- Both directions use the same basis, both signs and individual source pairing. -/
theorem ordered_iff : Formula151 ↔ Ordered23.Statement := by
  constructor
  · intro p q hq
    obtain ⟨F,K,base,ei,ew,pe,r⟩ := p q
    refine ⟨F,K,base,ei,ew,pe,?_⟩
    intro b h n hh hn f hf
    have e := spatial_constructed q
    obtain ⟨u,v,hm,hk,eqn⟩ := r _ _ e b h n hh hn f hf
    refine ⟨u,v,hm,hk,?_⟩
    rw [Geometry17.finite_side q b h n hf,eqn,unique_mix _ _ e b hh hn f,add_right_comm]
  · intro p q hq
    obtain ⟨F,K,base,ei,ew,pe,r⟩ := p q
    refine ⟨F,K,base,ei,ew,pe,?_⟩
    intro c d e b h n hh hn f hf
    obtain ⟨u,v,hm,hk,eqn⟩ := r b h n hh hn f hf
    refine ⟨u,v,hm,hk,?_⟩
    rw [← Geometry17.finite_side q b h n hf,eqn,unique_mix _ _ e b hh hn f,add_right_comm]

theorem joint (u : Topa24) (p : Formula151) (s : P39.Pascadi39)
    (g : Audit217.StandardGRH) (k : Exceptional17) : Joint23 := by
  have o := ordered_iff.mp p
  exact Ordered23.joint_of_ordered (estimate24 u)
    (P39.lemma39_of_frames (Ordered23.frames o) s) g (parameterBound_of_topa15 k) o

theorem concrete (u : Topa24) (p : Formula151) (s : P39.Pascadi39)
    (g : Audit217.StandardGRH) (k : Exceptional17) : Concrete23 := by
  have j := joint u p s g k
  exact concrete_of_joint (estimate24 u)
    (P39.lemma39_of_frames (joint_frames j) s) g (parameterBound_of_topa15 k) j

theorem b170_from_articles (u : Topa24) (p : Formula151) (s : P39.Pascadi39)
    (r : Transfer38.Printed27) (m : MichelA13.ENS215) (h : Upper215)
    (g : Audit217.StandardGRH) (k : Exceptional17) :
    ∃ T : ℕ, ∀ N : ℕ, Even N → T ≤ N → LiLiu b170 N :=
  reconstructed_b170 u (joint u p s g k) s r m h g k

theorem strict_from_articles (u : Topa24) (p : Formula151) (s : P39.Pascadi39)
    (r : Transfer38.Printed27) (m : MichelA13.ENS215) (h : Upper215)
    (g : Audit217.StandardGRH) (k : Exceptional17) : StrictPair.pairs :=
  reconstructed_strict u (joint u p s g k) s r m h g k

#print axioms unique_mix
#print axioms ordered_iff
#print axioms joint
#print axioms concrete
#print axioms b170_from_articles
#print axioms strict_from_articles
end Article4
end GoldbachBelowTwo.Hydra051.Independent
