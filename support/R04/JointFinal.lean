import JointLimit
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


theorem joint_of_concrete (p : Concrete23) : Joint23 := by
  intro q hq
  obtain ⟨F,K,base,c,d,ei,ew,pe,hsp,r⟩ := p q
  refine ⟨F,K,base,ei,ew,pe,?_⟩
  intro b h n hh hn f hf
  obtain ⟨u,v,hm,he,hk,hid⟩ := r b h n hh hn f hf
  have ag (i : IndexB q) : sourceTerm b h n f c d i =ᵐ[volume]
      sourceTerm b h n f (infinityW q) (frickeRows (infinityW q)) i := by
    filter_upwards [hsp] with t ht
    obtain ⟨hl,hr⟩ := ht i
    have left := fourier_infinityW hl (Int.natCast_ne_zero.mpr hh.ne')
    simp only [regular_fricke] at hr
    have right := fourier_infinityW hr (idx_ne b hn)
    rw [sourceTerm,sourceTerm,left,right]
    rfl
  have ev : SeriesBridge.full b h n f c d =
      SeriesBridge.full b h n f (infinityW q) (frickeRows (infinityW q)) := by
    unfold SeriesBridge.full
    exact congrArg (fun w : ℂ => (1/(4*Real.pi):ℂ)*w)
      (Finset.sum_congr rfl (fun i _ => integral_congr_ae (ag i)))
  rw [hid,ev]
  exact truncation4_limit base hm (fun i => (he i).congr (ag i)) hk

theorem joint_iff (a : LockTrace60.expectedT) (s : Projection.Lemma39)
    (g : Audit217.StandardGRH) (ks : ParameterBound) :
    Printed23 ↔ Joint23 :=
  exact_residual.trans ⟨joint_of_concrete,concrete_of_joint a s g ks⟩

theorem joint_b170 (a : LockTrace60.expectedT) (j : Joint23) (s : Projection.Lemma39)
    (r : Projection.Lemma38) (m : MichelRaw72) (h : BHMRaw72)
    (g : Audit217.StandardGRH) (k : ParameterBound) :
    ∃ T : ℕ, ∀ N : ℕ, Even N → T ≤ N → LiLiu b170 N :=
  mixed23_b170 a ((joint_iff a s g k).mpr j) s r m h g k

theorem joint_strict (a : LockTrace60.expectedT) (j : Joint23) (s : Projection.Lemma39)
    (r : Projection.Lemma38) (m : MichelRaw72) (h : BHMRaw72)
    (g : Audit217.StandardGRH) (k : ParameterBound) : StrictPair.pairs :=
  mixed23_strict a ((joint_iff a s g k).mpr j) s r m h g k

#print axioms joint_of_concrete
#print axioms joint_iff
#print axioms joint_b170
#print axioms joint_strict
end GoldbachBelowTwo.Hydra051.Independent
