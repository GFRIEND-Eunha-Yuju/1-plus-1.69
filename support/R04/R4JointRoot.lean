import SixInputs
import A16DI15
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


theorem reconstructed_inputs
    (u : Topa24) (z : Joint23) (s : P39.Pascadi39)
    (r : Transfer38.Printed27) (m : MichelA13.ENS215) (h : Upper215)
    (g : Audit217.StandardGRH) (k : Exceptional17) :
    LockTrace60.expectedT ∧ Concrete23 ∧ Projection.Lemma39 ∧ Projection.Lemma38 ∧
    MichelRaw72 ∧ BHMRaw72 ∧ ParameterBound :=
  six_inputs u z (P39.di15_of_frames (joint_frames z)) s r m h g k

theorem reconstructed_b170
    (u : Topa24) (z : Joint23) (s : P39.Pascadi39)
    (r : Transfer38.Printed27) (m : MichelA13.ENS215) (h : Upper215)
    (g : Audit217.StandardGRH) (k : Exceptional17) :
    ∃ T : ℕ, ∀ N : ℕ, Even N → T ≤ N → LiLiu b170 N := by
  obtain ⟨a,mix,d,w,p,j,x⟩ := reconstructed_inputs u z s r m h g k
  exact mixed23_b170 a (exact_residual.mpr mix) d w p j g x

theorem reconstructed_strict
    (u : Topa24) (z : Joint23) (s : P39.Pascadi39)
    (r : Transfer38.Printed27) (m : MichelA13.ENS215) (h : Upper215)
    (g : Audit217.StandardGRH) (k : Exceptional17) : StrictPair.pairs := by
  obtain ⟨a,mix,d,w,p,j,x⟩ := reconstructed_inputs u z s r m h g k
  exact mixed23_strict a (exact_residual.mpr mix) d w p j g x

#check reconstructed_b170
#print axioms reconstructed_inputs
#print axioms reconstructed_b170
#print axioms reconstructed_strict
end GoldbachBelowTwo.Hydra051.Independent
