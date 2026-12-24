import Reading23
import U12
import Finish22
import Push21
import Finish20
import R26
import R22
import Joint20
import Opposite20
import Positive20
import OrbitSum19
import Common19
import Read19
import Finish18
import Matrices18
import Local18
import Anchor17
import Printed17
import Final17
import Pinned16
import Disjoint15
import Article15
import Journal14
import Printed13
import I14
import H13
import H18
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
namespace R23
open R22
open R21
open R20
open R19
open R18
open R17
open R16
open R15
open R14
open R13
open R12
open R9 R10 R11
open R7 R7.Published
open R6 R6.Sources R6.Page Article4 Article5 FullTest

open GoldbachBelowTwo.External.Zhu.A10.CuspPair
open GoldbachBelowTwo.Spectral.R1
open Reverse64.Phase R8 R10.Journal R10.Kuz R11.Sampling R11.H10 R14.Fixed14
open Pairing ClassicalSeries Moves Papers
namespace Space23
open Review208 Reading23
variable {q : ℕ} {X Y f : ℍ → ℂ}

def invariant (q : ℕ) (f : ℍ → ℂ) :=
  ∀ γ, InGamma0 q γ → ∀ z, f (γ • z) = f z

def dual (q : ℕ) (f X : ℍ → ℂ) :=
  Integrable (fun z => f z * conj (X z)) (areaAt q)

structure Good (q : ℕ) (X : ℍ → ℂ) : Prop where
  meas : Measurable X
  inv : invariant q X
  two : MemLp X 2 (areaAt q)
  mean : (∫ z, X z ∂areaAt q) = 0
  test : ∀ f, Continuous f → invariant q f → dual q f X

theorem one (h : Good q X) : Integrable (fun z => conj (X z)) (areaAt q) := by
  simpa only [dual,one_mul] using h.test (fun _ => 1) continuous_const (fun _ _ _ => rfl)

theorem seed {n : ℕ} (q : ℕ) [NeZero q] (b : Bool) (hn : 0 < n) {F : ℝ → ℂ}
    (hf : FoldPairs.test F) : Good q (Period21.series q n b F) := by
  refine ⟨Series21.measurable hf n b,fun _ hγ => Series21.invariant hγ n b F,
    Norm22.L2 hn hf b,?_,fun f h i => (unfolding b hn hf h i).1⟩
  have m := (unfolding (q:=q) b hn hf (f:=fun _ => 1) continuous_const
    (fun _ _ _ => rfl)).2
  have v : Reading23.pairing q (fun _ => 1) (Period21.series q n b F) = 0 := by
    rw [m]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    simp only [Unfold23.twisted,one_mul, Part12.vanish n hn b F y hy, zero_div, Pi.zero_apply]
  simpa only [Reading23.pairing,one_mul,integral_conj,map_eq_zero] using v

def mix (X Y : ℍ → ℂ) (c : ℂ) : ℍ → ℂ := fun z => X z + conj c * Y z

theorem atom_eq (X Y f : ℍ → ℂ) (c : ℂ) (z : ℍ) :
    f z * conj (mix X Y c z) = f z * conj (X z) + c * (f z * conj (Y z)) := by
  simp only [mix,map_add,map_mul,Complex.conj_conj]
  ring

theorem linear (c : ℂ) (hx : dual q f X) (hy : dual q f Y) :
    Reading23.pairing q f (mix X Y c) = Reading23.pairing q f X + c * Reading23.pairing q f Y := by
  unfold Reading23.pairing
  simp_rw [atom_eq]
  rw [integral_add hx (Integrable.const_mul hy c),integral_const_mul]

theorem add (c : ℂ) (hx : Good q X) (hy : Good q Y) : Good q (mix X Y c) := by
  refine ⟨hx.meas.add (measurable_const.mul hy.meas),?_,hx.two.add (hy.two.const_mul _),?_,?_⟩
  · intro γ hg z
    simp only [mix,hx.inv γ hg,hy.inv γ hg]
  · have i : ∀ Z, Good q Z → dual q (fun _ => 1) Z :=
      fun Z h => h.test _ continuous_const (fun _ _ _ => rfl)
    have t := linear c (i X hx) (i Y hy)
    simp only [Reading23.pairing,one_mul,integral_conj,hx.mean,hy.mean,map_zero,
      mul_zero,add_zero] at t
    exact (map_eq_zero _).mp t
  · intro g h i
    unfold dual
    simp_rw [atom_eq]
    exact (hx.test g h i).add (Integrable.const_mul (hy.test g h i) c)
#print axioms seed
#print axioms linear
#print axioms add
end Space23
end R23
end GoldbachBelowTwo.Hydra051.Independent
