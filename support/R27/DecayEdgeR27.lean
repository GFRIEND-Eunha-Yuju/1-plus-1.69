import LimitPairR27
import EdgeR27
import GreenFrontR26
import FrontR25
import Front23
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
namespace R27
open R26
open R25
open R24
open R23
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
namespace DecayEdgeR27
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x
variable {q : ℕ} [NeZero q] {A : Frame q true} {ι : Type} [Fintype ι] {S T : Set ℝ}
open EdgeR27 LimitPairR27
def scale (N : ℕ) : ℝ := Real.exp (-(level N)/2)
theorem tends : Tendsto scale atTop (𝓝 0) := by
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  have hu : Tendsto (fun n : ℕ => Real.pi*(n:ℝ)) atTop atTop :=
    ht.const_mul_atTop Real.pi_pos
  have hd := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hu)
  refine hd.congr' (Eventually.of_forall fun N => ?_)
  simp only [Function.comp_apply,scale,level]
  congr 1
  ring

theorem horizontal (J : Incident q) (F : ℍ → ℂ) (h : Continuous F) (l : J.ι) (N : ℕ) :
    Measurable (bdy J F l N) := by
  have hz : Continuous (fun x => hpt x (Real.exp (level N)) (Real.exp_pos (level N))) := by
    apply UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr
    change Continuous (fun x : ℝ => (x:ℂ) + (Real.exp (level N):ℂ) * Complex.I)
    fun_prop
  exact (continuous_const.mul (h.comp (hz.const_smul (J.σ l)))).measurable

theorem cusp_bdy (A : Frame q true) (i : ℕ) (l : A.J.ι) :
    Near (bdy A.J (A.C.form i) l) (fun _ => 0) := by
  obtain ⟨B,hB⟩ := (Lemma13.smooth q A.C i).bdd
  have hc : Continuous (A.C.form i) := C14.continuous_of_smooth (A.C.eig i).eig.sm
  refine ⟨fun N => scale N * B, by simpa using tends.mul_const B, ?_⟩
  refine Eventually.of_forall fun N => ⟨horizontal A.J _ hc l N,Eventually.of_forall fun x => ?_⟩
  simp only [sub_zero,bdy,EdgeR27.scaled,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_left (hB _) (Real.exp_pos _).le
#print axioms tends
#print axioms horizontal
#print axioms cusp_bdy
end DecayEdgeR27
end R27
end GoldbachBelowTwo.Hydra051.Independent
