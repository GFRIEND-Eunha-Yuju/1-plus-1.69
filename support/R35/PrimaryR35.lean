import HeatR35
import Z35U14
import Z35U16
import GroundR34
import SplitR33
import SourcesR32
import Z30U24
import FinalR30
import FinalR29
import FinalR28
import UnitGateR27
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
namespace R35
open R34
open R33
open R32 R31
open R30
open R29
open R28
open R27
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
namespace PrimaryR35
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x
variable {q : ℕ} [NeZero q] {A : Frame q true} {J : Incident q}
open SeedMeasure60 PairGcd60 ThetaBase60
set_option maxHeartbeats 500000

open HeatR35

theorem compare (J : Incident q) (l : J.ι) (x : Region) (v : ℤ × ℤ) :
    ThetaBase60.form (base J l x.2.val) v ≤
      Real.exp x.1.val * ThetaBase60.form (z J l x) v ∧
    ThetaBase60.form (z J l x) v ≤
      Real.exp x.1.val * ThetaBase60.form (base J l x.2.val) v :=
  Lemma14.compare (J.σ l) x.2.val x.1.val x.1.property v

theorem primary (J : Incident q) (l : J.ι) (r : Res q) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (x : Region) (t : ℝ), 1 ≤ t →
      ‖(ThetaBase60.pair r (z J l x)).f t - (ThetaBase60.pair r (z J l x)).f₀‖ ≤
        A * W x * t⁻¹ ^ 2 := by
  obtain ⟨μ,hp,hs,hl⟩ := ThetaBase60.minor r (fun x : ↥(Icc (0:ℝ) 1) => base J l x.val)
    ((cont J l).comp continuous_subtype_val)
  refine ⟨∑' i, (μ i)⁻¹ ^ 2,tsum_nonneg (fun _ => sq_nonneg _),fun x t ht => ?_⟩
  change ‖(ThetaBase60.theta r (z J l x) t : ℂ) - (const0 r:ℂ)‖ ≤ _
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, ThetaBase60.theta,add_sub_cancel_right]
  exact Lemma16.primary r hp hs (Real.one_le_exp_iff.mpr x.1.property) ht
    (fun i => (hl x.2 i).trans (compare J l x i.val.val).1)
#print axioms compare
#print axioms primary
end PrimaryR35
end R35
end GoldbachBelowTwo.Hydra051.Independent
