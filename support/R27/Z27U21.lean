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

namespace Lemma21

open R26.CollarR26 (dx)

theorem horizontal_pair (f g : ℝ → ℂ)
    (hf : MemLp f 2 R26.CollarR26.dx) (hg : MemLp g 2 R26.CollarR26.dx) :
    (∫ x, (f x - (∫ u, f u ∂R26.CollarR26.dx)) *
      conj (g x - (∫ u, g u ∂R26.CollarR26.dx)) ∂R26.CollarR26.dx) =
    (∫ x, f x * conj (g x) ∂R26.CollarR26.dx) -
      (∫ u, f u ∂R26.CollarR26.dx) * conj (∫ u, g u ∂R26.CollarR26.dx) := by
  let : IsFiniteMeasure dx := R26.CollarR26.finite_x
  let a := ∫ u, f u ∂dx
  let b := ∫ u, g u ∂dx
  have mass : dx.real univ = 1 := by
    simp [R26.CollarR26.dx, Measure.real, Real.volume_Ioc]
  have fi : Integrable f dx := hf.integrable (by norm_num)
  have gi : Integrable (fun x => conj (g x)) dx := hg.star.integrable (by norm_num)
  have fg : Integrable (fun x => f x * conj (g x)) dx := hf.integrable_mul hg.star
  have fc : Integrable (fun x => f x - a) dx := fi.sub (integrable_const a)
  have hz : (∫ x, f x - a ∂dx) = 0 := by
    rw [integral_sub fi (integrable_const a), integral_const, mass, one_smul]
    exact sub_self a
  have hcg : Integrable (fun x => (f x - a) * conj (g x)) dx := by
    simp_rw [sub_mul]
    exact fg.sub (gi.const_mul a)
  simp_rw [map_sub, mul_sub]
  rw [integral_sub hcg (fc.mul_const (conj b)), integral_mul_const, hz, zero_mul, sub_zero]
  simp_rw [sub_mul]
  rw [integral_sub fg (gi.const_mul a), integral_const_mul, integral_conj]

#print axioms horizontal_pair

end Lemma21
end R27
end GoldbachBelowTwo.Hydra051.Independent
