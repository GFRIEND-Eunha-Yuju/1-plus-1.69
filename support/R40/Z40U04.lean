import PublishedR39
import PublishedR38
import PublishedR37
import PublishedR36
import LimitR36
import GroundR35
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
namespace R40
open R39
open R38
open R37
open R36
open R35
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
namespace Lemma04
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x

theorem energy_add {ι : Type} [Fintype ι] (b c : ℝ → ι → ℂ) {S : Set ℝ}
    (hb : SpectrumR25.Sq S b) (hc : SpectrumR25.Sq S c) (r : ℂ) :
    (∫ t in S, SpectrumR25.energy (fun t j ↦ b t j + r * c t j) t) =
      (∫ t in S, SpectrumR25.energy b t) + ‖r‖ ^ 2 * (∫ t in S, SpectrumR25.energy c t) +
        2 * (r * (∫ t in S, ∑ j, c t j * conj (b t j))).re := by
  let cross : ℝ → ℂ := fun t ↦ ∑ j, c t j * conj (b t j)
  have hcross : Integrable cross (volume.restrict S) :=
    integrable_finsetSum _ (f := fun j t ↦ c t j * conj (b t j))
      (fun j _ ↦ (hc j).integrable_mul (hb j).star)
  have expand : SpectrumR25.energy (fun t j ↦ b t j + r * c t j) =
      fun t ↦ SpectrumR25.energy b t + ‖r‖ ^ 2 * SpectrumR25.energy c t +
        2 * (r * cross t).re := by
    funext t
    simp only [SpectrumR25.energy, cross, Finset.mul_sum, Complex.re_sum,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [add_comm (b t j)]
    simp only [Complex.sq_norm, Complex.normSq_add, Complex.normSq_mul, mul_assoc]
    rw [add_comm (Complex.normSq r * _)]
  have ib : Integrable (SpectrumR25.energy b) (volume.restrict S) :=
    BisectR25.integrable_energy hb
  have ic : Integrable (fun t ↦ ‖r‖ ^ 2 * SpectrumR25.energy c t) (volume.restrict S) :=
    Integrable.const_mul (BisectR25.integrable_energy hc) _
  have isum : Integrable (fun t ↦ SpectrumR25.energy b t + ‖r‖ ^ 2 * SpectrumR25.energy c t)
      (volume.restrict S) := ib.add ic
  have ire : Integrable (fun t ↦ (r * cross t).re) (volume.restrict S) :=
    (hcross.const_mul r).re
  have hre : (∫ t in S, (r * cross t).re) = (∫ t in S, r * cross t).re :=
    integral_re (hcross.const_mul r)
  rw [expand, integral_add isum (ire.const_mul 2), integral_add ib ic,
    integral_const_mul, integral_const_mul, hre, integral_const_mul r]

#print axioms energy_add

end Lemma04
end R40
end GoldbachBelowTwo.Hydra051.Independent
