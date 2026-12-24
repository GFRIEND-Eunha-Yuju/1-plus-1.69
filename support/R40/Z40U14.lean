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
namespace Lemma14
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x

theorem const_annihilates {q : ℕ} [NeZero q] (G Y : ℍ → ℂ) (hy : Space23.Good q Y)
    (a : ℂ) (ha : ∀ᵐ z ∂areaAt q, G z = a) :
    (∫ z, G z * conj (Y z) ∂areaAt q) = 0 := by
  calc
    _ = ∫ z, a * conj (Y z) ∂areaAt q := by
      apply integral_congr_ae
      filter_upwards [ha] with z hz
      rw [hz]
    _ = 0 := by rw [integral_const_mul, integral_conj, hy.mean, map_zero, mul_zero]

#print axioms const_annihilates

theorem close_const {q : ℕ} [NeZero q] (X : ℍ → ℂ) (hx : Space23.Good q X)
    (V : ℍ → ℂ) (hv : MemLp V 2 (areaAt q))
    (ho : (∫ z, V z * conj (X z - V z) ∂areaAt q) = 0)
    (a : ℂ) (ha : ∀ᵐ z ∂areaAt q, X z - V z = a) :
    V =ᵐ[areaAt q] X := by
  let D : ℍ → ℂ := fun z => X z - V z
  have hd : MemLp D 2 (areaAt q) := hx.two.sub hv
  have hX : (∫ z, X z * conj (D z) ∂areaAt q) = 0 := by
    have h := congrArg (conj : ℂ → ℂ) (const_annihilates D X hx a ha)
    rw [← integral_conj, map_zero] at h
    simpa only [map_mul, Complex.conj_conj, mul_comm] using h
  have hiX : Integrable (fun z => X z * conj (D z)) (areaAt q) :=
    hx.two.integrable_mul hd.star
  have hiV : Integrable (fun z => V z * conj (D z)) (areaAt q) :=
    hv.integrable_mul hd.star
  have hself : (∫ z, D z * conj (D z) ∂areaAt q) = 0 := by
    change (∫ z, (X z - V z) * conj (D z) ∂areaAt q) = 0
    simp_rw [sub_mul]
    change (∫ z, V z * conj (D z) ∂areaAt q) = 0 at ho
    rw [integral_sub hiX hiV, hX, ho, sub_zero]
  have hsq : (∫ z, ‖D z‖ ^ 2 ∂areaAt q) = 0 := by
    simpa only [Complex.mul_conj, Complex.normSq_eq_norm_sq, integral_complex_ofReal,
      Complex.ofReal_eq_zero] using hself
  have hz := (integral_eq_zero_iff_of_nonneg (fun z => sq_nonneg ‖D z‖)
    hd.norm.integrable_sq).mp hsq
  filter_upwards [hz] with z he
  change ‖X z - V z‖ ^ 2 = 0 at he
  exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp he))).symm

#print axioms close_const

end Lemma14
end R40
end GoldbachBelowTwo.Hydra051.Independent
