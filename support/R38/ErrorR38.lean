import MixedR38
import BoundR38
import Z38U17
import Z38U18
import Z38U20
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
namespace R38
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
namespace ErrorR38
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x
variable {q : ℕ} [NeZero q] {A : Frame q true} {J : Incident q}
open R23.Columns23 R23.Parse23 R21.Cell24
open R33.FixedR33
variable {X Y : ℍ → ℂ} {F H : ℝ → ℂ}
set_option maxHeartbeats 500000

open LimitR38 BoundR38 MixedR38
theorem defect (C : Spatial.CuspBasis q) (hx : Space23.Good q X)
    (hk : Small24.CompactMod q X) :
    (∫ z, ‖output C hx z-X z‖^2 ∂areaAt q) ≤ Parse23.mass q X - specSq C X ∧
    (specSq C X = Parse23.mass q X ↔ output C hx =ᵐ[areaAt q] X) :=
  Lemma20.distance_zero X _ hx.two (Lp.memLp _) (BoundR38.diagonal C hx hk)
    (sandwich C hx).1 (sandwich C hx).2

theorem level_set (C : Spatial.CuspBasis q) (hx : Space23.Good q X)
    (hk : Small24.CompactMod q X) {ε : ℝ} (hε : 0 < ε) :
    ε^2 * (areaAt q).real {z | ‖output C hx z‖ + ε < ‖X z‖} ≤ Parse23.mass q X - specSq C X :=
  (Lemma18.error_bound X _ hx.two (Lp.memLp _) ε hε).trans (defect C hx hk).1

theorem cross_est (C : Spatial.CuspBasis q) (hx : Space23.Good q X) (hy : Space23.Good q Y)
    (hk : Small24.CompactMod q X) (hl : Small24.CompactMod q Y) :
    ‖(∫ z, X z * conj (Y z) ∂areaAt q) - MixedR38.rhs C (incident q) X Y‖^2 ≤
        (Parse23.mass q X - specSq C X) * Parse23.mass q Y := by
  rw [MixedR38.cross C hx hy hl]
  exact (Lemma17.cross_est X _ Y hx.two (Lp.memLp _) hy.two).trans
    (mul_le_mul_of_nonneg_right (defect C hx hk).1 (integral_nonneg fun _ => sq_nonneg _))

theorem identifies (C : Spatial.CuspBasis q) (hx : Space23.Good q X)
    (hk : Small24.CompactMod q X) :
    DefectR36.Lower C (incident q) X ↔ output C hx =ᵐ[areaAt q] X :=
  ⟨fun h => (defect C hx hk).2.mp (le_antisymm (sandwich C hx).2 h),
    fun h => ((defect C hx hk).2.mpr h).ge⟩

theorem recovers (C : Spatial.CuspBasis q) (hx : Space23.Good q X)
    (hk : Small24.CompactMod q X) (h : DefectR36.Lower C (incident q) X) :
    Packet24.Recovers C (incident q) X := by
  obtain ⟨p,hp⟩ := LimitR38.converges C hx
  have hz := (identifies C hx hk).mp h
  have he : (∫ z, ‖output C hx z - X z‖^2 ∂areaAt q) = 0 := by
    refine integral_eq_zero_of_ae ?_
    exact hz.mono (fun _ e => by simp [e])
  have t := Lemma05.residual _ p _ hp X hx.two
  rw [he] at t
  exact ⟨p,R25.Lemma02.l2_limit (fun n => (p n).sub hx.two) t⟩

#print axioms defect
#print axioms level_set
#print axioms cross_est
#print axioms identifies
#print axioms recovers
end ErrorR38
end R38
end GoldbachBelowTwo.Hydra051.Independent
