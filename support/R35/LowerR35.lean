import DualR35
import Z35U19
import PolyR35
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
namespace LowerR35
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x
variable {q : ℕ} [NeZero q] {A : Frame q true} {J : Incident q}
open SeedMeasure60 PairGcd60 ThetaBase60
set_option maxHeartbeats 500000

open HeatR35 FixedR33 Packet60 Moments60 Projective59 OrbitRead59 ScalePair60 Axis53

theorem growth (J : Incident q) (i : IndexB q) (l : J.ι) (t : ℝ) :
    ∃ A : ℝ, ∀ u, 0 ≤ u → ∀ x ∈ Icc (0:ℝ) 1,
      ‖Regular60.E i (EdgeR27.point J l x u) (spectral t)‖ ≤ A * Real.exp (4*u) := by
  obtain ⟨C,hc⟩ := Lemma19.packet i (spectral t) (z J l) W
    (fun x => zero_le_one.trans (large x)) (fun r => DualR35.numerator J l r t)
  refine ⟨C / ‖Packet60.D q (spectral t)‖, fun u hu x hx => ?_⟩
  let a : Region := (⟨u,hu⟩,⟨x,hx⟩)
  have hw : Real.exp (4*u) = W a := by
    change Real.exp (4*u) = (Real.exp u)^4
    rw [← Real.exp_nat_mul]
    norm_num
  change ‖Regular60.N i (z J l a) (spectral t) / Packet60.D q (spectral t)‖ ≤ _
  rw [norm_div,hw,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (hc a) (norm_nonneg _)

theorem small (J : Incident q) : OscR33.Small J :=
  PolyR35.small J fun j l t => growth J (ExplicitR33.index J j) l t

theorem remainder (q : ℕ) [NeZero q] : LowerR33.Remainder (incident q) :=
  SeparateR33.recover _ (LowerR34.seed q) (small _)

theorem radiation (q : ℕ) [NeZero q] : LowerR32.Radiation (incident q) :=
  ⟨ExplicitR33.axis (incident q),
    fun j l t _ => (ActualR33.analytic q j l t).contDiffAt.contDiffWithinAt, remainder q⟩

def Law : Prop := ∀ (q : ℕ) [NeZero q], LowerR32.Complete (incident q)

theorem split : Law ↔ LowerR34.Law :=
  ⟨fun d q _ => ⟨small _,d q⟩,fun d q _ => (d q).2⟩

theorem from_basis (s : Mixed18.SieveInfty) (d : Law) : R31.OuterR31.Law :=
  LowerR34.from_basis s (split.mp d)
#print axioms growth
#print axioms small
#print axioms remainder
#print axioms radiation
#print axioms split
#print axioms from_basis
end LowerR35
end R35
end GoldbachBelowTwo.Hydra051.Independent
