import PositiveR37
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
namespace R37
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
namespace AlignR37
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x
variable {q : ℕ} [NeZero q] {A : Frame q true} {J : Incident q}
open R23.Columns23 R23.Parse23 R21.Cell24
open R33.FixedR33
variable {X Y : ℍ → ℂ} {F H : ℝ → ℂ}
set_option maxHeartbeats 500000

open PositiveR37
def plain {n : ℕ} (C : Spatial.CuspBasis q) (H : HolData) (h : B2.AreaHol q H) (J : Incident q) :
    PositiveR37.Lists q n where
  C := C
  H := H
  hol := h
  J := J
  I := ℕ
  σ := Equiv.refl _
  u := fun _ => 1
  x := fun i => Fiber.rho C 1 i 1
  y := fun i => Fiber.rho C (TwoCusps.chart q true) i n
  t := fun i => spec (C.ev i)
  coeff := fun i => by simp
  ev := fun i => by exact spec_sq _
  re := fun i => by unfold spec; split <;> simp [Review207.Scalar216.theta, Real.sqrt_nonneg]
  im := fun i => by unfold spec; split <;> simp [Review207.Scalar216.theta, Real.sqrt_nonneg]
  L := J.ι
  fin := J.fin
  τ := Equiv.refl _
  U := fun _ _ => 1
  X := fun t j => J.X t j 1
  Y := fun t j => J.Y t j n
  line := fun j => ae_of_all _ (fun _ => by simp)
  B := fun k => Fin (H.dim k)
  fb := fun _ => inferInstance
  ρ := fun _ => Equiv.refl _
  a := fun k i => psiQ k (H.form k i) 1 1
  b := fun k i => psiQ k (H.form k i) (TwoCusps.chart q true) n
  v := fun _ _ => 1
  weight := fun k i => by simp

theorem equivalence : PositiveR37.Law ↔ Lemma18.Available := by
  refine ⟨PositiveR37.printed, fun h q _ n hn f hf => ?_⟩
  obtain ⟨C,H,J,hh,e⟩ := h q n hn f hf
  exact ⟨plain C H hh J,(PositiveR37.aligned (plain (n:=n) C H hh J) f).mpr e⟩

#print axioms equivalence
end AlignR37
end R37
end GoldbachBelowTwo.Hydra051.Independent
