import EnergyR35
import Z35U10
import Z35U11
import Z35U12
import Z35U13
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
namespace PolyR35
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x
variable {q : ℕ} [NeZero q] {A : Frame q true} {J : Incident q}
open R28.FieldR28 R28.PartialR28 R28.PartsR28
set_option maxHeartbeats 490000
variable {F : FieldFn} {k : ℝ}

theorem osc (h : Smooth F) (pf : FieldR28.Periodic F) {t : ℝ} (ht : 0<t)
    (p : PDE F (t^2)) {A m : ℝ}
    (bd : ∀ u, 0 ≤ u → ∀ x ∈ Icc (0:ℝ) 1, ‖F u x‖ ≤ A * Real.exp (m*u)) :
    ∃ B : ℝ, ∀ u, 0 ≤ u → ∀ x ∈ Icc (0:ℝ) 1,
      Real.exp (u/2) * ‖F u x - ∫ y, F u y ∂CollarR26.dx‖ ≤ B := by
  obtain ⟨hh,hp,he,hm⟩ := Lemma10.centered h pf ht p
  obtain ⟨C,d,hb⟩ := Lemma11.bound h bd
  obtain ⟨B,T,hB⟩ := EnergyR35.uniform hh hp he hm hb
  exact Lemma12.patch hh hB

theorem small (J : Incident q)
    (bd : ∀ (j l : J.ι) (t : ℝ), ∃ A : ℝ, ∀ u, 0 ≤ u → ∀ x ∈ Icc (0:ℝ) 1,
      ‖Regular60.E (ExplicitR33.index J j) (EdgeR27.point J l x u) (spectral t)‖ ≤
        A * Real.exp (4*u)) : OscR33.Small J := by
  apply Lemma13.small J
  intro j
  filter_upwards [NoFrameR34.slab J j, ExplicitR33.agree J j] with t he ha ht l
  obtain ⟨hh,hp,hw⟩ := he ht l
  obtain ⟨A,hA⟩ := bd j l t
  refine osc hh hp ht hw (A:=A) (m:=4) ?_
  intro u hu x hx
  unfold WaveR28.lift EdgeR27.scaled
  rw [ha,norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le]
  exact le_trans (mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr (by linarith))) (hA u hu x hx)
#print axioms osc
#print axioms small
end PolyR35
end R35
end GoldbachBelowTwo.Hydra051.Independent
