import SpanR29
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
namespace R29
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
namespace ModR29
open R18.ClassicalTrace FanR29 R13.J01 R22.Cast22
attribute [local instance] Incident.fin
variable {q : ℕ} [NeZero q] {J : Incident q} {σ B C : SL2R}
open SpanR29
variable (s : Seed σ)
theorem separate (hs : IsScalingMatrix q σ) (k j : Fin s.n)
    (h : InGamma0 q (liftZ (SpanR29.W s k * (SpanR29.W s j)⁻¹))) : k = j := by
  have hk := SpanR29.data s k
  have hj := SpanR29.data s j
  have ht : InGamma0 q (σ * (SpanR29.U s k * (SpanR29.U s j)⁻¹) * σ⁻¹) := by
    simpa only [SpanR29.U,map_mul,map_inv,mul_inv_rev,inv_inv,mul_assoc,
      mul_inv_cancel_left,mul_inv_cancel,mul_one] using h
  obtain ⟨m,hm⟩ := Lemma48.period hs (upper_mul hk.1 (upper_inv hj.1)) ht
  rw [(ClassR29.ratio hk.1 hj.1 (hk.2.1.trans hj.2.1.symm)).2,hk.2.2,hj.2.2] at hm
  refine Lemma49.factor_unique s.pos (m:=(k.val:ℤ)) (j:=0) (j':=m) ?_ ?_
  · simp
  · rw [Int.cast_natCast]
    linear_combination hm

theorem cover (hs : IsScalingMatrix q σ) {g : SL(2,ℤ)}
    (hu : ent (σ⁻¹ * liftZ g) 1 0 = 0) :
    ∃ k : Fin s.n, InGamma0 q (liftZ (g * (SpanR29.W s k)⁻¹)) := by
  let C := σ⁻¹ * liftZ g
  let A := (SpanR29.V s)⁻¹ * C
  have ht : ent A 1 0 = 0 := upper_mul (upper_inv s.up) hu
  have he : liftZ (s.base⁻¹ * g) = A := by
    simp only [A,SpanR29.V,C,map_mul,map_inv,mul_inv_rev,inv_inv,mul_assoc,mul_inv_cancel_left]
  obtain ⟨hd,m,hm⟩ := Lemma46.upper_lattice ht ⟨_,he⟩
  obtain ⟨k,j,hj⟩ := Lemma49.factor s.pos m
  have hv : C = SpanR29.V s * A := (mul_inv_cancel_left _ _).symm
  have hv' : ent (SpanR29.V s) 1 0 = 0 := s.up
  have hd' : dil (SpanR29.V s) = (s.n:ℝ)⁻¹ := s.width
  have hw : dil C = dil (SpanR29.U s k) := by
    rw [hv,dil_mul hv' ht,hd,mul_one,hd',(SpanR29.data s k).2.1]
  have hx : R13.J01.shift C - R13.J01.shift (SpanR29.U s k) = j := by
    rw [hv,shift_mul hv' ht,hm,hd',(SpanR29.data s k).2.2]
    unfold SpanR29.c SpanR29.V
    linear_combination hj
  have hz := ClassR29.equiv hs hu (SpanR29.data s k).1 hw hx
  refine ⟨k,?_⟩
  simpa only [SpanR29.U,map_mul,map_inv,mul_inv_cancel_left] using hz

#print axioms separate
#print axioms cover
end ModR29
end R29
end GoldbachBelowTwo.Hydra051.Independent
