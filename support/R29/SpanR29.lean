import ClassR29
import Z29U45
import Z29U46
import Z29U48
import Z29U49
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
namespace SpanR29
open R18.ClassicalTrace FanR29 R13.J01 R22.Cast22
attribute [local instance] Incident.fin
variable {q : ℕ} [NeZero q] {J : Incident q} {σ B C : SL2R}
structure Seed (σ : SL2R) where
  base : SL(2,ℤ)
  n : ℕ
  pos : 0 < n
  up : ent (σ⁻¹ * liftZ base) 1 0 = 0
  width : dil (σ⁻¹ * liftZ base) = (n:ℝ)⁻¹

theorem seed (hs : IsScalingMatrix q σ) : Nonempty (Seed σ) := by
  obtain ⟨g,hg⟩ := Lemma45.integral_cusp hs
  obtain ⟨t,ht,hd,hh,hΓ⟩ := Lemma48.gen hs 1
  obtain ⟨i,_,hi⟩ := of_real hΓ
  let B := σ⁻¹ * liftZ g
  have hB : ent B 1 0 = 0 := hg
  have hg' : liftZ (g⁻¹ * i * g) = B⁻¹ * t * B := by
    rw [map_mul,map_mul,map_inv,hi]
    simp only [B,mul_inv_rev,inv_inv,mul_assoc]
  obtain ⟨_,m,hm⟩ := Lemma46.upper_lattice (upper_mul (upper_mul (upper_inv hB) ht) hB)
    ⟨_,hg'⟩
  rw [ClassR29.back hB ht hd,hh,Int.cast_one,mul_one] at hm
  have hp : (0:ℝ) < m := hm ▸ inv_pos.mpr (dil_pos hB)
  have hm' : 0 < m := by exact_mod_cast hp
  refine ⟨⟨g,m.toNat,by omega,hg,?_⟩⟩
  change dil B = _
  have e : (m.toNat:ℝ) = (m:ℝ) := by exact_mod_cast Int.toNat_of_nonneg hm'.le
  rw [e,← hm,inv_inv]

variable (s : Seed σ)
def V (s : Seed σ) := σ⁻¹ * liftZ s.base
def c (s : Seed σ) := R13.J01.shift (V s)
def W (s : Seed σ) (k : Fin s.n) := s.base * (Lemma49.translate k.val).choose
def U (s : Seed σ) (k : Fin s.n) := σ⁻¹ * liftZ (W s k)

theorem data (k : Fin s.n) : ent (U s k) 1 0 = 0 ∧ dil (U s k) = (s.n:ℝ)⁻¹ ∧
    R13.J01.shift (U s k) = c s + (k.val:ℝ)/s.n := by
  obtain ⟨ht,hd,hh⟩ := (Lemma49.translate k.val).choose_spec
  unfold U W
  rw [map_mul,← mul_assoc]
  refine ⟨upper_mul s.up ht,?_,?_⟩
  · rw [dil_mul s.up ht,s.width,hd,mul_one]
  · rw [shift_mul s.up ht,s.width,hh,Int.cast_natCast]
    unfold c V
    ring
#print axioms seed
#print axioms data
end SpanR29
end R29
end GoldbachBelowTwo.Hydra051.Independent
