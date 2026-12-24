import PrincipalR26
import LocalBoundR26
import WideR26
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
namespace R26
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
namespace ColumnR26
open FourierR26
open R18.ClassicalTrace
attribute [local instance] Incident.fin Packet24.finite_area
variable {q : ℕ} [NeZero q] {A : Frame q true} {ι : Type} [Fintype ι] {S T : Set ℝ}
open LocalBoundR26
variable {ν : Measure ℍ} [SFinite ν] {U V : ℝ → ℍ → ℂ} {f g : ℝ → ℂ}
structure Column (S : Set ℝ) (ν : Measure ℍ) (U : ℝ → ℍ → ℂ) : Prop where
  meas : AEStronglyMeasurable (Function.uncurry U) ((volume.restrict S).prod ν)
  l2 : ∀ᵐ t ∂volume.restrict S, MemLp (U t) 2 ν
  bound : ∃ B : ℝ, ∀ᵐ t ∂volume.restrict S, (∫ z, ‖U t z‖^2 ∂ν) ≤ B
def W (U : ℝ → ℍ → ℂ) (f : ℝ → ℂ) (t : ℝ) (z : ℍ) := f t * U t z
def col (S : Set ℝ) (U : ℝ → ℍ → ℂ) (f : ℝ → ℂ) (z : ℍ) := ∫ t in S, W U f t z

theorem weight (hs : SpectrumR25.segment S) (h : Column S ν U) (hf : MemLp f 2 (volume.restrict S)) :
    MemLp (Function.uncurry (W U f)) 2 ((volume.restrict S).prod ν) := by
  let := PrincipalR26.finite hs
  obtain ⟨B,hB⟩ := h.bound
  exact WideR26.Lemma15.weight_l2 _ _ U h.meas h.l2 B hB f hf

theorem col_mem (hs : SpectrumR25.segment S) (h : Column S ν U) (hf : MemLp f 2 (volume.restrict S)) :
    MemLp (col S U f) 2 ν := by
  let := PrincipalR26.finite hs
  exact WideR26.Lemma14.synth_l2 _ _ _ (weight hs h hf)

theorem pair (hs : SpectrumR25.segment S) (hu : Column S ν U) (hv : Column S ν V)
    (hf : MemLp f 2 (volume.restrict S)) (hg : MemLp g 2 (volume.restrict S))
    {K : ℝ × ℝ → ℂ}
    (hms : ∀ᵐ p ∂sqμ S, (∫ z, U p.1 z * conj (V p.2 z) ∂ν) = K p) :
    (∫ z, col S U f z * conj (col S V g z) ∂ν) = ∫ p, tensor f g K p ∂sqμ S := by
  let := PrincipalR26.finite hs
  refine (WideR26.Lemma17.gram _ _ (W U f) (W V g)
    (WideR26.Lemma13.triple _ _ _ _ (weight hs hu hf) (weight hs hv hg))).trans ?_
  apply integral_congr_ae
  filter_upwards [hms] with p hp
  unfold tensor W
  rw [← hp, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  rw [map_mul]
  ring

theorem orth (hs : SpectrumR25.segment S) (hu : Column S ν U) (hf : MemLp f 2 (volume.restrict S))
    (Y : ℍ → ℂ) (hy : MemLp Y 2 ν)
    (ho : ∀ᵐ t ∂volume.restrict S, (∫ z, U t z * conj (Y z) ∂ν) = 0) :
    (∫ z, Y z * conj (col S U f z) ∂ν) = 0 := by
  let := PrincipalR26.finite hs
  apply WideR26.Lemma16.row_orth _ _ (W U f) (weight hs hu hf) _ hy
  filter_upwards [ho] with t ht
  simp_rw [W, mul_assoc, integral_const_mul, ht, mul_zero]

#print axioms weight
#print axioms col_mem
#print axioms pair
#print axioms orth
end ColumnR26
end R26
end GoldbachBelowTwo.Hydra051.Independent
