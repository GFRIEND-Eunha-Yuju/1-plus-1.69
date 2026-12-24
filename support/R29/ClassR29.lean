import Z29U28
import FanR29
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
namespace ClassR29
open R18.ClassicalTrace FanR29 R13.J01 R22.Cast22
attribute [local instance] Incident.fin
variable {q : ℕ} [NeZero q] {J : Incident q} {σ B C : SL2R}
theorem unit (hs : IsScalingMatrix q σ) (hu : ent B 1 0 = 0) (hd : dil B = 1)
    {m : ℤ} (hm : R13.J01.shift B = m) : InGamma0 q (σ * B * σ⁻¹) := by
  rw [dil_eq_div hu,div_eq_iff (lower_right_ne_zero hu),one_mul] at hd
  rw [R13.J01.shift,div_eq_iff (lower_right_ne_zero hu)] at hm
  have h : ent B 0 0 * ent B 1 1 - ent B 0 1 * ent B 1 0 = 1 := by
    simpa only [Matrix.det_fin_two, ent] using B.property
  rw [hu,mul_zero,sub_zero,hd,← sq] at h
  apply ((hs B).mpr ?_).2
  rcases sq_eq_one_iff.mp h with t|t
  · exact ⟨m,hu,by rw [hm,t,mul_one],Or.inl ⟨hd.trans t,t⟩⟩
  · exact ⟨-m,hu,by rw [hm,t,Int.cast_neg,mul_neg_one],Or.inr ⟨hd.trans t,t⟩⟩

theorem ratio (hB : ent B 1 0 = 0) (hC : ent C 1 0 = 0) (h : dil B = dil C) :
    dil (B * C⁻¹) = 1 ∧ R13.J01.shift (B * C⁻¹) = R13.J01.shift B - R13.J01.shift C := by
  have hn := (dil_pos hC).ne'
  rw [dil_mul hB (upper_inv hC),dil_inv hC,shift_mul hB (upper_inv hC),shift_inv hC,h]
  exact ⟨mul_inv_cancel₀ hn,by field_simp; ring⟩

theorem equiv (hs : IsScalingMatrix q σ) (hB : ent B 1 0 = 0) (hC : ent C 1 0 = 0)
    (h : dil B = dil C) {m : ℤ} (hm : R13.J01.shift B - R13.J01.shift C = m) :
    InGamma0 q ((σ * B) * (σ * C)⁻¹) := by
  obtain ⟨hd,he⟩ := ratio hB hC h
  simpa only [mul_inv_rev,mul_assoc] using
    unit hs (upper_mul hB (upper_inv hC)) hd (he.trans hm)

theorem back (hB : ent B 1 0 = 0) (hC : ent C 1 0 = 0) (h : dil C = 1) :
    R13.J01.shift (B⁻¹ * C * B) = (dil B)⁻¹ * R13.J01.shift C := by
  rw [shift_mul (upper_mul (upper_inv hB) hC) hB,shift_mul (upper_inv hB) hC,
      dil_mul (upper_inv hB) hC,dil_inv hB,shift_inv hB,h]
  ring
#print axioms unit
#print axioms ratio
#print axioms equiv
#print axioms back
end ClassR29
end R29
end GoldbachBelowTwo.Hydra051.Independent
