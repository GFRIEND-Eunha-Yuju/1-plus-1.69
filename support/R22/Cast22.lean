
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
namespace R22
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
namespace Cast22
open Matrix.SpecialLinearGroup CongruenceSubgroup

abbrev liftZ : SL(2,ℤ) →* SL2R := Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ)

theorem lift_action (g : SL(2,ℤ)) (z : ℍ) : liftZ g • z = g • z := by rfl

theorem entry (g : SL(2,ℤ)) (i j : Fin 2) : ent (liftZ g) i j = (g i j : ℝ) := rfl

theorem to_real {q : ℕ} {g : SL(2,ℤ)} (h : g ∈ Gamma0 q) : InGamma0 q (liftZ g) := by
  refine ⟨g.1,entry g,?_⟩
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (Gamma0_mem.mp h)

theorem of_real {q : ℕ} {g : SL2R} (h : InGamma0 q g) :
    ∃ d : SL(2,ℤ), d ∈ Gamma0 q ∧ liftZ d = g := by
  obtain ⟨M,e,w⟩ := h
  have hd : Matrix.det (n := Fin 2) M = 1 := by
    have a := g.det_coe
    rw [Matrix.det_fin_two] at a ⊢
    change ent g 0 0 * ent g 1 1 - ent g 0 1 * ent g 1 0 = 1 at a
    simp only [e] at a
    exact_mod_cast a
  refine ⟨⟨M,hd⟩,Gamma0_mem.mpr ?_,?_⟩
  · exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr w
  · exact Matrix.SpecialLinearGroup.ext _ _ (fun i j => (e i j).symm)

theorem neg_one_mem (q : ℕ) : (-1 : SL(2,ℤ)) ∈ Gamma0 q := by
  rw [Gamma0_mem]; simp

#print axioms lift_action
#print axioms to_real
#print axioms of_real
#print axioms neg_one_mem
end Cast22
end R22
end GoldbachBelowTwo.Hydra051.Independent
