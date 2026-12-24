import Null22
import T24
import T25
import Unfold17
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
namespace Select22
open Review208 Cast22 Atom22 Null22 R17.Orbital
variable {q : ℕ} [NeZero q]

abbrev Pos (q : ℕ) [NeZero q] := ↥((exceptional q)ᶜ : Set (Left q))

def key (r : Orbital.Reps q true) : Left q := Quotient.mk
    (parabolicRel (Period21.valid (q := q) false)) ⟨r.val,r.property.1⟩

theorem key_iff (r : Orbital.Reps q true) (g : GammaAt q) :
    Quotient.mk (parabolicRel (Period21.valid (q := q) false)) g = key r ↔
      ent (g.val * r.val⁻¹) 1 0 = 0 := by
  unfold key
  rw [J08.coset_mk_eq_iff]
  simp [Period21.chart,TwoCusps.chart]

theorem key_nonzero (r : Orbital.Reps q true) : key r ∈ (exceptional q)ᶜ := by
  have a : ent (r.val * (key r).out.val⁻¹) 1 0 = 0 := by
    have t := (J08.coset_mk_eq_iff (Period21.valid (q := q) false)
      ⟨r.val,r.property.1⟩ (key r).out).mp (Quotient.out_eq (key r)).symm
    simpa [Period21.chart,TwoCusps.chart] using t
  intro hz
  have hc : ent (realM (key r)) 1 0 = 0 := hz
  have e : ent (r.val * TwoCusps.chart q true) 1 0 = 0 := by
    rw [show r.val * TwoCusps.chart q true =
        (r.val * (key r).out.val⁻¹) * realM (key r) by
          unfold realM; simp [TwoCusps.chart,← mul_assoc]]
    generalize r.val * (key r).out.val⁻¹ = u at a ⊢
    generalize realM (key r) = v at hc ⊢
    change u.val 1 0 = 0 at a
    change v.val 1 0 = 0 at hc
    simp [ent,Matrix.SpecialLinearGroup.coe_mul,Matrix.mul_apply,Fin.sum_univ_two,a,hc]
  exact r.property.2.1.ne' e

def choose (r : Orbital.Reps q true) : Pos q := ⟨key r,key_nonzero r⟩

theorem bij (q : ℕ) [NeZero q] : Function.Bijective (choose (q := q)) := by
  constructor
  · intro r s h
    apply Piece24.equal_reps
    exact (key_iff s ⟨r.val,r.property.1⟩).mp (congrArg Subtype.val h)
  · rintro ⟨i,hi⟩
    have hc : ent (i.out.val * TwoCusps.chart q true) 1 0 ≠ 0 := hi
    obtain ⟨r,e⟩ := Piece25.positive_rep i.out.property hc
    exact ⟨r,Subtype.ext (((key_iff r i.out).mpr e).symm.trans (Quotient.out_eq i))⟩

def index (q : ℕ) [NeZero q] : Orbital.Reps q true ≃ Pos q :=
  Equiv.ofBijective _ (bij q)

set_option maxHeartbeats 360000 in
theorem value (r : Orbital.Reps q true) (n : ℕ) (F H : ℝ → ℂ) (z : ℍ) :
    Atom22.atom n F H (realM (index q r).val) z =
      Atom22.atom n F H (r.val * TwoCusps.chart q true) z := by
  let v : GammaAt q := ⟨r.val,r.property.1⟩
  have a := Cell29.G_eq_out (Period21.valid (q := q) false) (Period21.shape F 1 false)
    (Kuz.signed false 1) (TwoCusps.chart q true • z) v (index q r).val rfl
  unfold Atom22.atom
  rw [realM,mul_smul,mul_smul]
  have e : (Period21.chart q false)⁻¹ = 1 := inv_one
  rw [e,one_mul,one_mul] at a
  dsimp only [v] at a
  exact congrArg (fun w : ℂ => w *
    conj (Cell29.G (Period21.shape H n true) (Kuz.signed true n) z)) a.symm
#print axioms key_nonzero
#print axioms bij
#print axioms value
end Select22
end R22
end GoldbachBelowTwo.Hydra051.Independent
