import Atom22
import T16
import J08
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
namespace Null22
open Review208 Atom22
variable {q : ℕ} [NeZero q]

abbrev Left (q : ℕ) [NeZero q] := Cosets (Period21.valid (q := q) false)
def realM (i : Left q) := i.out.val * fricke q (NeZero.pos q)
def exceptional (q : ℕ) [NeZero q] : Set (Left q) := { i | ent (realM i) 1 0 = 0 }

theorem unique (i j : ↥(exceptional q)) : i = j := by
  have h : ent (realM i.val * (realM j.val)⁻¹) 1 0 = 0 := by
    have hi : (realM i.val).val 1 0 = 0 := i.property
    have hj : (realM j.val).val 1 0 = 0 := j.property
    simp [ent,Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv,
      Matrix.mul_apply,Fin.sum_univ_two,Matrix.adjugate_fin_two,hi,hj]
  apply Subtype.ext
  apply (J08.coset_eq_iff_out (Period21.valid (q := q) false) i.val j.val).mpr
  change ent ((1:SL2R)⁻¹ * i.val.out.val * j.val.out.val⁻¹ * 1) 1 0 = 0
  unfold realM at h
  rw [mul_inv_rev,← mul_assoc,mul_inv_cancel_right] at h
  simpa using h

def singular (q : ℕ) [NeZero q] (n : ℕ) (F H : ℝ → ℂ) (y x : ℝ) :=
  ∑' i : ↥(exceptional q), atom n F H (realM i.val) (Strip22.point x y)

theorem zero {n : ℕ} (hn : 0 < n) (F H : ℝ → ℂ) {y : ℝ} (hy : 0 < y) :
    Continuous (singular q n F H y) ∧
      (∫ x in Ico (0:ℝ) 1, singular q n F H y x) = 0 := by
  let h : Subsingleton ↥(exceptional q) := ⟨unique⟩
  cases isEmpty_or_nonempty ↥(exceptional q) with
  | inl he =>
    have ez : singular q n F H y = fun _ => 0 := by funext x;simp [singular]
    rw [ez];exact ⟨continuous_const, by simp⟩
  | inr hne =>
    obtain ⟨i⟩ := hne
    obtain ⟨g,hg,eg⟩ := Cast22.of_real i.val.out.property
    have m : realM i.val = (g:SL2R) * fricke q (NeZero.pos q) := by
      unfold realM
      rw [← eg]
    have hc : ent ((g:SL2R) * fricke q (NeZero.pos q)) 1 0 = 0 := m ▸
      (show ent (realM i.val) 1 0 = 0 from i.property)
    obtain ⟨k,hk⟩ := (Piece16.fricke_cZero (NeZero.pos q) g hg hc).2
    let f := fun a : ℝ => (Real.sqrt a:ℂ) * F (2*Real.pi*a)
    let g' := fun a : ℝ => (Real.sqrt a:ℂ) * H (2*Real.pi*n*a)
    have e : singular q n F H y =
        fun x => f y * g' y * eAdd (x + (k:ℝ)) * eAdd ((n:ℝ)*x) := by
      funext x
      unfold singular
      rw [tsum_eq_single i (fun j hj => False.elim (hj (Subsingleton.elim j i))),m,
        atom_eq,Atom22.prod,hk,UpperHalfPlane.vadd_im,UpperHalfPlane.vadd_re,
        (Atom22.coords hy x).1,(Atom22.coords hy x).2,add_comm (k:ℝ),Complex.ofReal_mul]
      dsimp only [f,g']
      ring
    rw [e]
    refine ⟨?_,Piece16.cZero_integral 1 one_pos n hn f g' y k⟩
    unfold eAdd
    fun_prop
#print axioms unique
#print axioms zero
end Null22
end R22
end GoldbachBelowTwo.Hydra051.Independent
