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
namespace R15
open R14
open R13
open R12
open R9 R10 R11
open R7 R7.Published
open R6 R6.Sources R6.Page Article4 Article5 FullTest

namespace Coeff
open GoldbachBelowTwo.External.Zhu.A10.CuspPair
open GoldbachBelowTwo.Spectral.R1
open Reverse64.Phase
open R11.Pull R11.H17

theorem read_linear {ι : Type} [Fintype ι] {a : ℝ} {g : ℍ → ℂ} {t : ℂ} {r : ℤ → ℂ}
    (ha : 0 < a) (ht : 1/4+t^2=(a:ℂ))
    (hg : B9.Fourier t r g) (F : ι → ℍ → ℂ) (R : ι → ℤ → ℂ)
    (hf : ∀ i, B9.Fourier t (R i) (F i)) (w : ι → ℂ)
    (eq : ∀ z, g z = ∑ i, w i * F i z)
    (m : ℤ) (hm : m ≠ 0) : r m = ∑ i, w i * R i m := by
  obtain ⟨y, hy, hw⟩ := R9.F11.nonzero ha hm
  let A := mode150 a r y
  let B := fun k => ∑ i, w i * mode150 a (R i) y k
  let v := fun x => g (hpt x y hy)
  have bnd (x : ℝ) : HasSum (fun k => B k * eAdd ((k:ℝ)*x)) (v x) := by
    have h := hasSum_sum (s := Finset.univ) (f := fun i k =>
        w i * (mode150 a (R i) y k * eAdd ((k:ℝ)*x)))
        (a := fun i => w i * F i (hpt x y hy))
        (fun i _ => (ordinary ha ht (hf i) hy x).mul_left (w i))
    simp only [v,eq]
    simpa only [B,Finset.sum_mul,mul_assoc] using h
  have h₁ := extract (a:=A) (v:=v) (fun x _ => ordinary ha ht hg hy x) m
  have h₂ := extract (a:=B) (v:=v) (fun x _ => bnd x) m
  apply mul_right_cancel₀ hw
  simpa only [A,B,mode150,ite_eq_right hm,Finset.sum_mul,mul_assoc,R9.radial] using h₁.symm.trans h₂

variable {q : ℕ} [NeZero q] (C : Spatial.CuspBasis q) {a : ℝ}

theorem W_linear [Fintype (Block C a)] (i : Block C a) (w : Block C a → ℂ)
    (e : ∀ z, C.form i (fricke q (NeZero.pos q) • z) = ∑ j, w j * C.form j z)
    (m : ℤ) (hm : m ≠ 0) :
    C.rows.level.S.F.rhoW i (fricke q (NeZero.pos q)) m =
      ∑ j, w j * C.rows.level.S.F.rhoW j 1 m := by
  let L := C.rows.level
  have E : L.S.F.ev = C.ev := (at_level C.rows.catalogue.data).choose_spec.1
  have E' : L.S.F.form = C.form := (at_level C.rows.catalogue.data).choose_spec.2
  have ev (j : Block C a) : L.S.F.ev j = a := (congrFun E j).trans j.property
  have ts (j : Block C a) : L.S.t j = spec a :=
    (congrFun L.branch j).trans (congrArg spec (ev j))
  have ha : 0 < L.S.F.ev i := L.S.rows.positive i
  rw [ev i] at ha
  have ht : 1/4 + (L.S.t i)^2 = (L.S.F.ev i : ℂ) := L.S.eig i
  rw [ev i,ts i] at ht
  have hf (j : Block C a) (σ : SL2R) (h : IsScalingMatrix q σ) :
      B9.Fourier (spec a) (L.S.F.rhoW j σ) (fun z => C.form j (σ • z)) := by
    rw [← ts j, ← E']
    exact L.spatial σ h j
  apply read_linear ha ht (hf i _ (B7.scalingW (NeZero.pos q)))
    (fun j : Block C a => C.form j) (fun j => L.S.F.rhoW j 1) _ w e m hm
  exact fun j => by simpa only [one_smul] using hf j 1 (charts (NeZero.pos q)).1

theorem scaled [Fintype (Block C a)] (i : Block C a) (w : Block C a → ℂ)
    (e : ∀ z, C.form i (fricke q (NeZero.pos q) • z) = ∑ j, w j * C.form j z)
    (n : ℕ) :
    C.rows.coeff (fricke q (NeZero.pos q)) i n =
      ∑ j, w j * C.rows.coeff 1 j n := by
  by_cases h : n = 0
  · simp [Spatial.Roster.coeff, Spatial.priceCoeff,h]
  simp only [Spatial.Roster.coeff, Spatial.priceCoeff, W_linear C i w e _ (Int.natCast_ne_zero.mpr h),
    Finset.sum_mul,mul_assoc]

#print axioms read_linear
#print axioms W_linear
#print axioms scaled
end Coeff
end R15
end GoldbachBelowTwo.Hydra051.Independent
