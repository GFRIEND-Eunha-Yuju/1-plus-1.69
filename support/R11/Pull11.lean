import H05
import H06
import Iff10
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
namespace R11
open R9 R10
open R7 R7.Published
open R6 R6.Sources R6.Page Article4 Article5 FullTest

namespace Pull
variable {p : ℕ} {a : ℝ} {g : ℍ → ℂ} {t : ℂ} {r : ℤ → ℂ}
def branch (q p : ℕ) (hp : 0 < p) (g : ℍ → ℂ) (z : ℍ) :=
  H05.U p hp g z + if p ∣ q then 0 else H06.lower p hp g z

def moved (q p : ℕ) (r : ℤ → ℂ) (m : ℤ) :=
  (Real.sqrt p : ℂ) * r (p*m) + if p ∣ q then 0 else H06.lowerCoeff p r m

theorem ordinary (ha : 0 < a) (ht : 1/4+t^2=(a:ℂ)) (hg : B9.Fourier t r g)
    {y : ℝ} (hy : 0 < y) (x : ℝ) :
    HasSum (fun m : ℤ => mode150 a r y m * eAdd ((m:ℝ)*x)) (g (hpt x y hy)) := by
  have hs := B9.sym_of_fourier ht hg
  have h := (hs y hy).hasSum (hs.abs ha hy) x
  simp only [sub_zero] at h
  exact h

theorem transform (q : ℕ) (hp : 0 < p) (ha : 0 < a) (ht : 1/4+t^2=(a:ℂ))
    (hg : B9.Fourier t r g) {y : ℝ} (hy : 0 < y) (x : ℝ) :
    HasSum (fun m : ℤ => mode150 a (moved q p r) y m * eAdd ((m:ℝ)*x))
      (branch q p hp g (hpt x y hy)) := by
  have u := ordinary ha ht (H05.fourier_U hp ha ht hg) hy x
  by_cases d : p ∣ q
  · have h : moved q p r = fun m => (Real.sqrt p : ℂ) * r (p*m) := by
      ext m
      simp [moved,d]
    simpa only [branch,h,d,ite_true,add_zero] using u
  · simp only [branch,d,ite_false]
    refine (u.add (H06.hasSum_mode_lower hp ha ht hg hy x)).congr_fun fun m => ?_
    by_cases e : m = 0 <;> simp [mode150,moved,d,e,add_mul]

theorem identify {ι : Type} [Fintype ι] (q : ℕ) (hp : 0 < p)
    (ha : 0 < a) (ht : 1/4+t^2=(a:ℂ))
    (hg : B9.Fourier t r g) (F : ι → ℍ → ℂ) (R : ι → ℤ → ℂ)
    (hf : ∀ i, B9.Fourier t (R i) (F i)) (w : ι → ℂ)
    (eq : ∀ z, branch q p hp g z = ∑ i, w i * F i z)
    (m : ℤ) (hm : m ≠ 0) :
    moved q p r m = ∑ i, w i * R i m := by
  obtain ⟨y, hy, hw⟩ := R9.F11.nonzero ha hm
  let A := mode150 a (moved q p r) y
  let B := fun k => ∑ i, w i * mode150 a (R i) y k
  let v := fun x => branch q p hp g (hpt x y hy)
  have bnd (x : ℝ) : HasSum (fun k : ℤ => B k * eAdd ((k:ℝ)*x)) (v x) := by
    have h := hasSum_sum (s := Finset.univ) (f := fun i k =>
        w i * (mode150 a (R i) y k * eAdd ((k:ℝ)*x)))
        (a := fun i => w i * F i (hpt x y hy))
        (fun i _ => (ordinary ha ht (hf i) hy x).mul_left (w i))
    simp only [v,eq]
    simpa only [B,Finset.sum_mul,mul_assoc] using h
  have h₁ := extract (a:=A) (v:=v) (fun x _ => transform q hp ha ht hg hy x) m
  have h₂ := extract (a:=B) (v:=v) (fun x _ => bnd x) m
  apply mul_right_cancel₀ hw
  simpa only [A,B,mode150,ite_eq_right hm,Finset.sum_mul,mul_assoc,R9.radial] using h₁.symm.trans h₂

#print axioms identify
end Pull
end R11
end GoldbachBelowTwo.Hydra051.Independent
