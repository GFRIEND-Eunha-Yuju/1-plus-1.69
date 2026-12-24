import Proportional9
import Bessel9
import F07
import F08
import F09
import F11
import F12
import F13
import F14
import F18
import F20
import Slice9
import Finish8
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
namespace R9
open R7 R7.Published
open R6 R6.Sources R6.Page Article4 Article5 FullTest


namespace Spatial
variable {a : ℝ} {F : ℂ → ℂ} {n : ℤ}
theorem ode (d : ModeData a F) (n : ℤ) : ODE (pot a n) (slice F n) :=
  Slice.equation d (F07.vertical d n) (fun _ hy => F08.horizontal d n hy)
theorem factor (d : ModeData a F) (ha : 0 < a) (hn : n ≠ 0) :
   ∃ c : ℂ, ∀ y : ℝ, 0 < y → slice F n y = c * radial a n y := by
  have hv := ode d n
  have hw := Radial.equation_row ha hn
  obtain ⟨W,he⟩ := F20.wronskian hv hw
  have hz := Radial.coeff_zero hv hw (F14.slice_bound d n) (Radial.pot_bound a n) (F12.decay ha hn) he
  exact Radial.proportional (Radial.pot_cont a n) hv hw (fun y hy => (he y hy).trans hz) (F11.nonzero ha hn)
theorem fourier {f : ℍ → ℂ} (d : ModeData a (f ∘ UpperHalfPlane.ofComplex)) (ha : 0 < a) :
   ∃ r : ℤ → ℂ, B9.Fourier (spec a) r f := by
  have terms (n : ℤ) : ∃ c : ℂ, n ≠ 0 → ∀ y : ℝ, 0 < y →
      slice (f ∘ UpperHalfPlane.ofComplex) n y = c * radial a n y := by
    by_cases hn : n = 0
    · exact ⟨0,fun e => False.elim (e hn)⟩
    obtain ⟨c,h⟩ := factor d ha hn
    exact ⟨c,fun _ => h⟩
  choose r h using terms
  exact ⟨r,F13.reconstruct a r f d h⟩
structure Eigen (q : ℕ) (a : ℝ) (f : ℍ → ℂ) : Prop where
  eig : SmoothEigen a (f ∘ UpperHalfPlane.ofComplex)
  inv : R6.Invar q f
  bound : ∃ B : ℝ, ∀ z : ℍ, ‖f z‖ ≤ B
  mean : ∀ i : IndexB q, ∀ y : ℝ, ∀ hy : 0 < y, (∫ x in (0:ℝ)..1, f (chart i • hpt x y hy)) = 0
theorem row {q : ℕ} [NeZero q] {f : ℍ → ℂ} (ha : 0 < a) (w : Eigen q a f) : FourierRow q a f := by
  refine ⟨w.eig.sm,w.inv,w.eig.eig,?_⟩
  intro i
  let G := fun z : ℍ => f (chart i • z)
  have sm : SmoothEigen a (G ∘ UpperHalfPlane.ofComplex) := by
    have e := F09.move w.eig (chart i)
    simpa [G,Function.comp_def] using e
  obtain ⟨M,m⟩ := w.bound
  have d : ModeData a (G ∘ UpperHalfPlane.ofComplex) :=
    ⟨sm,F18.periodic f q w.inv i,⟨M,fun x y hy => m _⟩,F18.mean f i (w.mean i)⟩
  obtain ⟨r,t⟩ := fourier d ha
  exact ⟨_,r,spec_sq _,t⟩
#print axioms factor
#print axioms fourier
#print axioms row
end Spatial

end R9
end GoldbachBelowTwo.Hydra051.Independent
