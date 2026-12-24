import I15
import I16
import I21
import ExactHecke58
import I22
import Bad12
import Forum11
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
namespace R12
open R9 R10 R11
open R7 R7.Published
open R6 R6.Sources R6.Page Article4 Article5 FullTest

namespace Hol
open scoped ModularForm
variable {q p : ℕ} [NeZero q] {k : ℤ} {f g : ℍ → ℂ}
theorem closed (hp : p.Prime) (hf : IsHoloCuspForm q k f) :
    IsHoloCuspForm q k (heckeOp k q p f) := by
  by_cases d : p ∣ q
  · exact I16.closed_bad hp d hf
  have hc := hp.coprime_iff_not_dvd.mpr d
  obtain ⟨u⟩ := Hecke58.sheets (NeZero.pos q) hp hc
  exact u.closed hp hc hf

theorem twin (hp : p.Prime) (hf : IsHoloCuspForm q k f) :
    IsHoloCuspForm q k ((heckeOp k q p (f ∣[k] I21.W q)) ∣[k] I21.W q) :=
  I21.fricke_hol (closed hp (I21.fricke_hol hf))


variable {H : HolData} {w : ℕ}
theorem atW (q : ℕ) [NeZero q] (w : ℕ) (f : ℍ → ℂ) :
    (f ∣[(w:ℤ)] I21.W q) = slashH (fricke q (NeZero.pos q)) w f :=
  slash_as_translate f _ w

theorem atI (w : ℕ) (f : ℍ → ℂ) : slashH 1 w f = f := by
  rw [← slash_as_translate]
  simp

theorem conjugate (hp : p.Prime) (hf : IsHoloCuspForm q w f) :
    IsHoloCuspForm q w (slashH (fricke q (NeZero.pos q)) w
       (heckeOp w q p (slashH (fricke q (NeZero.pos q)) w f))) := by
  simpa only [atW] using twin hp hf

theorem twice (q : ℕ) [NeZero q] (hw : Even w) (f : ℍ → ℂ) :
    slashH (fricke q (NeZero.pos q)) w (slashH (fricke q (NeZero.pos q)) w f) = f := by
  rw [← atW, ← atW]
  exact I21.fricke_twice q (by exact_mod_cast hw) f

omit [NeZero q] in
theorem scaled (hq : 0 < q) (hp : p.Prime) (hd : p ∣ q)
    (hf : IsHoloCuspForm q w f) (hg : IsHoloCuspForm q w g) :
    holInner (areaAt q) w
      ((Real.sqrt p : ℂ)⁻¹ • ∑ i : Fin p, slashH (H13.upper p hp.pos i) w f) g =
    holInner (areaAt q) w f
      ((Real.sqrt p : ℂ)⁻¹ • ∑ i : Fin p, slashH (H13.starBranch q p hp.pos i) w g) := by
  obtain ⟨e,h⟩ := Bad.paired hq hp.pos hd
  have eq (A : SL2R) (u : ℍ → ℂ) : (u ∣[(w : ℤ)] Matrix.SpecialLinearGroup.mapGL ℝ A) = slashH A w u :=
    slash_as_translate u A w
  simpa only [holInner,eq, Complex.ofReal_inv] using
    I22.paired_adjoint_scaled (Real.sqrt p)⁻¹ hq
      (fun i => H13.upper p hp.pos i) (fun i => H13.starBranch q p hp.pos i) e h hf hg

theorem symm (q w : ℕ) (f g : ℍ → ℂ) :
    conj (holInner (areaAt q) w f g) = holInner (areaAt q) w g f := by
  unfold holInner
  rw [← integral_conj]
  exact integral_congr_ae (Eventually.of_forall fun z =>
    (UpperHalfPlane.petersson_symm w f g z).symm)

#print axioms closed
#print axioms twin
#print axioms atI
#print axioms conjugate
#print axioms twice
#print axioms scaled
#print axioms symm
end Hol
end R12
end GoldbachBelowTwo.Hydra051.Independent
