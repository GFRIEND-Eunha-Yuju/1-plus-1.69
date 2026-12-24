import Bad12
import Preserve12
import Dual12
import I05
import I06
import I08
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

namespace Action
open H17
variable {q p : ℕ} [NeZero q]
def W (q : ℕ) [NeZero q] (z : ℍ) := fricke q (NeZero.pos q) • z

theorem twice (z : ℍ) : W q (W q z) = z := I06.fricke_smul_twice (NeZero.pos q) z

theorem twin (hp : p.Prime) {κ : ℂ} {f : ℍ → ℂ} (hf : IsMaassCuspForm q κ f) :
    IsMaassCuspForm q κ (fun z => Pull.branch q p hp.pos (f ∘ W q) (W q z)) :=
  I08.fricke_maass (NeZero.pos q) (maass hp (I08.fricke_maass (NeZero.pos q) hf))

def PairLaw (q p : ℕ) [NeZero q] (hp : 0 < p) : Prop :=
  ∀ {κ τ : ℂ} {f g : ℍ → ℂ}, IsMaassCuspForm q κ f → IsMaassCuspForm q τ g →
    (∫ z, Pull.branch q p hp f z * conj (g z) ∂areaAt q) =
      ∫ z, f z * conj (Pull.branch q p hp (g ∘ W q) (W q z)) ∂areaAt q

theorem pair_bad (hp : p.Prime) (d : p ∣ q) : PairLaw q p hp.pos := by
  intro κ τ f g hf hg
  simp_rw [I01.branch_eq_heckeOp hp]
  exact Bad.adjoint (NeZero.pos q) hp d hf hg

theorem pair_good (hp : p.Prime) (d : ¬ p ∣ q)
    (comm : ∀ g, R6.Invar q g → ∀ z, heckeOp 0 q p (g ∘ W q) z = heckeOp 0 q p g (W q z)) :
    PairLaw q p hp.pos := by
  intro κ τ f g hf hg
  simp_rw [I01.branch_eq_heckeOp hp,comm g hg.invariant,twice]
  exact Good.self (NeZero.pos q) hp (hp.coprime_iff_not_dvd.mpr d) hf hg

theorem block (C : Spatial.CuspBasis q)
    (convert : ∀ {a : ℝ} {g : ℍ → ℂ}, 0 < a → IsMaassCuspForm q (spec a) g → Spatial.Eigen q a g)
    (act : ∀ (p : ℕ) (hp : p.Prime), PairLaw q p hp.pos) : Pull.Operator C := by
  intro p hp a
  let F : H17.Block C a → ℍ → ℂ := fun i => C.form i
  have hF (i : H17.Block C a) : IsMaassCuspForm q (spec a) (F i) := by
    have t := I05.maass (C.eig i)
    have e : C.ev i = a := i.property
    rw [e] at t
    exact t
  have ha (i : H17.Block C a) : 0 < a := (show C.ev i = a from i.property) ▸ C.positive i
  have E : C.rows.level.S.F.form = C.form :=
    (at_level C.rows.catalogue.data).choose_spec.2
  have l (i : H17.Block C a) : Pull.wave C 1 i = F i := by
    funext z
    rw [Pull.wave, E, one_smul]
  have r (i : H17.Block C a) :
      Pull.wave C (fricke q (NeZero.pos q)) i = F i ∘ W q := by
    funext z
    rw [Pull.wave,E]
    rfl
  obtain ⟨A,e,d⟩ := Dual.synthesis (areaAt q) F (Pull.branch q p hp.pos) (W q) twice
    (fun i j => act p hp (hF i) (hF j))
    (fun i => I05.expansion C (convert (ha i) (maass hp (hF i))))
    (fun i => I05.expansion C (convert (ha i) (twin hp (hF i))))
  refine ⟨A,?_,?_⟩
  · simpa only [l] using e
  · simpa only [r,Function.comp_apply] using d

#print axioms pair_bad
#print axioms pair_good
#print axioms block
end Action
end R12
end GoldbachBelowTwo.Hydra051.Independent
