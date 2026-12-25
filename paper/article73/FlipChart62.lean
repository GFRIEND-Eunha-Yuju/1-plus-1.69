import Action62
import MaaFlip62
import HolFlip62
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
noncomputable section
open scoped UpperHalfPlane MatrixGroups Classical
open GoldbachBelowTwo.V7Port.Spectral Audit236
open Review207.Budget.Fold.Journal.Book (Weights)
open Review200.PrintedRaw (fricke)
namespace GoldbachBelowTwo.Hydra051.FlipChart62
variable {q : ℕ} {F : Maa} {K : HolData}

/-- No new basis or Fourier coefficient is requested at the other cusp.
The starting basis need not be Hecke diagonal. This lemma is an optional
Fricke-eigenframe route; those signs are not conclusions of BasisAt. -/
theorem chart (hq : 0 < q) (base : (table F K).BasisAt q)
    (ei : Expansion F 1) (pe : Petersson (areaAt q) q K)
    (ms : ∀ i, ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧ ∀ z : ℍ,
       F.form i ((fricke q hq)⁻¹ • z) = ε * F.form i z)
    (hs : ∀ (k : Weights false) (i : Fin (K.dim k.val)), ∃ ε : ℂ,
       (ε = 1 ∨ ε = -1) ∧
       slashH ((fricke q hq)⁻¹) k.val (K.form k.val i) = ε • K.form k.val i) :
    Joint41.Chart q F K := by
  exact Action62.chart hq base ei pe (MaaFlip62.basis hq base ms (Action62.holMate hq K))
    (HolFlip62.petersson_flip hq pe hs)

#print axioms chart
end GoldbachBelowTwo.Hydra051.FlipChart62
