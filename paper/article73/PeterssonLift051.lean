import Endpoint236
import JournalONB207
/- The first two external inputs here are the qualitative low-spectrum
   consequence of Weyl's law and orthogonality for distinct eigenvalues.
   No spectral model, injective L2 representative, span or projective
   reconstruction is an input. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
noncomputable section
open scoped UpperHalfPlane MatrixGroups Classical
open Finset GoldbachBelowTwo.V7Port.Spectral
open Review207.Budget.Fold.Journal Review207.Budget.Fold.Journal.Book
open Audit236
namespace GoldbachBelowTwo.Hydra051
variable {z : ℕ} {D : Family} {R : Finset SL(2,ℤ)}

def LowFinite (z : ℕ) : Prop := ∀ L : ℝ, ∃ W : Set (ℍ → ℂ), W.Finite ∧
  ∀ a : ℝ, 0 < a → a ≤ L → ∀ f, IsMaassCuspForm z (spec a) f →
    f ∈ Submodule.span ℂ W

def CrossOrthogonal (z : ℕ) : Prop := ∀ R : Finset SL(2,ℤ), Reps z R →
  ∀ a b : ℝ, 0 < a → 0 < b → b ≠ a → ∀ u v : ℍ → ℂ,
    IsMaassCuspForm z (spec a) u → IsMaassCuspForm z (spec b) v → pairing R u v = 0

theorem onb_independent (h : PeterssonONB z D) : LinearIndependent ℂ D.form := by
  obtain ⟨T,ht,_⟩ := h.realization
  rw [linearIndependent_iff']
  intro J c he j hj
  have hf : ∀ w : ℍ, (0 : ℍ → ℂ) w = ∑ i ∈ J, c i * D.form i w := by
    intro w
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using congrFun he.symm w
  have hg : ∀ i, pairing T (D.form i) (D.form j) = if i = j then 1 else 0 :=
    fun i => h.pair ht i j
  have hp := pairing_sum T (fun i => nice (h.cusp i)) (nice (h.cusp j)) hf
  simp only [hg,mul_ite,mul_one,mul_zero,sum_ite_eq',ite_eq_left hj] at hp
  rw [← hp]
  simp [pairing,Weight216.overTile]

theorem onb_finite (h : PeterssonONB z D) (l : LowFinite z) (L : ℝ) :
    {i | D.ev i ≤ L}.Finite := by
  obtain ⟨W,hw,span⟩ := l L
  have : Finite W := Set.finite_coe_iff.mp hw
  have li := (onb_independent h).comp (fun i : {i // D.ev i ≤ L} => i.val) Subtype.val_injective
  refine Set.finite_coe_iff.mpr (li.finite_of_le_span_finite _ W ?_)
  rintro _ ⟨i,rfl⟩
  exact span _ (h.pos i.val) i.property _ (h.cusp i.val)

theorem basis_of_onb (B : Book) (d : B.Discrete) (h : PeterssonONB z (B.fullList d))
    (o : CrossOrthogonal z) : B.BasisAt z := by
  obtain ⟨T,hr,_⟩ := h.realization
  refine ⟨d,h.pos,h.cusp,⟨T,hr,h.pair hr⟩,?_⟩
  intro a ha u hu
  let J := (fibre_finite d a).toFinset
  have hj : ∀ i, i ∈ J ↔ B.ev i = a := by
    intro i; unfold J; rw [Set.Finite.mem_toFinset]; rfl
  have hen : pairing T u u = ∑ i ∈ J, pairing T u (B.form i) * pairing T (B.form i) u := by
    refine (h.energy hr ha hu).tsum_eq.symm.trans (tsum_eq_sum ?_)
    intro i hi
    have hn : B.ev i ≠ a := fun e => hi ((hj i).mpr e)
    exact mul_eq_zero_of_left (o T hr a _ ha (h.pos i) hn u _ hu (h.cusp i)) _
  have he : u = ∑ i ∈ J, pairing T u (B.form i) • B.form i := by
    funext x
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    exact project_of_energy (F:=B.form) hr (nice hu) hu.invariant (fun i => nice (h.cusp i))
      (fun i => (h.cusp i).invariant) J (fun i _ j _ => h.pair hr i j) hen x
  rw [he]
  refine Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ ?_
  exact Submodule.subset_span ⟨⟨i,(hj i).mp hi⟩,rfl⟩

/-- Only the ordinary ONB predicate (already used by P26), the two spectral
facts and an exceptional-index list. The latter can be any correct list. -/
theorem table_basis (A : Maa) (H : HolData) (E : Finset ℕ)
    (h : PeterssonONB z ⟨A.ev,A.form,E⟩) (l : LowFinite z) (o : CrossOrthogonal z) :
    (table A H).BasisAt z := by
  have d : (table A H).Discrete := onb_finite h l
  apply basis_of_onb _ d _ o
  refine ⟨h.pos,?_,h.cusp,h.realization⟩
  intro i
  simp only [fullList,Set.Finite.mem_toFinset,Set.mem_ofPred_eq]

#print axioms onb_finite
#print axioms basis_of_onb
#print axioms table_basis
end GoldbachBelowTwo.Hydra051
