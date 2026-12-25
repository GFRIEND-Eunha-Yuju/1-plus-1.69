import FlipChart62
import Estimate62
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4500000
noncomputable section
open scoped UpperHalfPlane MatrixGroups Classical
open GoldbachBelowTwo.V7Port.Spectral Audit236
open Review207.Budget.Fold.Journal Review207.Budget.Fold.Journal.Book
open Review200.PrintedRaw (fricke)
namespace GoldbachBelowTwo.Hydra051.FlipTrace62
open FoldPairs.EKBlock
variable {q : ℕ} {F G : Maa} {K L : HolData}

/-- Transport symmetric expansions at a single cusp between actual complete
spectral systems. No spectral estimate, sign or trace identity is required. -/
theorem modes {σ : SL2R} (base : (table F K).BasisAt q) (gb : (table G L).BasisAt q)
    (eg : Expansion G σ) (i : ℕ) :
    ∃ r : ℤ → ℂ, Sym150 (F.ev i) r (fun w => F.form i (σ • w)) := by
  have hf : {j | G.ev j = F.ev i}.Finite := fibre_finite gb.discrete (F.ev i)
  have fs : Full G (F.ev i) hf.toFinset := full_of_finite hf
  have sub : (table G L).Space (F.ev i) ≤ space G G hf.toFinset hf.toFinset := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨j,hj⟩, rfl⟩
    exact Submodule.subset_span (Or.inl ⟨⟨j,(fs j).mpr hj⟩, rfl⟩)
  exact span_expansion fs fs eg eg (sub (gb.span _ (base.pos i) _ (base.cusp i)))

/-- The right matrix is not the identity even when the two cusps coincide. -/
theorem distinct (hq : 0 < q) : sigmaCusp q 1 ≠ 1 := by
  intro he
  have hp : 0 < ent (sigmaCusp q 1) 1 0 := by simp [ent,sigmaCusp,hq]
  rw [he] at hp
  simp [ent] at hp

/-- Complete the original rows, leaving their left column literally untouched.
No assertion is made about an uncontrolled, pre-existing right column. -/
theorem complete (hq : 0 < q) (base : (table F K).BasisAt q) (ei : Expansion F 1)
    (ch : Joint41.Chart q F K) :
    ∃ D : Maa, (table D K).BasisAt q ∧ Expansion D 1 ∧ Expansion D (sigmaCusp q 1) ∧
      Joint41.Chart q D K ∧ D.ev = F.ev ∧ D.form = F.form ∧ ∀ i, D.rhoW i 1 = F.rhoW i 1 := by
  obtain ⟨G,L,gb,eg,pl,ev,hd,hh,hm⟩ := ch
  choose r hr using modes base gb eg
  let D : Maa := { F with rhoW := fun i σ => if σ = 1 then F.rhoW i 1 else r i }
  have id (i : ℕ) : D.rhoW i 1 = F.rhoW i 1 := if_pos rfl
  refine ⟨D,⟨base.discrete,base.pos,base.cusp,base.gram,base.span⟩,?_,?_,?_,rfl,rfl,id⟩
  · intro i; rw [id]; exact ei i
  · intro i
    have right : D.rhoW i (sigmaCusp q 1) = r i := if_neg (distinct hq)
    rw [right]; exact hr i
  · refine ⟨G,L,gb,eg,pl,ev,hd,hh,?_⟩
    intro i n hn; rw [id]; exact hm i n hn

/-- From any one source of left expansions, build both columns on the chosen
Fricke frames. The old columns of the chosen basis are not hypotheses. -/
theorem from_frames (hq : 0 < q) (base : (table F K).BasisAt q)
    (pe : Petersson (areaAt q) q K)
    (ms : ∀ i, ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧ ∀ z : ℍ,
       F.form i ((fricke q hq)⁻¹ • z) = ε * F.form i z)
    (hs : ∀ (k : Weights false) (i : Fin (K.dim k.val)), ∃ ε : ℂ,
       (ε = 1 ∨ ε = -1) ∧ slashH ((fricke q hq)⁻¹) k.val (K.form k.val i) = ε • K.form k.val i)
    (gb : (table G L).BasisAt q) (gi : Expansion G 1) :
    ∃ D : Maa, (table D K).BasisAt q ∧ Expansion D 1 ∧ Expansion D (sigmaCusp q 1) ∧
      Joint41.Chart q D K ∧ D.ev = F.ev ∧ D.form = F.form := by
  choose r hr using modes base gb gi
  let U : Maa := { F with rhoW := fun i _ => r i }
  have ub : (table U K).BasisAt q := ⟨base.discrete,base.pos,base.cusp,base.gram,base.span⟩
  have ui : Expansion U 1 := hr
  obtain ⟨D,db,di,dj,dc,de,df,_⟩ := complete hq ub ui (FlipChart62.chart hq ub ui pe ms hs)
  exact ⟨D,db,di,dj,dc,de,df⟩

#print axioms complete
#print axioms from_frames
end GoldbachBelowTwo.Hydra051.FlipTrace62
