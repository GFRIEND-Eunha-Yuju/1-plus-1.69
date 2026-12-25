import Group60
import RawClass60
import RawExist60
/-! The negative-first-entry transversal removes the projective ambiguity.
    The maps below use the original congruence, before any CRT rewriting. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3200000
noncomputable section
open scoped Classical
open Review208 Review189 GoldbachBelowTwo.V7Port.Spectral
namespace GoldbachBelowTwo.Hydra051.Group60
open Projective59 OrbitRead59 ZeroRow60 RawClass60
variable {q : ℕ} (i : IndexB q)

def repr (p : Param i) : GammaAt q := (RawExist60.realize i (info i p.2.1).2.2 p.2.2).choose

lemma row (C : ℕ) (D : ↥(residues i C)) (j : ℤ) :
    ent ((frame i).mat⁻¹ * (repr i ⟨C,D,j⟩).1) 1 0 = -((C*i.1.val:ℕ):ℝ) ∧
    ent ((frame i).mat⁻¹ * (repr i ⟨C,D,j⟩).1) 1 1 = (D.val:ℝ)+((C*i.1.val:ℕ):ℝ)*j :=
  (RawExist60.realize i (info i D).2.2 j).choose_spec

lemma neg (p : Param i) : ent ((frame i).mat⁻¹ * (repr i p).1) 1 0 < 0 := by
  rcases p with ⟨C,D,j⟩
  rw [(row i C D j).1]
  exact neg_neg_of_pos (by exact_mod_cast ((Nat.zero_le D.val).trans_lt (info i D).2.1))

def send (p : Param i) : ↥(nonzero i) :=
  ⟨Quotient.mk _ (repr i p), (nonzero_mk_iff i _).mpr (neg i p).ne⟩

theorem injective : Function.Injective (send i) := by
  rintro ⟨C,D,j⟩ ⟨E,F,l⟩ he
  obtain ⟨h₁,h₂⟩ := (class_iff_of_neg i _ _ (neg i ⟨C,D,j⟩) (neg i ⟨E,F,l⟩)).mp (congrArg Subtype.val he)
  rw [(row i C D j).1,(row i E F l).1] at h₁
  have h : C=E := Nat.eq_of_mul_eq_mul_right (Nat.pos_of_mem_divisors i.1.property) (by exact_mod_cast neg_injective h₁)
  subst E
  rw [(row i C D j).2,(row i C F l).2] at h₂
  obtain ⟨hD,hj⟩ := unique (info i D).2.1 (info i F).2.1 h₂
  have hd : D = F := Subtype.ext hD
  subst F; subst l; rfl

theorem cover {c : ↥(nonzero i)} {γ : GammaAt q} {C D : ℕ} {j : ℤ}
    (he : Quotient.mk _ γ = c.val) (hD : D < C*i.1.val)
    (hc : ent ((frame i).mat⁻¹ * γ.1) 1 0 = -((C*i.1.val:ℕ):ℝ))
    (hd : ent ((frame i).mat⁻¹ * γ.1) 1 1 = (D:ℝ)+((C*i.1.val:ℕ):ℝ)*j) : ∃ p, send i p = c := by
  let d : ↥(residues i C) := ⟨D,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hD, RawExist60.read i j γ hc hd⟩⟩
  refine ⟨⟨C,d,j⟩, Subtype.ext ?_⟩
  exact ((class_iff i _ _).mpr (.inl ⟨(row i C d j).1.trans hc.symm,(row i C d j).2.trans hd.symm⟩)).trans he

#print axioms injective
#print axioms cover
end GoldbachBelowTwo.Hydra051.Group60
