import Law57
import Mathlib.Algebra.Field.ZMod

/-! Reversal of the unnormalised Hecke correspondence on all labelled matrices.
The normal form and slot uniqueness are adapted from MaaAux57 (116–164, 337–371),
using `Law57.rep` directly. No spectral or analytic hypotheses are needed. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
noncomputable section
open scoped MatrixGroups
open CongruenceSubgroup
namespace GoldbachBelowTwo.Hydra051.Hecke57
namespace MatPerm58
variable {p q : ℕ}

private theorem det_rep (p : ℕ) (i : Slot p) : (rep p i).det = (p : ℤ) := by
  cases i <;> simp [rep, Matrix.det_fin_two]

private theorem residue [Fact p.Prime] {a b c d : ℤ} (h : a*d - b*c = (p : ℤ))
    (hne : ¬ ((a : ZMod p) = 0 ∧ (c : ZMod p) = 0)) :
    ∃ j : Fin p, (p : ℤ) ∣ b - a * j.val ∧ (p : ℤ) ∣ d - c * j.val := by
  have he : (a : ZMod p)*d = (b : ZMod p)*c := by
    apply sub_eq_zero.mp
    simpa using congrArg (fun x : ℤ => (x : ZMod p)) h
  obtain ⟨r,hr,hs⟩ : ∃ r : ZMod p, (b : ZMod p) = a*r ∧ (d : ZMod p) = c*r := by
    by_cases ha : (a : ZMod p) = 0
    · have hc : (c : ZMod p) ≠ 0 := fun e => hne ⟨ha,e⟩
      rw [ha,zero_mul] at he
      have hb := (mul_eq_zero.mp he.symm).resolve_right hc
      exact ⟨d / (c : ZMod p), by rw [ha,hb,zero_mul], by field_simp⟩
    exact ⟨b / (a : ZMod p), by field_simp, by field_simp; linear_combination he⟩
  refine ⟨⟨r.val,r.val_lt⟩, ?_, ?_⟩ <;>
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] <;> simp [hr,hs]

/-- Existence by splitting off the column that is zero modulo p, or reducing
    the second column modulo the nonzero first one. -/
private theorem normal_form (hp : p.Prime) (M : Mat) (hM : M.det = (p : ℤ)) :
    ∃ (i : Slot p) (δ : SL(2,ℤ)), M = δ.val * rep p i := by
  let : Fact p.Prime := ⟨hp⟩
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  rw [Matrix.det_fin_two] at hM
  by_cases h : (M 0 0 : ZMod p) = 0 ∧ (M 1 0 : ZMod p) = 0
  · obtain ⟨u,hu⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h.1
    obtain ⟨v,hv⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h.2
    have hd : (!![u, M 0 1; v, M 1 1] : Mat).det = 1 := by
      rw [Matrix.det_fin_two]
      change u * M 1 1 - M 0 1 * v = 1
      apply mul_left_cancel₀ hp0
      rw [hu,hv] at hM
      linear_combination hM
    refine ⟨none, ⟨_,hd⟩, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [rep,Matrix.mul_apply,Fin.sum_univ_two,hu,hv,mul_comm]
  obtain ⟨j,⟨u,hu⟩,⟨v,hv⟩⟩ := residue hM h
  have hd : (!![M 0 0, u; M 1 0, v] : Mat).det = 1 := by
    rw [Matrix.det_fin_two]
    change M 0 0 * v - u * M 1 0 = 1
    apply mul_left_cancel₀ hp0
    linear_combination hM + M 1 0 * hu - M 0 0 * hv
  refine ⟨some j, ⟨_,hd⟩, ?_⟩
  ext i k
  fin_cases i <;> fin_cases k <;> simp [rep,Matrix.mul_apply,Fin.sum_univ_two]
  · linear_combination hu
  · linear_combination hv
private theorem rep_unique (hp : p.Prime) {i j : Slot p} (δ : SL(2,ℤ))
    (he : rep p i = δ.val * rep p j) : i = j := by
  let : Fact p.Prime := ⟨hp⟩
  have hn (x : ℤ) : (1:ℤ) ≠ x*(p:ℤ) := by
    intro h
    have hh := congrArg (fun z : ℤ => (z : ZMod p)) h
    simp at hh
  have h (r s : Fin 2) := congrArg (fun N : Mat => N r s) he
  cases i with
  | none =>
    cases j with
    | none => rfl
    | some b =>
      have hc : δ.val 1 0 = 0 := by
        simpa [rep, Matrix.mul_apply, Fin.sum_univ_two] using (h 1 0).symm
      exfalso
      apply hn (δ.val 1 1)
      simpa [rep, Matrix.mul_apply, Fin.sum_univ_two,hc] using h 1 1
  | some a =>
    cases j with
    | none =>
      exfalso
      apply hn (δ.val 0 0)
      simpa [rep, Matrix.mul_apply, Fin.sum_univ_two] using h 0 0
    | some b =>
      have ha : δ.val 0 0 = 1 := by
        simpa [rep, Matrix.mul_apply, Fin.sum_univ_two] using (h 0 0).symm
      have hb : (a.val : ℤ) = (b.val : ℤ) + δ.val 0 1 * p := by
        simpa [rep, Matrix.mul_apply, Fin.sum_univ_two,ha] using h 0 1
      have hz : (a.val : ZMod p) = (b.val : ZMod p) := by
        simpa using congrArg (fun z : ℤ => (z : ZMod p)) hb
      apply congrArg some
      apply Fin.ext
      simpa only [ZMod.val_natCast,Nat.mod_eq_of_lt a.isLt,Nat.mod_eq_of_lt b.isLt]
        using congrArg ZMod.val hz

private def word (t : Slot p × GG q) : Mat := t.2.val.val * rep p t.1

private theorem det_word (t : Slot p × GG q) : (word t).det = (p : ℤ) := by
  rw [word, Matrix.det_mul, t.2.val.property, det_rep, one_mul]

/-- Slot uniqueness removes the first label. Right multiplication by the
adjugate then cancels the representative over ℤ, without inverting p in ℤ. -/
private theorem word_injective (hp : p.Prime) :
    Function.Injective (word (p := p) (q := q)) := by
  rintro ⟨i, γ⟩ ⟨j, δ⟩ he
  change γ.val.val * rep p i = δ.val.val * rep p j at he
  have hij : i = j := by
    apply rep_unique hp (γ.val⁻¹ * δ.val)
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_assoc, ← he, ← Matrix.mul_assoc,
      ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
      Matrix.SpecialLinearGroup.coe_one, Matrix.one_mul]
  subst j
  have hm := congrArg (fun A : Mat => A * (rep p i).adjugate) he
  simp only [Matrix.mul_assoc, Matrix.mul_adjugate, det_rep, Matrix.mul_smul,
    Matrix.mul_one] at hm
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hγδ : γ = δ := by
    apply Subtype.ext
    apply Subtype.ext
    ext r s
    apply mul_left_cancel₀ hp0
    exact congrArg (fun A : Mat => A r s) hm
  rw [hγδ]

/-- The lower-left entry changes sign under adjugation. Only the `none` slot
needs cancellation of the unit p in `ZMod q` to recover the Γ₀ condition. -/
private theorem reverse_exists (hp : p.Prime) (hc : p.Coprime q) (t : Slot p × GG q) :
    ∃ u : Slot p × GG q, word u = (word t).adjugate := by
  have hd : (word t).adjugate.det = (p : ℤ) := by
    simp [Matrix.det_adjugate, det_word]
  obtain ⟨i, δ, he⟩ := normal_form hp _ hd
  have ht : (((word t).adjugate 1 0 : ℤ) : ZMod q) = 0 := by
    obtain ⟨j, γ⟩ := t
    have hg : (γ.val.val 1 0 : ZMod q) = 0 := Gamma0_mem.mp γ.property
    cases j <;> simp [Matrix.adjugate_fin_two, word, rep, Matrix.mul_apply,
      Fin.sum_univ_two, hg]
  rw [he] at ht
  have hδ : δ ∈ Gamma0 q := by
    apply Gamma0_mem.mpr
    cases i with
    | none =>
      apply ((ZMod.isUnit_iff_coprime p q).mpr hc).mul_right_cancel
      simpa [rep, Matrix.mul_apply, Fin.sum_univ_two] using ht
    | some j => simpa [rep, Matrix.mul_apply, Fin.sum_univ_two] using ht
  exact ⟨(i, ⟨δ, hδ⟩), he.symm⟩

end MatPerm58
open MatPerm58

/-- The permutation is induced by the involution A ↦ adj(A), not by a finite
counting argument: the second label ranges over the entire subgroup Γ₀(q). -/
theorem reverse_perm {p q : ℕ} (hp : p.Prime) (hc : p.Coprime q) :
    ∃ e : Equiv.Perm (Slot p × GG q), ∀ t,
      ((e t).2.val.val * rep p (e t).1) * (t.2.val.val * rep p t.1) =
        (p : ℤ) • (1 : Mat) := by
  choose f hf using reverse_exists hp hc
  have hinv : Function.Involutive f := by
    intro t
    apply word_injective hp
    rw [hf, hf, Matrix.adjugate_adjugate']
    simp
  refine ⟨⟨f, f, hinv, hinv⟩, ?_⟩
  intro t
  change word (f t) * word t = (p : ℤ) • (1 : Mat)
  rw [hf, Matrix.adjugate_mul, det_word]

#print axioms reverse_perm
end GoldbachBelowTwo.Hydra051.Hecke57
