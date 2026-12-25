import ScalarRoot63

/-! Transport the actual Fricke expansion to the right chart without changing the basis. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
noncomputable section
open scoped UpperHalfPlane MatrixGroups Classical
open GoldbachBelowTwo.V7Port.Spectral Audit236
open Review200.PrintedRaw (fricke)

namespace GoldbachBelowTwo.Hydra051.Fricke64

/-- The left unit translation acts trivially by automorphy. The right translation
by `1/q` acts on each signed mode of the symmetric expansion by the positive phase.
Only the coefficient column at `sigmaCusp q 1` is replaced, even at level one. -/
theorem complete {q : ℕ} (hq : 0 < q) {F : Maa} {K : HolData}
    (base : (table F K).BasisAt q) (ei : Expansion F 1) (ew : Expansion F (fricke q hq)) :
    ∃ G : Maa, (table G K).BasisAt q ∧ Expansion G 1 ∧ Expansion G (sigmaCusp q 1) ∧
      G.ev = F.ev ∧ (∀ i, G.rhoW i 1 = F.rhoW i 1) ∧
      ∀ i d, d ≠ 0 → G.rhoW i (sigmaCusp q 1) d =
        eAdd ((d : ℝ) / q) * F.rhoW i (fricke q hq) d := by
  have unit (z : ℍ) : Review205.shift 1 • z = ModularGroup.T • z := by
    rw [UpperHalfPlane.modular_T_smul]
    apply UpperHalfPlane.ext
    rw [Review205.shift_action, UpperHalfPlane.coe_vadd]
    ring
  have move (i : ℕ) (w : ℍ) : F.form i (sigmaCusp q 1 • w) =
      F.form i (fricke q hq • (Review205.shift (1 / (q : ℝ)) • w)) := by
    rw [FrickePoint43.sigma_decomp hq, mul_smul, mul_smul, unit]
    exact (base.cusp i).invariant ModularGroup.T
      (by rw [CongruenceSubgroup.Gamma0_mem]; simp [ModularGroup.T]) _
  let r (i : ℕ) (d : ℤ) := eAdd ((d : ℝ) / q) * F.rhoW i (fricke q hq) d
  let G : Maa := { F with rhoW := fun i σ ↦ if σ = sigmaCusp q 1 then r i else F.rhoW i σ }
  have left (i : ℕ) : G.rhoW i 1 = F.rhoW i 1 :=
    ite_eq_right (FlipTrace62.distinct hq).symm
  have right (i : ℕ) : G.rhoW i (sigmaCusp q 1) = r i := ite_eq_left rfl
  refine ⟨G, ⟨base.discrete, base.pos, base.cusp, base.gram, base.span⟩, ?_, ?_, rfl, left, ?_⟩
  · intro i
    rw [left]
    exact ei i
  · intro i
    rw [right]
    change Sym150 (F.ev i) (r i) (fun w ↦ F.form i (sigmaCusp q 1 • w))
    simpa only [move, r, mul_one_div] using MaaShift42.sym150_shift (ew i) (1 / (q : ℝ))
  · intro i d _
    exact congrFun (right i) d

end GoldbachBelowTwo.Hydra051.Fricke64
