import Review12
import I14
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
namespace R13
open R12
open R9 R10 R11
open R7 R7.Published
open R6 R6.Sources R6.Page Article4 Article5 FullTest

namespace J03
open H13
variable {p q : ℕ}

/-- One diagonal branch in addition to the usual upper sheets. -/
abbrev Grid (q p : ℕ) := Option (Fin p) × InvPair.GroupAt q

/-- The normalized representatives, in the order of Hecke57.rep. -/
def U (hp : p.Prime) : Option (Fin p) → SL2R
  | none => (H13.upper p hp.pos 0)⁻¹
  | some i => H13.upper p hp.pos i

theorem U_val (hp : p.Prime) (i : Option (Fin p)) :
    (U hp i).val = (Real.sqrt p)⁻¹ • (Hecke57.rep p i).map (Int.castRingHom ℝ) := by
  cases i with
  | none =>
    rw [U, Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [H13.upper, Hecke57.rep, div_eq_mul_inv, mul_comm]
  | some i =>
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [U, H13.upper, Hecke57.rep, div_eq_mul_inv, mul_comm]

/-- The mixed case would force the top left integral entry of g to be 1/p. -/
theorem upper_ne_diag (hp : p.Prime) (i : Fin p) {g : SL2R} (hg : InGamma0 q g) :
    U hp (some i) ≠ g * U hp none := by
  intro h
  obtain ⟨M, hM, _⟩ := hg
  change ∀ a b, g.val a b = (M a b : ℝ) at hM
  have hv := congrArg (fun A : SL2R ↦ A.val) h
  change (U hp (some i)).val = (g * U hp none).val at hv
  rw [Matrix.SpecialLinearGroup.coe_mul, U_val, U_val, Matrix.mul_smul] at hv
  have h00 := congrArg (fun A ↦ A 0 0) hv
  have hs : (Real.sqrt p)⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_ne_zero'.mpr (by exact_mod_cast hp.pos))
  simp only [Matrix.smul_apply, smul_eq_mul] at h00
  have he := mul_left_cancel₀ hs h00
  simp [Hecke57.rep, Matrix.mul_apply, Fin.sum_univ_two, hM] at he
  have hi : (1 : ℤ) = M 0 0 * p := by exact_mod_cast he
  have hd : (p : ℤ) ∣ 1 := ⟨M 0 0, hi.trans (mul_comm _ _)⟩
  exact hp.not_dvd_one (by exact_mod_cast hd)

theorem inj (hq : 0 < q) (hp : p.Prime) :
    Function.Injective (fun t : Grid q p ↦ InvPair.cast t.2 * U hp t.1) := by
  rintro ⟨i, g⟩ ⟨j, h⟩ he
  change InvPair.cast g * U hp i = InvPair.cast h * U hp j at he
  have heq : i = j := by
    have hij : U hp i = (InvPair.cast g)⁻¹ * InvPair.cast h * U hp j := by
      rw [mul_assoc, ← he, inv_mul_cancel_left]
    have hmem := inGamma0_mul (inGamma0_inv (InvPair.mem_cast g)) (InvPair.mem_cast h)
    cases i with
    | none =>
      cases j with
      | none => rfl
      | some j =>
        exact (upper_ne_diag hp j (inGamma0_inv hmem)
          (by rw [hij, inv_mul_cancel_left])).elim
    | some i =>
      cases j with
      | none => exact (upper_ne_diag hp i hmem hij).elim
      | some j => exact congrArg some (InvPair.upper_distinct hq hp.pos hmem hij)
  subst j
  rw [InvPair.injective (mul_right_cancel he)]

theorem word_val (hp : p.Prime) (t : Grid q p) :
    (InvPair.cast t.2 * U hp t.1).val =
      (Real.sqrt p)⁻¹ • (t.2.val.val * Hecke57.rep p t.1).map (Int.castRingHom ℝ) := by
  rw [Matrix.SpecialLinearGroup.coe_mul, U_val, Matrix.mul_smul, Matrix.map_mul]
  rfl

/-- The adjugate permutation lifts to genuine inversion in SL(2, ℝ). -/
theorem pair (hp : p.Prime) (hd : ¬ p ∣ q) :
    ∃ e : Equiv.Perm (Grid q p), ∀ t,
      InvPair.cast (e t).2 * U hp (e t).1 = (InvPair.cast t.2 * U hp t.1)⁻¹ := by
  obtain ⟨e, he⟩ := Hecke57.reverse_perm hp (hp.coprime_iff_not_dvd.mpr hd)
  refine ⟨e, fun t ↦ eq_inv_of_mul_eq_one_left ?_⟩
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_mul, word_val hp (e t), word_val hp t,
    Matrix.smul_mul, Matrix.mul_smul, ← Matrix.map_mul, he t, smul_smul,
    ← mul_inv, ← pow_two, Real.sq_sqrt (Nat.cast_nonneg p)]
  have hn : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  ext a b
  simp only [Matrix.SpecialLinearGroup.coe_one, Matrix.map_apply, Matrix.smul_apply,
    Matrix.one_apply]
  split <;> simp [hn]

/-- The two directed grids agree as subsets of SL(2, ℝ). -/
theorem grid_eq (hp : p.Prime) (hd : ¬ p ∣ q) :
    Set.range (fun t : Grid q p ↦ InvPair.cast t.2 * U hp t.1) =
      Set.range (fun t : Grid q p ↦ (InvPair.cast t.2 * U hp t.1)⁻¹) := by
  obtain ⟨e, he⟩ := pair hp hd
  apply Set.ext
  intro A
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨e t, (congrArg Inv.inv (he t)).trans (inv_inv _)⟩
  · rintro ⟨t, rfl⟩
    exact ⟨e t, he t⟩

/-- Each sheet and subgroup label is recovered after two reversals. -/
theorem pair_involutive (hp : p.Prime) (hd : ¬ p ∣ q) :
    ∃ e : Equiv.Perm (Grid q p), Function.Involutive e ∧ ∀ t,
      InvPair.cast (e t).2 * U hp (e t).1 = (InvPair.cast t.2 * U hp t.1)⁻¹ := by
  obtain ⟨e, he⟩ := pair hp hd
  have hq : 0 < q := Nat.pos_of_ne_zero fun h ↦ hd (h.symm ▸ dvd_zero p)
  refine ⟨e, fun t ↦ inj hq hp ?_, he⟩
  exact (he (e t)).trans ((congrArg Inv.inv (he t)).trans (inv_inv _))

#print axioms U
#print axioms grid_eq
#print axioms pair_involutive
#print axioms inj
#print axioms pair
end J03
end R13
end GoldbachBelowTwo.Hydra051.Independent
