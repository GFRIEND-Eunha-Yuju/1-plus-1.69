import EndForum41

/-! The projected right-cusp exceptional mass in the original infinity labels.
The right book is fixed before the band and the vector. No simplicity of the
spectrum, simultaneous Fricke eigenbasis, or right-cusp estimate is used. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 160000
set_option maxRecDepth 4000
noncomputable section
open scoped UpperHalfPlane MatrixGroups Classical
open Finset GoldbachBelowTwo.V7Port.Spectral
open Review207.Budget.Fold.Journal Review207.Budget.Fold.Journal.Book
open Review207.Scalar216 (theta endpoint)
open Z216.Fold.Print.T17 Review200.PrintedRaw Geo208.BookSieve
open Audit236 Geo208.BookSieve.Grid212
namespace GoldbachBelowTwo.Hydra051.PhaseAtom42
open Forum40 Joint41

variable {q i n : ℕ} {N : ℝ} {F G : Maa} {K L : HolData} {B : Book}

/-- Even at level one the right scaling matrix is not the identity matrix. -/
theorem right_ne_one (hq : 1 ≤ q) : sigmaCusp q 1 ≠ 1 := by
  intro he
  have h : ent (sigmaCusp q 1) 1 0 ≠ 0 := (cusp_one hq).2.2.2.2.2.1
  apply h
  rw [he]
  norm_num [ent]

/-- The inverse of `untwist` is the positive phase. At zero level the totalized
quotient is zero, so the algebraic identity needs no extra level hypothesis. -/
theorem phase_cancel (q n : ℕ) :
    eAdd ((n : ℝ) / q) * untwist q (sigmaCusp q 1) n = 1 := by
  rcases q.eq_zero_or_pos with rfl | hq
  · unfold untwist
    split <;> simp [eAdd]
  · rw [untwist, ite_eq_right (right_ne_one hq)]
    unfold eAdd
    rw [← Complex.exp_add, Complex.ofReal_neg, mul_neg, add_neg_cancel, Complex.exp_zero]

/-- `di` projects at height one. The exceptional order is real and the positive
mode has no minus sign or conjugation. `MSeries` already supplies `HasSum`. -/
theorem di_eq_rho (hs : MSeries B i (sigmaCusp q 1)) (hp : 0 < B.ev i)
    (hi : B.ev i < 1/4) (hn : 0 < n) :
    di q (B.ev i) (B.form i) n = B.rho i (sigmaCusp q 1) n := by
  apply di_eq hp hn
  rw [pos_coef]
  let A : ℤ → ℂ := fun m ↦ if m = 0 then 0 else
    B.rho i (sigmaCusp q 1) m * besselK (theta (B.ev i)) (2 * Real.pi * |(m : ℝ)|)
  have hA (x : ℝ) (m : ℤ) :
      B.rho i (sigmaCusp q 1) m * maassWhittaker (spec (B.ev i)) m (hpt x 1 one_pos) =
      A m * eAdd ((m : ℝ) * x) := by
    by_cases hm : m = 0
    · simp [hm, maassWhittaker, A]
    · simp [maassWhittaker, hm, A, hpt, spec_imag _ hi, mul_assoc]
  have he : coeffZ q (n : ℤ) (B.form i) = A n := by
    apply Review207.Budget.Fold.Journal.extract (a := A)
      (v := fun x ↦ B.form i (sigmaCusp q 1 • hpt x 1 one_pos))
    intro x _
    simpa only [hA] using hs (hpt x 1 one_pos)
  rw [he]
  simp [A, hn.ne', abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]

/-- The factor `2 * sqrt |n|` is identical on both sides of the W identity. -/
theorem right_rho (hm : ∀ j (m : ℕ), 0 < m →
    untwist q (sigmaCusp q 1) m * G.rhoW j (sigmaCusp q 1) m = F.rhoW j 1 m)
    (i : ℕ) (hn : 0 < n) :
    (table G L).rho i (sigmaCusp q 1) n = eAdd ((n : ℝ) / q) * (table F K).rho i 1 n := by
  have hu : untwist q (sigmaCusp q 1) n * (table G L).rho i (sigmaCusp q 1) n =
      (table F K).rho i 1 n := by
    dsimp only [table]
    rw [← mul_assoc, hm i n hn]
  rw [← hu, ← mul_assoc, phase_cancel, one_mul]

/-- A common right witness, with *the same indices*, for every positive frequency
on every exceptional row. No change of order or projection across a repeated root. -/
theorem right_atoms (chart : Chart q F K) (base : (table F K).BasisAt q) :
    ∃ (B : Book) (hb : B.BasisAt q), AtM B q (sigmaCusp q 1) ∧
      B.ev = (table F K).ev ∧
      (B.fullList hb.discrete).E = ((table F K).fullList base.discrete).E ∧
      ∀ i ∈ ((table F K).fullList base.discrete).E, ∀ n : ℕ, 0 < n →
        di q (B.ev i) (B.form i) n = eAdd ((n : ℝ) / q) * (table F K).rho i 1 n := by
  obtain ⟨G, L, hb, eg, _, hev, _, _, hm⟩ := chart
  have g : AtM (table G L) q (sigmaCusp q 1) := ⟨hb, fun j ↦ eg.read (hb.pos j) L⟩
  have he : (table G L).ev = (table F K).ev := hev.symm
  refine ⟨table G L, hb, g, he, ?_, ?_⟩
  · ext j
    simp only [fullList, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, he]
  · intro j hj m hpos
    have hx : (table G L).ev j < 1/4 := by
      rw [he]
      exact (base.full.exceptional j).mp hj
    rw [di_eq_rho (g.read j) (hb.pos j) hx hpos]
    exact right_rho (K := K) (L := L) hm j hpos

/-- The witness does not depend on `N` or `a`. The original infinity expansion
is not needed for this stronger algebraic version: the chart supplies the right one. -/
theorem one_all (chart : Chart q F K) (base : (table F K).BasisAt q) :
    ∃ (B : Book) (hb : B.BasisAt q), AtM B q (sigmaCusp q 1) ∧ B.ev = (table F K).ev ∧
      ∀ N : ℝ, 1/2 ≤ N → ∀ a : Vector12 N, Cut34.one q B hb a =
        ∑ i ∈ ((table F K).fullList base.discrete).E,
          (endpoint q N)^(2 * Real.sqrt (1/4 - (table F K).ev i)) *
          ‖∑ n : ↥(band12 N), (a n * eAdd ((n.val : ℝ) / q)) * (table F K).rho i 1 n.val‖^2 := by
  obtain ⟨D, hb, g, he, hE, hd⟩ := right_atoms chart base
  refine ⟨D, hb, g, he, ?_⟩
  intro M hn a
  rw [Cut34.one, hE]
  refine sum_congr rfl fun j hj ↦ ?_
  have hs : (∑ n : ↥(band12 M), a n * di q (D.ev j) (D.form j) n.val) =
      ∑ n : ↥(band12 M), (a n * eAdd ((n.val : ℝ) / q)) * (table F K).rho j 1 n.val := by
    refine sum_congr rfl fun n _ ↦ ?_
    have hp : 0 < (n.val : ℝ) := lt_trans (by linarith only [hn] : 0 < M) (mem_band12.mp n.property).1
    rw [hd j hj n.val (by exact_mod_cast hp), mul_assoc]
  rw [hs, he]

/-- Direct interface for the `Joint41` hypotheses. -/
theorem one_eq (chart : Chart q F K) (base : (table F K).BasisAt q) (_ef : Expansion F 1)
    (hn : 1/2 ≤ N) (a : Vector12 N) :
    ∃ (B : Book) (hb : B.BasisAt q), Cut34.one q B hb a =
      ∑ i ∈ ((table F K).fullList base.discrete).E,
        (endpoint q N)^(2 * Real.sqrt (1/4 - (table F K).ev i)) *
        ‖∑ n : ↥(band12 N), (a n * eAdd ((n.val : ℝ) / q)) * (table F K).rho i 1 n.val‖^2 := by
  obtain ⟨D, hb, _, _, h⟩ := one_all chart base
  exact ⟨D, hb, h N hn a⟩

#print axioms di_eq_rho
#print axioms right_atoms
#print axioms one_all
#print axioms one_eq
end GoldbachBelowTwo.Hydra051.PhaseAtom42
