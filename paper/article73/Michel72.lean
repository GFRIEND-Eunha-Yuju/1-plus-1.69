import Article71
/-! Michel, Ann. of Math. 160 (2004), (2.2), p. 196, and Prop. 2.3 (2.30), p. 202.
Specialize to weight zero, trivial character and θ = 7/64. Only the estimate is
an input. The trace does not have to supply Hecke eigenvectors. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 6500000
set_option maxRecDepth 150000
noncomputable section
open scoped UpperHalfPlane MatrixGroups Classical ContDiff
open GoldbachBelowTwo.V7Port.Spectral Audit236
open Review207.Budget.Fold.Journal Review207.Budget.Fold.Journal.Book
open Z216.Fold.Print.T17 Review200.PrintedRaw Geo208.BookSieve
namespace GoldbachBelowTwo.Hydra051.Cut59

/-- The cuspidal estimate for any *given* complete Hecke ONB (p. 200).
`ρ` is the unscaled Whittaker coefficient at infinity, extended by zero at 0.
`S` is the entire closed spectral window, counting indices, not distinct eigenvalues.
The restriction to good Hecke indices does not restrict the frequency `n`. -/
def MichelRaw72 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
  ∀ q : ℕ, 1 ≤ q → ∀ D : Family, PeterssonONB q D →
  (∀ j, ∃ a, GoodEigen 0 q (D.form j) a) →
  ∀ ρ : ℕ → ℤ → ℂ, (∀ j, ρ j 0 = 0) →
  (∀ j (w : ℍ), HasSum (fun l : ℤ ↦ ρ j l * W0 (Complex.I * spec (D.ev j))
    (4 * Real.pi * |(l : ℝ)| * w.im) * eAdd ((l : ℝ) * w.re)) (D.form j w)) →
  ∀ T : ℝ, 1 ≤ T → ∀ n : ℕ, 1 ≤ n → ∀ S : Finset ℕ,
  (∀ j, j ∈ S ↔ ‖spec (D.ev j)‖ ≤ T) →
    (∑ j ∈ S, (n : ℝ) * ‖ρ j n‖ ^ 2 / (Complex.cosh (Real.pi * spec (D.ev j))).re) ≤
      C * ((n : ℝ) * q * T) ^ ε * T ^ 2 * (n : ℝ) ^ (2 * (7/64) : ℝ)

private theorem michel_frame72 (tr : Source62) (z : ℕ) (hz : 1 ≤ z) :
    ∃ (F : Maa) (K : HolData), AtM (table F K) z 1 := by
  obtain ⟨F,K,b,e,_,_,_⟩ := tr z hz false 0
    (show ContDiff ℝ ∞ (fun _ : ℝ ↦ (0 : ℂ)) from contDiff_const)
    (by simp [HasCompactSupport, tsupport]) (by simp [tsupport]) 1 1 one_pos one_pos
  exact ⟨F,K,b,fun j ↦ e.read (b.pos j) K⟩

private theorem michel_weight72 (x : ℝ) :
    (Complex.cosh (Real.pi * spec x)).re = (mWeight x)⁻¹ := by
  have h := congrArg (fun u : ℂ ↦ (u⁻¹).re) (Audit236.spectral_weight x)
  simpa only [← Complex.ofReal_inv, Complex.ofReal_re, inv_inv] using h.symm

/-- One zero-test table works for *all* heights and frequencies at this level.
The good Hecke lines come from `ma_of_basis`; the Fourier expansion is transported
from the trace, and `AtM.point` moves the resulting bound back without any loss. -/
theorem michel_fixed72 (tr : Source62) (r : MichelRaw72) :
    ∀ d : ℝ, 0 < d → ∃ a : ℝ, 0 < a ∧ ∀ z : ℕ, 0 < z →
    ∃ (P : Book) (b : AtM P z 1), ∀ Y : ℝ, 1 ≤ Y → ∀ m : ℕ, 1 ≤ m →
      Audit236.point (mc17 b.basis.discrete Y) (mW P) (rm17 P 1 false) m ≤
      a * ((z : ℝ) * m * Y) ^ d * Y ^ 2 * (m : ℝ) ^ (2 * (7/64) : ℝ) := by
  have hecke : MaaAux57.GoalM := ma_of_basis (by
    intro q hq
    obtain ⟨F,K,b⟩ := michel_frame72 tr q hq
    exact ⟨F,K,b.basis⟩)
  intro d hd
  obtain ⟨a,ha,est⟩ := r d hd
  refine ⟨a,ha,?_⟩
  intro z hz
  obtain ⟨F,K,b⟩ := michel_frame72 tr z hz
  refine ⟨table F K,b,?_⟩
  obtain ⟨D,onb,lines⟩ := hecke z hz
  have eig : ∀ j, ∃ a, GoodEigen 0 z (D.form j) a :=
    fun j ↦ Forum40.line_all (period_maass (onb.cusp j)) (lines j)
  obtain ⟨low,orth⟩ := gap_support_of_basis b.basis
  let Q := table (projected D.ev D.form) K
  have g : AtM Q z 1 := b.on_target (gapBook_basis onb low orth) K
  let ρ := fun j ↦ Book.wh (Q.rho j 1)
  have zero : ∀ j, ρ j 0 = 0 := by simp [ρ, Book.wh]
  have series (j : ℕ) (w : ℍ) : HasSum (fun l : ℤ ↦ ρ j l * W0 (Complex.I * spec (D.ev j))
      (4 * Real.pi * |(l : ℝ)| * w.im) * eAdd ((l : ℝ) * w.re)) (D.form j w) := by
    have e := (wseries_iff (B := Q) (i := j) 1).mpr (g.read j) w
    rw [one_smul] at e
    exact e
  intro Y hY m hm
  have h := est z hz D onb eig ρ zero series Y hY m hm (mc17 g.basis.discrete Y)
    (fun j ↦ mc17_iff g.basis.discrete (g.basis.pos j) hY)
  rw [mul_comm (m : ℝ) (z : ℝ)] at h
  rw [b.point g Y hm]
  refine Eq.trans_le ?_ h
  apply Finset.sum_congr rfl
  intro j _
  change mWeight (D.ev j) * ‖ρ j (m : ℤ)‖ ^ 2 * (m : ℝ) = _
  rw [michel_weight72, div_eq_mul_inv, inv_inv]
  ring

theorem maa72 (tr : Source62) (r : MichelRaw72) :
    ∀ d : ℝ, 0 < d → ∃ a : ℝ, ∀ z : ℕ, 0 < z → ∀ Y : ℝ, 1 ≤ Y →
    ∀ m : ℕ, 1 ≤ m →
    (∃ (P : Book) (b : AtM P z 1),
      Audit236.point (mc17 b.basis.discrete Y) (mW P) (rm17 P 1 false) m ≤
      a * ((z:ℝ)*m*Y)^d * Y^2 * (m:ℝ)^(2*(7/64) : ℝ)) := by
  intro d hd
  obtain ⟨a,_,levels⟩ := michel_fixed72 tr r d hd
  refine ⟨a,?_⟩
  intro z hz Y hY m hm
  obtain ⟨P,b,h⟩ := levels z hz
  exact ⟨P,b,h Y hY m hm⟩

#print axioms MichelRaw72
#print axioms michel_fixed72
#print axioms maa72
end GoldbachBelowTwo.Hydra051.Cut59
