import ActualCosets
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2200000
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

open Projective59 SeriesBridge

namespace MichelA13
open GoldbachBelowTwo.Hydra051
open Z216.Fold.Print.T17 (mode radial lineAt)
private abbrev Rows := Review207.Budget.Fold.Journal.Family

/-- BHM, Ann. Sci. ENS 40 (2007), pp. 698 (1.1), 702 §2.1.1,
703 (2.4), 704 §2.1.3, 706 (2.15), lower line, trivial character.
Only the m-th horizontal coefficient of rows in the window is needed.
The chosen ONB can depend on the window and frequency. -/
def ENS215 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ q : ℕ, 1 ≤ q → ∀ T : ℝ, 1 ≤ T →
  ∀ m : ℕ, 1 ≤ m → ∃ (F : Review207.Budget.Fold.Journal.Family) (t r : ℕ → ℂ),
    PeterssonONB q F ∧
    (∀ j, 1/4 + t j ^ 2 = (F.ev j : ℂ)) ∧
    (∀ j, ‖t j‖ ≤ T → ∀ w : ℍ,
      Z216.Fold.Print.T17.mode (lineAt (F.form j) w) m =
        r j * W0 (Complex.I * t j) (4 * Real.pi * m * w.im)) ∧
    (∑' j : {i : ℕ // ‖t i‖ ≤ T},
      (m : ℝ) * ‖r j‖ ^ 2 / ‖Complex.cosh (Real.pi * t j)‖) ≤
      C * ((q : ℝ) * T * m) ^ ε * T ^ 2 * (m : ℝ) ^ (7/32 : ℝ)

private theorem parameter {x : ℝ} {t : ℂ} (h : 1/4 + t ^ 2 = (x : ℂ)) :
    ‖t‖ = ‖spec x‖ ∧ Complex.cosh (Real.pi * t) = Complex.cosh (Real.pi * spec x) ∧
      ∀ u, W0 (Complex.I * t) u = W0 (Complex.I * spec x) u := by
  have hs : t ^ 2 = spec x ^ 2 := add_left_cancel (h.trans (spec_sq x).symm)
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with h'|h' <;>
    simp [h', W0, Review207.Scalar216.besselK_even]

private theorem weight {x : ℝ} (hx : 0 < x) :
    (Complex.cosh (Real.pi * spec x)).re = (mWeight x)⁻¹ ∧
    ‖Complex.cosh (Real.pi * spec x)‖ = (mWeight x)⁻¹ := by
  have h : Complex.cosh (Real.pi * spec x) = ((mWeight x)⁻¹ : ℝ) := by
    rw [Complex.ofReal_inv, Audit236.spectral_weight, inv_inv]
  rw [h, Complex.ofReal_re, Complex.norm_of_nonneg (inv_pos.mpr (weight_pos_of_pos hx)).le]
  exact ⟨rfl,rfl⟩

/-- The raw W coefficient is the coefficient of √y K divided by 2√m. -/
private theorem scale (t : ℂ) (w : ℍ) {m : ℕ} (hm : 0 < m) :
    W0 (Complex.I * t) (4 * Real.pi * m * w.im) =
      (2 * (Real.sqrt m : ℂ)) * Z216.Fold.Print.T17.radial t m w := by
  have nz := Int.natCast_ne_zero.mpr hm.ne'
  have e : 4 * Real.pi * m * w.im / Real.pi = 2^2 * (m:ℝ) * w.im := by
    field_simp
    ring
  rw [W0, Z216.Fold.Print.T17.radial, ite_eq_right nz, Int.cast_natCast,
    abs_of_nonneg (Nat.cast_nonneg m), e, Real.sqrt_mul (by positivity),
    Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num),
    show 4 * Real.pi * m * w.im / 2 = 2 * Real.pi * m * w.im by ring]
  push_cast
  ring

private theorem recover {q m : ℕ} {B : Book} (b : AtM B q 1) (i : ℕ) (hm : 0 < m)
    {t r : ℂ} (ht : 1/4 + t ^ 2 = (B.ev i : ℂ))
    (hr : ∀ w : ℍ, Z216.Fold.Print.T17.mode (lineAt (B.form i) w) m =
      r * W0 (Complex.I * t) (4 * Real.pi * m * w.im)) :
    rm17 B 1 false i m = r := by
  obtain ⟨w,hw⟩ := b.radial_ne i (Int.natCast_ne_zero.mpr hm.ne')
  have h := (b.read i).project w (m : ℤ)
  simp only [one_smul] at h
  have e := h.symm.trans (hr w)
  rw [(parameter ht).2.2, scale _ _ hm, ← mul_assoc r] at e
  have hρ := mul_right_cancel₀ hw e
  change B.rho i 1 (m : ℤ) / (2 * (Real.sqrt m : ℂ)) = r
  rw [hρ, mul_div_cancel_right₀ _ (mul_ne_zero (by norm_num : (2:ℂ) ≠ 0)
    (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr hm))))]

private theorem window {t : ℕ → ℂ} {T : ℝ} {s : Finset ℕ}
    (hs : ∀ i, i ∈ s ↔ ‖t i‖ ≤ T) (f : ℕ → ℝ) :
    (∑' j : {i : ℕ // ‖t i‖ ≤ T}, f j) = ∑ j ∈ s, f j := by
  have e : {i : ℕ | ‖t i‖ ≤ T} = (s : Set ℕ) := Set.ext (fun i => (hs i).symm)
  change (∑' j : ↥{i : ℕ | ‖t i‖ ≤ T}, f j) = _
  rw [e]
  exact s.tsum_subtype f

private def withW (D : Rows) (ρ : ℕ → ℤ → ℂ) : Maa :=
  ⟨D.ev, D.form, fun j _ => ρ j⟩

private theorem target {q : ℕ} {D : Rows} {ρ : ℕ → ℤ → ℂ}
    (b : (gapBook D).BasisAt q) (h0 : ∀ j, ρ j 0 = 0)
    (h : ∀ j (w : ℍ), HasSum (fun l : ℤ ↦ ρ j l * W0 (Complex.I * spec (D.ev j))
      (4 * Real.pi * |(l : ℝ)| * w.im) * eAdd ((l : ℝ) * w.re)) (D.form j w))
    (K : HolData) : AtM (table (withW D ρ) K) q 1 := by
  refine ⟨⟨b.discrete,b.pos,b.cusp,b.gram,b.span⟩,fun i => (wseries_iff _).mp ?_⟩
  intro w
  rw [one_smul]
  refine (h i w).congr_fun ?_
  intro l
  by_cases hl : l = 0
  · simp [hl, Book.wh, h0]
  rw [table_wh _ _ _ _ hl]
  rfl

/-- Give the estimate on a single journal basis. The already required trace
data supply only finiteness and cross-orthogonality of the level. -/
theorem michelRaw72 (mix : Concrete23) (src : ENS215) : Cut59.MichelRaw72 := by
  intro ε hε
  obtain ⟨C,hC⟩ := src ε hε
  refine ⟨max 1 C, lt_of_lt_of_le one_pos (le_max_left _ _), ?_⟩
  intro q hq D onb _ ρ h0 hs T hT m hm S hS
  let : NeZero q := ⟨Nat.ne_of_gt hq⟩
  obtain ⟨A,K,base,_⟩ := mix q
  obtain ⟨low,cross⟩ := gap_support_of_basis base
  obtain ⟨F,t,r,Fonb,ht,hr,est⟩ := hC q hq T hT m hm
  let P := table (withW D ρ) K
  let Q := table (projected F.ev F.form) K
  have a : AtM P q 1 := target (gapBook_basis onb low cross) h0 hs K
  have b : AtM Q q 1 := a.on_target (gapBook_basis Fonb low cross) K
  have es : S = mc17 a.basis.discrete T := by
    ext i
    exact (hS i).trans (mc17_iff a.basis.discrete (a.basis.pos i) hT).symm
  have ew (i : ℕ) : i ∈ mc17 b.basis.discrete T ↔ ‖t i‖ ≤ T := by
    rw [(parameter (ht i)).1]
    exact mc17_iff b.basis.discrete (b.basis.pos i) hT
  rw [window ew (fun i => (m : ℝ) * ‖r i‖ ^ 2 / ‖Complex.cosh (Real.pi * t i)‖)] at est
  rw [es]
  refine Eq.trans_le ?_ (le_trans (le_of_eq (a.point b T hm)) ?_)
  · apply Finset.sum_congr rfl
    intro i _
    change (m : ℝ) * ‖ρ i m‖ ^ 2 / (Complex.cosh (Real.pi * spec (D.ev i))).re =
      mWeight (D.ev i) * ‖Book.wh ((table (withW D ρ) K).rho i 1) m‖ ^ 2 * (m : ℝ)
    rw [table_wh _ _ _ _ (Int.natCast_ne_zero.mpr (Nat.ne_of_gt hm)), (weight (onb.pos i)).1,
      div_eq_mul_inv, inv_inv]
    change _ = mWeight (D.ev i) * ‖ρ i m‖ ^ 2 * (m : ℝ)
    ring
  refine le_trans (le_of_eq ?_) (le_trans est ?_)
  · apply Finset.sum_congr rfl
    intro i hi
    rw [recover b i hm (ht i) (hr i ((ew i).mp hi)),
      (parameter (ht i)).2.1, (weight (Fonb.pos i)).2, div_eq_mul_inv, inv_inv]
    change mWeight (F.ev i) * ‖r i‖ ^ 2 * (m : ℝ) = _
    ring
  · rw [show (q : ℝ) * T * m = (m : ℝ) * q * T by ring,
      show (7/32 : ℝ) = 2 * (7/64) by norm_num]
    have ht0 : 0 < T := lt_of_lt_of_le one_pos hT
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right (1 : ℝ) C) (by positivity))
      (sq_nonneg _)) (by positivity)

#print axioms michelRaw72
#check @michelRaw72
end MichelA13
end GoldbachBelowTwo.Hydra051.Independent
