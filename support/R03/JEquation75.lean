import KEquation75
import T17Converge214
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
/-! Real Euler derivatives of the defining series, for arbitrary imaginary order. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 9000000
set_option maxRecDepth 150000
noncomputable section
open Set Z216.Fold.Print.T17 GoldbachBelowTwo.V7Port.Spectral
open Z216.Fold.Print.T17.LocalJ (coeff)
open BesselPort214.Ord.T17Paper (imag_step imag_majorant series_abs)
namespace GoldbachBelowTwo.Hydra051.JEquation75
variable {x X : ℝ} {w : ℂ}

def a (w : ℂ) (n : ℕ) : ℂ := 2 * (n : ℂ) + w
def prev {α : Type} [Zero α] (u : ℕ → α) : ℕ → α
  | 0 => 0
  | n+1 => u n

theorem prev_sum {α : Type} [NormedAddCommGroup α] {u : ℕ → α} (hu : Summable u) :
    Summable (prev u) := (summable_nat_add_iff 1).mp (by simpa [prev] using hu)

theorem eq2 (hx : 0 < x) (hw : w.re = 0) (n : ℕ) :
    a w n ^ 2 * coeff n w x = w^2 * coeff n w x - (x:ℂ)^2 * prev (fun k => coeff k w x) n := by
  cases n with
  | zero => simp [a, prev]
  | succ k =>
    have hz : (k:ℂ) + w + 1 ≠ 0 := by
      intro h
      have e := congrArg Complex.re h
      simp [hw] at e
      linarith [Nat.cast_nonneg (α:=ℝ) k]
    have hz' : (k:ℂ) + 1 ≠ 0 := by rw [← Nat.cast_succ]; exact_mod_cast (Nat.succ_ne_zero k)
    rw [imag_step k hx hw, prev]
    unfold a
    push_cast
    field_simp
    ring

theorem dc (hx : 0 < x) (w : ℂ) (n : ℕ) :
    HasDerivAt (coeff n w) (a w n * coeff n w x / (x:ℂ)) x := by
  have hz := Complex.ofReal_ne_zero.mpr hx.ne'
  have hsl : (x:ℂ) / 2 ∈ Complex.slitPlane := by
    simpa using Complex.ofReal_mem_slitPlane.mpr (half_pos hx)
  have hd := (((hasDerivAt_id' (x:ℂ)).div_const 2).cpow_const (c := a w n) hsl).comp_ofReal
  have h := (hd.const_mul ((-1:ℂ)^n)).div_const ((n.factorial:ℂ) * Complex.Gamma ((n:ℂ)+w+1))
  simp only [coeff,Complex.ofReal_div,Complex.ofReal_ofNat]
  convert h using 1
  · funext z; simp only [coeff, a, Complex.ofReal_div, Complex.ofReal_ofNat]
  rw [Complex.cpow_sub _ _ (div_ne_zero hz (by norm_num : (2:ℂ) ≠ 0)),Complex.cpow_one]
  unfold a
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  ring

/-- A shifted majorant bounds the second Euler derivative, and hence the first. -/
theorem bounds (hX : 0 < X) (hw : w.re = 0) : ∃ u : ℕ → ℝ, Summable u ∧
    ∀ n y, y ∈ Icc X (8*X) → ‖a w n * coeff n w y‖ ≤ u n ∧
    ‖a w n ^ 2 * coeff n w y‖ ≤ u n := by
  obtain ⟨v,hv,b⟩ := imag_majorant hX hw
  refine ⟨_, hv.add (((hv.mul_left ‖w ^ 2‖).add ((prev_sum hv).mul_left ((8*X)^2)))), ?_⟩
  intro n y hy
  have hp := hX.trans_le hy.1
  have hb := b n y hy
  have bp : ‖prev (fun k => coeff k w y) n‖ ≤ prev v n := by
    cases n with
    | zero => simp [prev]
    | succ k => exact b k y hy
  have h2 : ‖a w n ^ 2 * coeff n w y‖ ≤ ‖w^2‖ * v n + (8*X)^2 * prev v n := by
    rw [eq2 hp hw n]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul,norm_mul,norm_pow (y:ℂ),Complex.norm_real,Real.norm_of_nonneg hp.le]
    exact add_le_add (mul_le_mul_of_nonneg_left hb (norm_nonneg _))
      (mul_le_mul (pow_le_pow_left₀ hp.le hy.2 2) bp (norm_nonneg _) (sq_nonneg _))
  refine ⟨?_, le_add_of_nonneg_of_le ((norm_nonneg _).trans hb) h2⟩
  refine le_trans ?_ (add_le_add hb h2)
  rw [norm_mul,norm_mul,norm_pow]
  nlinarith [mul_nonneg (sq_nonneg (‖a w n‖ - 1/2)) (norm_nonneg (coeff n w y)), norm_nonneg (coeff n w y)]

def first (w : ℂ) (x : ℝ) : ℂ := ∑' n, a w n * coeff n w x

theorem dsum {f g : ℕ → ℝ → ℂ} {u : ℕ → ℝ} (hx : 0 < x) (hu : Summable u)
    (b : ∀ n y, y ∈ Icc (x/2) (8*(x/2)) → ‖g n y‖ ≤ u n)
    (hd : ∀ n y, 0 < y → HasDerivAt (f n) (g n y / (y:ℂ)) y)
    (hs : Summable fun n => f n x) :
    HasDerivAt (fun y => ∑' n, f n y) ((∑' n, g n x) / (x:ℂ)) x := by
  have he : x ∈ Ioo (x/2) (8*(x/2)) := ⟨by linarith, by linarith⟩
  rw [← tsum_div_const]
  refine hasDerivAt_tsum_of_isPreconnected (g := f) (g' := fun n y => g n y / (y:ℂ))
    (hu.div_const (x/2)) isOpen_Ioo isPreconnected_Ioo
    (fun n y hy => hd n y ((half_pos hx).trans hy.1)) ?_ he hs he
  intro n y hy
  rw [norm_div,Complex.norm_real,Real.norm_of_nonneg ((half_pos hx).trans hy.1).le]
  exact div_le_div₀ ((norm_nonneg _).trans (b n y (Ioo_subset_Icc_self hy))) (b n y (Ioo_subset_Icc_self hy))
    (half_pos hx) hy.1.le

theorem system (hx : 0 < x) (hw : w.re = 0) :
    HasDerivAt (besselJ w) (first w x / (x:ℂ)) x ∧
    HasDerivAt (first w) ((w^2 - (x:ℂ)^2) * besselJ w x / (x:ℂ)) x := by
  obtain ⟨u,hu,hb⟩ := bounds (half_pos hx) hw
  have hs : Summable (fun n => coeff n w x) := (series_abs hx hw).of_norm
  have h1 : Summable (fun n => a w n * coeff n w x) :=
    .of_norm_bounded hu fun n => (hb n x ⟨by linarith,by linarith⟩).1
  constructor
  · exact dsum (f := fun n => coeff n w) (g := fun n y => a w n * coeff n w y)
      hx hu (fun n y hy => (hb n y hy).1) (fun n _ hy => dc hy w n) hs
  · have hprev : ∑' n, prev (fun k => coeff k w x) n = besselJ w x := by
      rw [(prev_sum hs).tsum_eq_zero_add]
      simp only [prev, zero_add]
      rfl
    have hsum : (∑' n, a w n ^ 2 * coeff n w x) = (w^2 - (x:ℂ)^2) * besselJ w x := by
      simp_rw [eq2 hx hw]
      rw [(hs.mul_left (w^2)).tsum_sub ((prev_sum hs).mul_left ((x:ℂ)^2)),
          tsum_mul_left, tsum_mul_left, hprev, sub_mul]
      rfl
    rw [← hsum]
    refine dsum (f := fun n y => a w n * coeff n w y) (g := fun n y => a w n ^ 2 * coeff n w y)
      hx hu (fun n y hy => (hb n y hy).2) ?_ h1
    intro n y hy
    rw [sq, mul_assoc, mul_div_assoc]
    exact (dc hy w n).const_mul _

theorem single (t : ℝ) (hw : w.re = 0) (hw2 : w^2 = -(4:ℂ) * (t:ℂ)^2) (hx : 0 < x) :
    R75.Equation 1 t x (besselJ w) (first w) := by
  have h : -(R75.pole 1 t x:ℂ) = w^2 - (x:ℂ)^2 := by unfold R75.pole; rw [hw2]; push_cast; ring
  unfold R75.Equation
  rw [h]
  exact system hx hw

theorem equation (t : ℝ) : ∃ W : ℝ → ℂ, ∀ x : ℝ, 0 < x →
    R75.Equation 1 t x (Green75.J t) W := by
  let w := 2*Complex.I*(t:ℂ)
  let c := 2 * (Real.pi:ℂ) * Complex.I / Complex.sinh (Real.pi*(t:ℂ))
  have hw : w.re = 0 := by simp [w]
  have hw2 : w^2 = -(4:ℂ) * (t:ℂ)^2 := by
    unfold w
    rw [mul_pow, mul_pow, Complex.I_sq]; ring
  refine ⟨fun x => c * (first w x - first (-w) x), ?_⟩
  intro x hx
  have p := single t hw hw2 hx
  have m := single (w := -w) t (by simp [hw]) (by rw [neg_sq, hw2]) hx
  constructor
  · change HasDerivAt (fun y => c * (besselJ w y - besselJ (-w) y)) _ x
    convert (p.1.sub m.1).const_mul c using 1 <;> ring
  · change HasDerivAt _ (-(R75.pole 1 t x:ℂ) * (c * (besselJ w x - besselJ (-w) x)) / x) x
    convert (p.2.sub m.2).const_mul c using 1 <;> ring

/-- All differential equations are now supplied by the series and integral definitions. -/
def BoundsOnly : Prop :=
  (∀ t : ℝ, 16 < t → ∀ x : ℝ, 0 < x → x ≤ t/2 →
    R75.Strip t x ‖Green75.J t x‖ ∧ R75.Strip t x ‖Green75.K t x‖) ∧
  ∀ X Y : ℝ, 0 < X → 0 < Y → Y < X → ∀ g, Test24 X Y g → ∀ t : ℝ, 0 < t →
    R75.FourierCut Y ‖tildeJ g t‖ ∧ R75.FourierCut Y ‖checkK g t‖

theorem toRemaining (b : BoundsOnly) : KEquation75.Remaining := by
  refine ⟨?_, b.2⟩
  intro t ht
  obtain ⟨w, hw⟩ := equation t
  exact ⟨⟨w, fun x hx hxt => ⟨hw x hx, (b.1 t ht x hx hxt).1⟩⟩,
    fun x hx hxt => (b.1 t ht x hx hxt).2⟩

theorem exact_jk75 (a : BoundsOnly) (trace : T17Bridge74.Printed)
    (sieve : Lock72.expect39) (r : Lock72.expect27) (m : Lock72.expectM)
    (h : Lock72.expectH) (g : Audit217.StandardGRH) (k : Lock64.gapExpected) :
    LockTrace60.requested :=
  KEquation75.exact_k75 (toRemaining a) trace sieve r m h g k
end GoldbachBelowTwo.Hydra051.JEquation75
