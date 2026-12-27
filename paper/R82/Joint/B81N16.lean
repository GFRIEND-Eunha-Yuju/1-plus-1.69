import A81N11
import Vendor.GoldbachLean.LeanLab.PNTPort.PsiChi.Unsmooth
import A81N05
import Page81
import A79N11
import Vendor.GoldbachLean.LeanLab.PNTPort.PsiChi.Assembly

/-! Explicit parameters for a nonprincipal contour.  All widths and
prices are functions of the real abscissa X, independently of the grid. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 32768
set_option exponentiation.threshold 512
namespace Article169.B81N16
open Real
open private Article169.A81N11.log_four Article169.A81N11.smooth_size
  Article169.A81N11.width_small Article169.A81N11.height from A81N11

def y (X : ℝ) := log X
def L (X : ℝ) := 100 * log (y X)
def w (X : ℝ) := A81N11.width (L X)
def ε (X : ℝ) := (y X ^ 16)⁻¹
def T (X : ℝ) := y X ^ 40

variable {X a : ℝ}

theorem log_bounds (hy : 10^38 ≤ y X) : 1 ≤ log (y X) ∧ 100 ≤ L X := by
  have h : 1 ≤ log (y X) := by
    rw [le_log_iff_exp_le (by linarith : 0 < y X)]
    linarith only [exp_one_lt_d9,hy]
  exact ⟨h,by unfold L; linarith only [h]⟩

theorem width_bounds (hy : 10^38 ≤ y X) : 0 < w X ∧ w X ≤ 1/6 :=
  Article169.A81N11.width_small (by linarith only [(log_bounds hy).2] : 1 ≤ L X)

theorem strip (hy : 10^38 ≤ y X) :
    1/2 ≤ 1 - w X ∧ 1 - w X < 1 - w X / 2 ∧ 1 - w X / 2 < 1 := by
  obtain ⟨hp,hu⟩ := width_bounds hy
  exact ⟨by linarith, by linarith, by linarith⟩

theorem height (hy : 10^38 ≤ y X) :
    3 < T X ∧ 1000 * (2 * (T X + 1) + 5)^2 ≤ exp (L X) := by
  refine ⟨?_, Article169.A81N11.height hy⟩
  unfold T
  exact lt_of_lt_of_le (by linarith : 3 < y X)
    (le_self_pow₀ (by linarith : 1 ≤ y X) (by decide : 40 ≠ 0))

theorem smoothing (hx : 2 ≤ X) (hy : 10^38 ≤ y X) :
    0 < ε X ∧ ε X ≤ 1/2 ∧ 2 ≤ X * ε X := by
  have hx0 : 0 < X := by linarith
  have hx3 : 3 < X := by
    have h := log_le_sub_one_of_pos hx0
    unfold y at hy
    linarith
  have hy0 : 0 < y X := by linarith
  have ht : 2 ≤ y X ^ 16 := (show 2 ≤ y X by linarith).trans
    (le_self_pow₀ (by linarith) (by decide : 16 ≠ 0))
  exact ⟨inv_pos.mpr (pow_pos hy0 _),by
    rw [ε,← one_div]
    exact one_div_le_one_div_of_le (by norm_num) ht,
    Article169.A81N11.smooth_size hx3 hy⟩

/-- Even a sixth of the given width pays for two powers of the height.
The scalar cost is 80 * 6 * 2 * 10^7 * 100 = 960000000000. -/
theorem exponent (hy : 10^38 ≤ y X) :
    80 * log (y X) ≤ y X * (w X / 6) := by
  have hl : 0 < log (y X) := by linarith only [(log_bounds hy).1]
  rw [w,A81N11.width,L,← mul_div_assoc,le_div_iff₀ (by norm_num : (0:ℝ) < 6),
    ← div_eq_mul_one_div,le_div_iff₀ (by positivity)]
  linarith only [Article169.A81N11.log_four hy,sq_nonneg (log (y X))]

theorem power (hx : 2 ≤ X) (hy : 10^38 ≤ y X) (ha : a ≤ 1 - w X / 6) :
    X ^ a ≤ X / T X ^ 2 := by
  have hx0 : 0 < X := by linarith
  have hy0 : 0 < y X := by linarith
  refine (rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ X) ha).trans ?_
  rw [rpow_sub hx0,rpow_one]
  unfold T
  apply div_le_div_of_nonneg_left hx0.le (by positivity)
  rw [rpow_def_of_pos hx0,← log_le_iff_le_exp (by positivity),log_pow,log_pow]
  change (↑(2:ℕ):ℝ) * (↑(40:ℕ) * log (y X)) ≤ y X * (w X / 6)
  push_cast
  linarith only [exponent hy]

theorem half_power (hx : 2 ≤ X) (hy : 10^38 ≤ y X) :
    X ^ (1 - w X / 2) ≤ X / T X ^ 2 :=
  power hx hy (by linarith only [(width_bounds hy).1])

/-- No choice of a hidden Mellin constant. The factor 1800 is the
one in the decay estimate for the polynomial bump of A81N11. -/
def cost (X a M₀ M : ℝ) : ℝ :=
  1800 / (2 * π * ε X) *
    (2 * exp 1 * M₀ * X / T X + 4 * π * M * X ^ a + 3 * exp 1 * M * X / T X ^ 2)

theorem cost_le (hx : 2 ≤ X) (hy : 10^38 ≤ y X) (ha : X ^ a ≤ X / T X ^ 2)
    {M₀ M : ℝ} (h₀ : M₀ ≤ y X ^ 2) (hm : M ≤ y X ^ 2) :
    cost X a M₀ M ≤ 9300 * X / y X ^ 22 := by
  have hx0 : 0 < X := by linarith
  have hy0 : 0 < y X := by linarith
  have ht : 1 ≤ T X := by linarith only [(height hy).1]
  have ht0 : 0 < T X := by linarith
  have he := (smoothing hx hy).1
  have hp : 1800 / (2 * π * ε X) ≤ 300 * y X ^ 16 := by
    calc
      _ ≤ 1800 / (2 * 3 * ε X) := by
        apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
        gcongr
        exact pi_gt_three.le
      _ = _ := by unfold ε; field_simp; ring
  have hT : X / T X ^ 2 ≤ X / T X :=
    div_le_div_of_nonneg_left hx0.le ht0 (le_self_pow₀ ht (by decide))
  have h3 : exp 1 ≤ 3 := by linarith only [exp_one_lt_d9]
  have h4 : π ≤ 4 := pi_lt_four.le
  have hpow : 0 ≤ X^a := (rpow_pos_of_pos hx0 a).le
  unfold cost
  calc
    _ ≤ 1800 / (2 * π * ε X) *
        (2 * exp 1 * y X ^ 2 * X / T X + 4 * π * y X ^ 2 * X ^ a +
          3 * exp 1 * y X ^ 2 * X / T X ^ 2) := by gcongr
    _ ≤ (300 * y X ^ 16) * (2 * 3 * y X ^ 2 * (X / T X) +
        4 * 4 * y X ^ 2 * (X / T X) + 3 * 3 * y X ^ 2 * (X / T X)) := by
      rw [mul_div_assoc (2 * exp 1 * y X ^ 2),mul_div_assoc (3 * exp 1 * y X ^ 2)]
      have hax := ha.trans hT
      gcongr
    _ = _ := by unfold T; field_simp; ring

theorem cost_tiny (hx : 2 ≤ X) (hy : 10^38 ≤ y X) (ha : a ≤ 1 - w X / 6)
    {M₀ M : ℝ} (h₀ : M₀ ≤ y X ^ 2) (hm : M ≤ y X ^ 2) :
    cost X a M₀ M ≤ X / (10^300 * y X ^ 14) := by
  have hx0 : 0 < X := by linarith
  have hy0 : 0 < y X := by linarith
  have h8 : (9300:ℝ) * 10^300 ≤ y X ^ 8 :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hy 8)
  refine (cost_le hx hy (power hx hy ha) h₀ hm).trans ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right h8 (show 0 ≤ X * y X ^ 14 by positivity)]

theorem price (hx : 2 ≤ X) (hy : 10^38 ≤ y X) (ha : a ≤ 1 - w X / 6) :
    1800 / (2 * π * ε X) *
      (2 * exp 1 * y X ^ 2 * X / T X + 4 * π * y X ^ 2 * X ^ a +
        3 * exp 1 * y X ^ 2 * X / T X ^ 2) ≤ 0.1 * X / y X ^ 14 := by
  have hx0 : 0 < X := by linarith
  have hy0 : 0 < y X := by linarith
  refine (cost_tiny hx hy ha le_rfl le_rfl).trans ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [show 0 < X * y X ^ 14 by positivity]

theorem half_price (hx : 2 ≤ X) (hy : 10^38 ≤ y X) :
    1800 / (2 * π * ε X) *
      (2 * exp 1 * y X ^ 2 * X / T X + 4 * π * y X ^ 2 * X ^ (1 - w X / 2) +
        3 * exp 1 * y X ^ 2 * X / T X ^ 2) ≤ 0.1 * X / y X ^ 14 :=
  price hx hy (by linarith only [(width_bounds hy).1])

/-- Any vertical line displaced by at least a sixth of the width. -/
theorem general (hx : 2 ≤ X) (hy : 10^38 ≤ log X) (ha : a ≤ 1 - w X / 6) :
    X ^ a ≤ X / T X ^ 2 ∧
    1800 / (2 * π * ε X) *
      (2 * exp 1 * y X ^ 2 * X / T X + 4 * π * y X ^ 2 * X ^ a +
        3 * exp 1 * y X ^ 2 * X / T X ^ 2) ≤ 0.1 * X / y X ^ 14 :=
  ⟨power hx hy ha,price hx hy ha⟩

structure Bounds (X : ℝ) : Prop where
  large : 3 < X
  tall : 10^38 ≤ y X
  left : 1 / 2 ≤ 1 - w X
  inside : 1 - w X < 1 - w X / 2
  right : 1 - w X / 2 < 1
  pos : 0 < ε X
  small : ε X ≤ 1 / 2
  scale : 2 ≤ X * ε X
  high : 3 < T X
  envelope : 1000 * (2 * (T X + 1) + 5)^2 ≤ exp (L X)
  saving : X ^ (1 - w X / 2) ≤ X / T X ^ 2
  bound : 1800 / (2 * π * ε X) *
      (2 * exp 1 * y X ^ 2 * X / T X + 4 * π * y X ^ 2 * X ^ (1 - w X / 2) +
       3 * exp 1 * y X ^ 2 * X / T X ^ 2) ≤ 0.1 * X / y X ^ 14

theorem parameters (hx : 2 ≤ X) (hy : 10^38 ≤ log X) : Bounds X := by
  obtain ⟨hl,hm,hr⟩ := strip (X := X) hy
  obtain ⟨hp,hs,hc⟩ := smoothing hx hy
  obtain ⟨ht,hL⟩ := height (X := X) hy
  have h3 : 3 < X := by linarith only [hy,log_le_sub_one_of_pos (show 0 < X by linarith)]
  exact ⟨h3,hy,hl,hm,hr,hp,hs,hc,ht,hL,half_power hx hy,half_price hx hy⟩

open Wider51

theorem node_bounds {N k : ℕ} (hn : threshold ≤ N) (hk : k ≠ 0) :
    Bounds (A78N12.node N k : ℝ) := by
  obtain ⟨hx,hy,_⟩ := Small80.at_node hn hk
  exact parameters hx hy

open LeanLab.PNTPort LeanLab.PNTPort.PsiChi
open ArithmeticFunction (vonMangoldt vonMangoldt_le_log)
open private Article169.A81N11.bump Article169.A81N11.bump_nn Article169.A81N11.supp
  Article169.A81N11.bump_mass Article169.A81N11.decay from A81N11

/-- The numerical weight in cost applies to the very same smoothing kernel. -/
theorem mellin_bound (hx : 2 ≤ X) (hy : 10^38 ≤ log X) (s : ℂ)
    (hl : 1/2 ≤ s.re) (hu : s.re ≤ 2) :
    ‖mellin (fun x ↦ (Smooth1 Article169.A81N11.bump (ε X) x : ℂ)) s‖ ≤
      1800 * (ε X * ‖s‖ ^ 2)⁻¹ := by
  obtain ⟨he,he',_⟩ := smoothing hx hy
  exact Article169.A81N11.decay he (by linarith) (by linarith) hu

variable {q : ℕ} [NeZero q]

def weighted (χ : DirichletCharacter ℂ q) (X : ℝ) : ℂ :=
  ∑' n : ℕ, χ (n : ZMod q) * vonMangoldt n * Smooth1 Article169.A81N11.bump (ε X) (n / X)

/-- The interval of length 3 X ε contains at most (7/2) X ε integers.
Bounding log(2X) by (8/7) log X gives the constant four. -/
theorem unsmooth (χ : DirichletCharacter ℂ q) (hx : 2 ≤ X) (hy : 10^38 ≤ y X) :
    ‖BV.psiChi X χ - weighted χ X‖ ≤ 4 * X / y X ^ 15 := by
  have hx0 : 0 < X := by linarith
  have hy0 : 0 < y X := by linarith
  obtain ⟨he,hu,hm⟩ := smoothing hx hy
  refine (unsmooth_le Article169.A81N11.bump_nn Article169.A81N11.supp Article169.A81N11.bump_mass χ hx0 he
    (show ε X < 1 by linarith)).trans ?_
  set u := X * (1 - ε X)
  set v := X * (1 + 2 * ε X)
  have hv : 0 ≤ v := by unfold v; positivity
  have huv : u ≤ v := mul_le_mul_of_nonneg_left (by linarith) hx0.le
  have hv2 : v ≤ 2 * X := by
    rw [mul_comm (2:ℝ)]
    exact mul_le_mul_of_nonneg_left (by linarith) hx0.le
  have hc : ((Finset.Ioc ⌊u⌋₊ ⌊v⌋₊).card : ℝ) ≤ 7/2 * (X * ε X) := by
    rw [Nat.card_Ioc,Nat.cast_sub (Nat.floor_le_floor huv)]
    have hd : v - u = 3 * (X * ε X) := by unfold u v; ring
    linarith only [hd,hm,Nat.lt_floor_add_one u,Nat.floor_le hv]
  rw [psi_sub_eq huv]
  calc
    _ ≤ ∑ _n ∈ Finset.Ioc ⌊u⌋₊ ⌊v⌋₊, 8/7 * y X := by
      apply Finset.sum_le_sum
      intro n hn
      obtain ⟨hnl,hnu⟩ := Finset.mem_Ioc.mp hn
      have hn0 : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hn2 : (n : ℝ) ≤ 2 * X := (Nat.cast_le.mpr hnu).trans ((Nat.floor_le hv).trans hv2)
      refine vonMangoldt_le_log.trans ((log_le_log hn0 hn2).trans ?_)
      rw [log_mul (by norm_num) hx0.ne']
      change log 2 + y X ≤ 8/7 * y X
      linarith only [hy,log_two_lt_d9]
    _ ≤ (7/2 * (X * ε X)) * (8/7 * y X) := by
      rw [Finset.sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hc (by positivity)
    _ = _ := by unfold ε; field_simp; ring

/-- Simultaneous cost of the explicit contour terms and removing the weight.
There is no character-theoretic hypothesis in this estimate. -/
theorem total_price (χ : DirichletCharacter ℂ q) (hx : 2 ≤ X) (hy : 10^38 ≤ y X)
    (ha : a ≤ 1 - w X / 6) {M₀ M : ℝ} (h₀ : M₀ ≤ y X ^ 2) (hm : M ≤ y X ^ 2) :
    ‖BV.psiChi X χ - weighted χ X‖ + cost X a M₀ M ≤ 5 * X / y X ^ 15 := by
  have hx0 : 0 < X := by linarith
  have hy0 : 0 < y X := by linarith
  have h7 : 9300 ≤ y X ^ 7 :=
    le_trans (show 9300 ≤ y X by linarith) (le_self_pow₀ (by linarith) (by decide))
  have h : 9300 * X / y X ^ 22 ≤ X / y X ^ 15 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right h7 (show 0 ≤ X * y X ^ 15 by positivity)]
  refine (add_le_add (unsmooth χ hx hy) ((cost_le hx hy (power hx hy ha) h₀ hm).trans h)).trans_eq ?_
  ring

/- The following two local proofs adapt the rectangle argument in
   PNTPort/PsiChi/Contour.lean (U-5204, Apache-2.0) and the Dirichlet series
   comparison in PNTPort/PsiChi/Assembly.lean (U-5205). We need control of
   both constants, which are existential in those statements. -/
section Effective
open Set Function Filter Complex MeasureTheory LeanLab.PNTPort.DirichletZF
open scoped LSeries.notation
local notation "Λ" => vonMangoldt
local notation "𝓜" => mellin

private theorem contour_explicit {SmoothingF : ℝ → ℝ} {C : ℝ} (Cpos : 0 < C)
    (hdecay : ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ s : ℂ, 1/2 ≤ s.re → s.re ≤ 2 →
      ‖𝓜 (fun x ↦ (Smooth1 SmoothingF ε x : ℂ)) s‖ ≤ C * (ε * ‖s‖ ^ 2)⁻¹)
    (diffSmoothingF : ContDiff ℝ 1 SmoothingF)
    (SmoothingFpos : ∀ x > 0, 0 ≤ SmoothingF x)
    (suppSmoothingF : Function.support SmoothingF ⊆ Icc (1 / 2) 2)
    (mass_one : ∫ x in Ioi (0 : ℝ), SmoothingF x / x = 1) :
    ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N), χ ≠ 1 →
      ∀ X ε σ₁ T M₀ M : ℝ, 3 < X → 0 < ε → ε < 1 → 1 / 2 ≤ σ₁ → σ₁ < 1 → 1 ≤ T →
      0 ≤ M₀ → 0 ≤ M →
      (∀ s ∈ Rectangle ((σ₁ : ℂ) - I * T) (((1 + (Real.log X)⁻¹ : ℝ) : ℂ) + I * T),
        DirichletCharacter.LFunction χ s ≠ 0) →
      (∀ t : ℝ, ‖deriv (DirichletCharacter.LFunction χ) (((1 + (Real.log X)⁻¹ : ℝ) : ℂ) + t * I) /
        DirichletCharacter.LFunction χ (((1 + (Real.log X)⁻¹ : ℝ) : ℂ) + t * I)‖ ≤ M₀) →
      (∀ t : ℝ, |t| ≤ T → ‖deriv (DirichletCharacter.LFunction χ) ((σ₁ : ℂ) + t * I) /
        DirichletCharacter.LFunction χ ((σ₁ : ℂ) + t * I)‖ ≤ M) →
      (∀ σ : ℝ, σ₁ ≤ σ → σ ≤ 1 + (Real.log X)⁻¹ →
        ‖deriv (DirichletCharacter.LFunction χ) ((σ : ℂ) + T * I) /
          DirichletCharacter.LFunction χ ((σ : ℂ) + T * I)‖ ≤ M ∧
        ‖deriv (DirichletCharacter.LFunction χ) ((σ : ℂ) + (-T) * I) /
          DirichletCharacter.LFunction χ ((σ : ℂ) + (-T) * I)‖ ≤ M) →
      ‖∑' n : ℕ, χ (n : ZMod N) * Λ n * Smooth1 SmoothingF ε (n / X)‖ ≤
        C / (2 * π * ε) * (2 * Real.exp 1 * M₀ * X / T + 4 * π * M * X ^ σ₁ +
          3 * Real.exp 1 * M * X / T ^ 2) := by
  intro N _ χ hχ X ε σ₁ T M₀ M hX εpos ε1 hσ₁ hσ₁1 hT hM₀0 hM0 hzero hM₀ hleft hhor
  set σ₀ : ℝ := 1 + (Real.log X)⁻¹ with hσ₀
  have hX0 : 0 < X := by linarith
  have log_gt : 1 < Real.log X := logt_gt_one hX.le
  have hσ₀1 : 1 < σ₀ := by
    have : 0 < (Real.log X)⁻¹ := inv_pos.mpr (by linarith)
    linarith
  have hσ₀2 : σ₀ ≤ 2 := by
    have : (Real.log X)⁻¹ < 1 := inv_lt_one_of_one_lt₀ log_gt
    linarith
  have hXσ₀ : X ^ σ₀ = Real.exp 1 * X := rpow_sigma0 hX
  set f := SmoothedChiIntegrand χ SmoothingF ε X with hf
  have hT0 : 0 < T := by linarith
  -- the Mellin bound in the form used below
  have hMel : ∀ s : ℂ, 1 / 2 ≤ s.re → s.re ≤ 2 →
      ‖𝓜 (fun x ↦ (Smooth1 SmoothingF ε x : ℂ)) s‖ ≤ C * (ε * ‖s‖ ^ 2)⁻¹ :=
    hdecay ε εpos ε1
  have re_line : ∀ σ t : ℝ, ((σ : ℂ) + t * I).re = σ := by intro σ t; simp
  have im_line : ∀ σ t : ℝ, ((σ : ℂ) + t * I).im = t := by intro σ t; simp
  -- pointwise bound on the line σ₀
  have hline : ∀ t : ℝ, ‖f ((σ₀ : ℂ) + t * I)‖ ≤
      M₀ * C * ε⁻¹ * (‖(σ₀ : ℂ) + t * I‖ ^ 2)⁻¹ * (Real.exp 1 * X) := by
    intro t
    have h := integrand_norm_le χ hX0 (hMel _ (by rw [re_line]; linarith) (by rw [re_line]; linarith))
      (hM₀ t)
    rw [re_line, hXσ₀] at h
    calc _ ≤ _ := h
      _ = _ := by rw [mul_inv]; ring
  have hLne : ∀ t : ℝ, DirichletCharacter.LFunction χ ((σ₀ : ℂ) + t * I) ≠ 0 := fun t ↦
    DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) (by rw [re_line]; linarith)
  have hcont : Continuous fun t : ℝ ↦ f ((σ₀ : ℂ) + t * I) := by
    rw [continuous_iff_continuousAt]; intro t
    have hd := integrand_differentiableAt hχ diffSmoothingF SmoothingFpos suppSmoothingF mass_one
      hX0 εpos ε1 (s := (σ₀ : ℂ) + t * I) (by rw [re_line]; linarith) (hLne t)
    exact ContinuousAt.comp (g := f) hd.continuousAt
      (by fun_prop : ContinuousAt (fun t : ℝ ↦ (σ₀ : ℂ) + t * I) t)
  have hint : Integrable fun t : ℝ ↦ f ((σ₀ : ℂ) + t * I) := by
    refine Integrable.mono' ((integrable_inv_one_add_sq).const_mul
      (M₀ * C * ε⁻¹ * 4 * (Real.exp 1 * X))) hcont.aestronglyMeasurable
      (Eventually.of_forall fun t ↦ ?_)
    refine (hline t).trans ?_
    have h4 := inv_normSq_le_one_add σ₀ t (by linarith)
    have hk : 0 ≤ M₀ * C * ε⁻¹ := by positivity
    have hk2 : 0 ≤ Real.exp 1 * X := by positivity
    calc M₀ * C * ε⁻¹ * (‖(σ₀ : ℂ) + t * I‖ ^ 2)⁻¹ * (Real.exp 1 * X)
        ≤ M₀ * C * ε⁻¹ * (4 * (1 + t ^ 2)⁻¹) * (Real.exp 1 * X) := by gcongr
      _ = _ := by ring
  have hσ₁σ₀ : σ₁ ≤ σ₀ := by linarith
  have hX1 : 1 ≤ X := by linarith
  -- holomorphy on the rectangle and Cauchy
  have hholo : HolomorphicOn f (Rectangle ((σ₁ : ℂ) - I * T) ((σ₀ : ℂ) + I * T)) := by
    intro s hs
    have hs' := hs
    simp only [Rectangle, Complex.mem_reProdIm] at hs'
    have hre : σ₁ ≤ s.re := by
      have h1 := hs'.1
      simp only [sub_re, ofReal_re, mul_re, I_re, ofReal_im, I_im, zero_mul, mul_zero, sub_zero,
        add_re, sub_self, add_zero] at h1
      rw [Set.uIcc_of_le hσ₁σ₀] at h1
      exact h1.1
    exact (integrand_differentiableAt hχ diffSmoothingF SmoothingFpos suppSmoothingF mass_one
      hX0 εpos ε1 (by linarith) (hzero s hs)).differentiableWithinAt
  have hrect := HolomorphicOn.vanishesOnRectangle hholo subset_rfl
  simp only [RectangleIntegral, sub_re, ofReal_re, mul_re, I_re, ofReal_im, I_im, zero_mul,
    mul_zero, sub_zero, add_re, one_mul, sub_self, add_zero, sub_im, mul_im, add_im, zero_add,
    zero_sub] at hrect
  have hsplit := verticalIntegral_split_three (f := f) (σ := σ₀) (-T) T hint
  have hV : VerticalIntegral f σ₀ =
      I • (∫ t in Iic (-T), f (σ₀ + t * I)) + VIntegral f σ₁ (-T) T -
        HIntegral f σ₁ σ₀ (-T) + HIntegral f σ₁ σ₀ T + I • ∫ t in Ici T, f (σ₀ + t * I) := by
    rw [hsplit]
    have : VIntegral f σ₀ (-T) T =
        VIntegral f σ₁ (-T) T - HIntegral f σ₁ σ₀ (-T) + HIntegral f σ₁ σ₀ T := by
      linear_combination hrect
    rw [this]; abel
  -- the tails
  set K := M₀ * C * ε⁻¹ * (Real.exp 1 * X) with hK
  have hK0 : 0 ≤ K := by positivity
  have hpt : ∀ t : ℝ, 0 < t → ‖f ((σ₀ : ℂ) + t * I)‖ ≤ K * t ^ (-2 : ℝ) ∧
      ‖f ((σ₀ : ℂ) + (-t) * I)‖ ≤ K * t ^ (-2 : ℝ) := by
    intro t ht
    have e : t ^ (-2 : ℝ) = 1 / t ^ 2 := by
      rw [Real.rpow_neg ht.le, one_div]; norm_cast
    have hk : 0 ≤ M₀ * C * ε⁻¹ := by positivity
    have hk2 : 0 ≤ Real.exp 1 * X := by positivity
    constructor
    · refine (hline t).trans ?_
      have := inv_normSq_le_t σ₀ t ht.ne'
      rw [e, hK]
      calc M₀ * C * ε⁻¹ * (‖(σ₀ : ℂ) + t * I‖ ^ 2)⁻¹ * (Real.exp 1 * X)
          ≤ M₀ * C * ε⁻¹ * (1 / t ^ 2) * (Real.exp 1 * X) := by gcongr
        _ = _ := by ring
    · have h1 := hline (-t)
      push_cast at h1
      refine h1.trans ?_
      have := inv_normSq_le_t σ₀ (-t) (by linarith)
      push_cast at this
      rw [e, hK]
      calc M₀ * C * ε⁻¹ * (‖(σ₀ : ℂ) + -(t : ℂ) * I‖ ^ 2)⁻¹ * (Real.exp 1 * X)
          ≤ M₀ * C * ε⁻¹ * (1 / (-t) ^ 2) * (Real.exp 1 * X) := by gcongr
        _ = _ := by ring
  have htail1 : ‖∫ t in Ici T, f (σ₀ + t * I)‖ ≤ K / T := by
    rw [integral_Ici_eq_integral_Ioi]
    exact tail_le hT0 hK0 fun t ht ↦ (hpt t (by linarith)).1
  have htail2 : ‖∫ t in Iic (-T), f (σ₀ + t * I)‖ ≤ K / T := by
    rw [← integral_comp_neg_Ioi]
    refine tail_le hT0 hK0 fun t ht ↦ ?_
    have := (hpt t (by linarith)).2
    push_cast at this ⊢
    exact this
  -- the left edge
  set KL := M * C * ε⁻¹ * 4 * X ^ σ₁ with hKL
  have hKL0 : 0 ≤ KL := by positivity
  have hleft' : ‖VIntegral f σ₁ (-T) T‖ ≤ KL * π := by
    simp only [VIntegral, norm_smul, Complex.norm_I, one_mul]
    have hb : ∀ᵐ t, t ∈ Ioc (-T) T → ‖f ((σ₁ : ℂ) + t * I)‖ ≤ KL * (1 + t ^ 2)⁻¹ := by
      refine Eventually.of_forall fun t ht ↦ ?_
      have habs : |t| ≤ T := abs_le.mpr ⟨ht.1.le, ht.2⟩
      have h := integrand_norm_le χ hX0
        (hMel _ (by rw [re_line]; linarith) (by rw [re_line]; linarith)) (hleft t habs)
      rw [re_line] at h
      refine h.trans ?_
      have h4 := inv_normSq_le_one_add σ₁ t hσ₁
      have hk : 0 ≤ M * C * ε⁻¹ := by positivity
      have hXs : 0 ≤ X ^ σ₁ := by positivity
      rw [hKL, mul_inv]
      calc M * (C * (ε⁻¹ * (‖(σ₁ : ℂ) + t * I‖ ^ 2)⁻¹)) * X ^ σ₁
          = M * C * ε⁻¹ * (‖(σ₁ : ℂ) + t * I‖ ^ 2)⁻¹ * X ^ σ₁ := by ring
        _ ≤ M * C * ε⁻¹ * (4 * (1 + t ^ 2)⁻¹) * X ^ σ₁ := by gcongr
        _ = _ := by ring
    have hii : IntervalIntegrable (fun t : ℝ ↦ KL * (1 + t ^ 2)⁻¹) volume (-T) T :=
      (integrable_inv_one_add_sq.const_mul KL).intervalIntegrable
    refine (intervalIntegral.norm_integral_le_of_norm_le (by linarith) hb hii).trans ?_
    rw [intervalIntegral.integral_of_le (by linarith), ← integral_univ_inv_one_add_sq,
      ← integral_const_mul]
    exact setIntegral_le_integral (integrable_inv_one_add_sq.const_mul KL)
      (Eventually.of_forall fun t ↦ by positivity)
  -- the horizontal edges
  set KH := M * C * ε⁻¹ * (T ^ 2)⁻¹ * (Real.exp 1 * X) with hKH
  have hhor' : ∀ y : ℝ, (y = T ∨ y = -T) → ‖HIntegral f σ₁ σ₀ y‖ ≤ KH * (3 / 2) := by
    intro y hy
    simp only [HIntegral]
    have hb : ∀ x ∈ Set.uIoc σ₁ σ₀, ‖f ((x : ℂ) + y * I)‖ ≤ KH := by
      intro x hx
      rw [Set.uIoc_of_le hσ₁σ₀] at hx
      have hM' : ‖deriv (DirichletCharacter.LFunction χ) ((x : ℂ) + y * I) /
          DirichletCharacter.LFunction χ ((x : ℂ) + y * I)‖ ≤ M := by
        rcases hy with rfl | rfl
        · exact (hhor x hx.1.le hx.2).1
        · have := (hhor x hx.1.le hx.2).2
          push_cast; exact this
      have h := integrand_norm_le χ hX0
        (hMel _ (by rw [re_line]; linarith [hx.1]) (by rw [re_line]; linarith [hx.2])) hM'
      rw [re_line] at h
      refine h.trans ?_
      have hy0 : y ≠ 0 := by rcases hy with rfl | rfl <;> [exact hT0.ne'; linarith]
      have h4 := inv_normSq_le_t x y hy0
      have hy2 : y ^ 2 = T ^ 2 := by rcases hy with rfl | rfl <;> ring
      rw [hy2] at h4
      have hXx : X ^ x ≤ Real.exp 1 * X := by
        rw [← hXσ₀]; exact Real.rpow_le_rpow_of_exponent_le hX1 hx.2
      have hk : 0 ≤ M * C * ε⁻¹ := by positivity
      rw [hKH, mul_inv]
      calc M * (C * (ε⁻¹ * (‖(x : ℂ) + y * I‖ ^ 2)⁻¹)) * X ^ x
          = M * C * ε⁻¹ * (‖(x : ℂ) + y * I‖ ^ 2)⁻¹ * X ^ x := by ring
        _ ≤ M * C * ε⁻¹ * (1 / T ^ 2) * (Real.exp 1 * X) := by gcongr
        _ = _ := by ring
    refine (intervalIntegral.norm_integral_le_of_norm_le_const hb).trans ?_
    have hKH0 : 0 ≤ KH := by positivity
    have : |σ₀ - σ₁| ≤ 3 / 2 := by rw [abs_of_nonneg (by linarith)]; linarith
    exact mul_le_mul_of_nonneg_left this hKH0
  -- assembly
  have hS := smoothedChebyshevChi_eq χ diffSmoothingF SmoothingFpos suppSmoothingF mass_one hX
    εpos ε1
  rw [← hS]
  simp only [VerticalIntegral']
  rw [norm_smul, hV]
  have hnorm : ‖(1 / (2 * π * I) : ℂ)‖ = 1 / (2 * π) := by
    rw [norm_div, norm_one, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  rw [hnorm]
  have htot : ‖I • (∫ t in Iic (-T), f (σ₀ + t * I)) + VIntegral f σ₁ (-T) T -
      HIntegral f σ₁ σ₀ (-T) + HIntegral f σ₁ σ₀ T + I • ∫ t in Ici T, f (σ₀ + t * I)‖ ≤
      K / T + KL * π + KH * (3 / 2) + KH * (3 / 2) + K / T := by
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (norm_add_le _ _).trans (add_le_add ?_ (hhor' T (Or.inl rfl)))
      refine (norm_sub_le _ _).trans (add_le_add ?_ (hhor' (-T) (Or.inr rfl)))
      refine (norm_add_le _ _).trans (add_le_add ?_ hleft')
      rw [norm_smul, Complex.norm_I, one_mul]; exact htail2
    · rw [norm_smul, Complex.norm_I, one_mul]; exact htail1
  have hpi : 0 < 2 * π := by positivity
  calc 1 / (2 * π) * ‖_‖ ≤ 1 / (2 * π) * (K / T + KL * π + KH * (3 / 2) + KH * (3 / 2) + K / T) :=
        mul_le_mul_of_nonneg_left htot (by positivity)
    _ = _ := by
        rw [hK, hKL, hKH]
        field_simp
        ring

theorem right_derivative (χ : DirichletCharacter ℂ q) {d : ℝ} (hd : 0 < d) (t : ℝ) :
    ‖deriv (DirichletCharacter.LFunction χ) (((1 + d : ℝ) : ℂ) + t * I) /
      DirichletCharacter.LFunction χ (((1 + d : ℝ) : ℂ) + t * I)‖ ≤ 1 / d + 6 := by
  set s : ℂ := ((1 + d : ℝ) : ℂ) + t * I with hsdef
  have hsre : s.re = 1 + d := by simp [hsdef]
  have hs : 1 < s.re := by rw [hsre]; linarith [hd]
  have hσ : 1 < ((1 + d : ℝ) : ℂ).re := by simp; linarith [hd]
  have e := LSeries_chi_vonMangoldt_eq χ hs
  have hn : ‖deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s‖ =
      ‖LSeries (↗χ * ↗Λ) s‖ := by rw [e, neg_div, norm_neg]
  rw [hn]
  have s1 := (DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ hs).norm
  have s2 := (ArithmeticFunction.LSeriesSummable_vonMangoldt hσ).norm
  have hterm : ∀ n, ‖LSeries.term (↗χ * ↗Λ) s n‖ ≤
      ‖LSeries.term (fun n ↦ (Λ n : ℂ)) ((1 + d : ℝ) : ℂ) n‖ := by
    intro n
    refine (LSeries.norm_term_le s (g := fun n ↦ (Λ n : ℂ)) ?_).trans
      (LSeries.norm_term_le_of_re_le_re _ (by rw [hsre]; simp) n)
    simp only [Pi.mul_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    exact mul_le_of_le_one_left ArithmeticFunction.vonMangoldt_nonneg (χ.norm_le_one _)
  have hle : ‖LSeries (↗χ * ↗Λ) s‖ ≤
      ∑' n, ‖LSeries.term (fun n ↦ (Λ n : ℂ)) ((1 + d : ℝ) : ℂ) n‖ :=
    (norm_tsum_le_tsum_norm s1).trans (s1.tsum_le_tsum hterm s2)
  have hre : ∑' n, ‖LSeries.term (fun n ↦ (Λ n : ℂ)) ((1 + d : ℝ) : ℂ) n‖ =
      (LSeries (fun n ↦ (Λ n : ℂ)) ((1 + d : ℝ) : ℂ)).re := by
    simp only [LSeries]
    rw [Complex.re_tsum (ArithmeticFunction.LSeriesSummable_vonMangoldt hσ)]
    congr 1; ext n; exact norm_term_vonMangoldt_real (1 + d) n
  exact hle.trans (hre.le.trans (A81N05.pole hd))
end Effective

open scoped Classical
open Complex (I)
open DirichletCharacter (LFunction)
open A80N05 (Pair low)
open A81N05 (cutoff bad heightLog)
open private Article169.A81N11.bump_smooth from A81N11

open Set Function Filter Complex MeasureTheory in
/-- For a strip with the stated pointwise control, the right edge, the Mellin
constant, the contour integration and the removal of the weight are all paid. -/
theorem psi_strip (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    (hx : 2 ≤ X) (hy : 10^38 ≤ y X) (hl : 1/2 ≤ a) (ha : a ≤ 1 - w X / 6)
    (hs : ∀ σ t : ℝ, a ≤ σ → σ ≤ 1 + (Real.log X)⁻¹ → |t| ≤ T X →
      LFunction χ (σ + I*t) ≠ 0 ∧
        ‖deriv (LFunction χ) (σ + I*t) / LFunction χ (σ + I*t)‖ ≤ y X ^ 2) :
    ‖BV.psiChi X χ‖ ≤ 5 * X / y X ^ 15 := by
  have b := parameters hx hy
  have he : ε X < 1 := by linarith only [b.small]
  have ht : 0 < T X := by linarith only [b.high]
  have hy0 : 0 < y X := by linarith
  have hr : a < 1 := by linarith only [ha,(width_bounds hy).1]
  have hr' : a ≤ 1 + (Real.log X)⁻¹ := hr.le.trans (le_add_of_nonneg_right (inv_nonneg.mpr hy0.le))
  have hw : ‖weighted χ X‖ ≤ cost X a (y X ^ 2) (y X ^ 2) := by
    refine contour_explicit (C := 1800) (SmoothingF := Article169.A81N11.bump) (by norm_num)
      (fun _ he he' _ h h' => Article169.A81N11.decay he he' (by linarith only [h]) h')
      Article169.A81N11.bump_smooth Article169.A81N11.bump_nn Article169.A81N11.supp
      Article169.A81N11.bump_mass q χ hχ X (ε X) a (T X) (y X^2) (y X^2)
      b.large b.pos he hl hr (by linarith only [b.high]) (sq_nonneg _) (sq_nonneg _)
      ?_ ?_ ?_ ?_
    · intro s h
      simp only [Rectangle,Complex.mem_reProdIm,Complex.sub_re,Complex.ofReal_re,
        Complex.mul_re,Complex.I_re,Complex.ofReal_im,Complex.I_im,zero_mul,mul_zero,
        sub_zero,Complex.add_re,sub_self,add_zero,Complex.sub_im,Complex.mul_im,
        Complex.add_im,zero_add,one_mul,zero_sub,Set.uIcc_of_le hr',
        Set.uIcc_of_le (neg_le_self ht.le),Set.mem_Icc] at h
      have hz := (hs s.re s.im h.1.1 h.1.2 (abs_le.mpr h.2)).1
      rw [mul_comm I,Complex.re_add_im] at hz
      exact hz
    · intro t
      refine (right_derivative χ (inv_pos.mpr hy0) t).trans ?_
      rw [one_div,inv_inv]
      nlinarith only [hy,sq_nonneg (y X - 2)]
    · intro t h
      rw [mul_comm (t : ℂ) I]
      exact (hs a t le_rfl hr' h).2
    · intro σ h h'
      rw [mul_comm (T X : ℂ) I,← Complex.ofReal_neg,mul_comm ((-T X : ℝ) : ℂ) I]
      exact ⟨(hs σ (T X) h h' (abs_of_pos ht).le).2,
        (hs σ (-T X) h h' (by rw [abs_neg,abs_of_pos ht])).2⟩
  have hu := total_price χ hx hy ha (M₀ := y X^2) (M := y X^2) le_rfl le_rfl
  exact (norm_le_norm_sub_add (BV.psiChi X χ) (weighted χ X)).trans
    ((add_le_add le_rfl hw).trans hu)

variable {N k : ℕ} {p : Pair}

/-- A uniform comparison of both height conventions on a slightly enlarged strip. -/
theorem height_log (hn : threshold ≤ N) (hy : 10^38 ≤ y X)
    (hN : log N ≤ 2 * y X) {t : ℝ} (ht : |t| ≤ T X + 1) :
    0 < heightLog N t ∧ heightLog N t ≤ L X := by
  have hy1 : 1 ≤ y X := by linarith
  have hQ := A81N05.cutoff_ge hn
  have hQ0 : 0 < cutoff N := by linarith
  have hQ8 : cutoff N ≤ y X ^ 8 := by
    have hn0 : 0 ≤ log N := by linarith only [Grid80.tall hn]
    calc
      _ ≤ 10^30 * (2 * y X) ^ 7 := by unfold cutoff; gcongr
      _ = (10^30 * 2^7) * y X ^ 7 := by ring
      _ ≤ y X * y X ^ 7 := mul_le_mul_of_nonneg_right (by linarith only [hy]) (by positivity)
      _ = _ := by ring
  have hQT : cutoff N ^ 2 ≤ T X := by
    refine (pow_le_pow_left₀ hQ0.le hQ8 2).trans ?_
    rw [← pow_mul]
    exact pow_le_pow_right₀ hy1 (by decide : 8*2 ≤ 40)
  have ht0 := (height hy).1
  unfold heightLog
  refine ⟨log_pos ?_,?_⟩
  · nlinarith only [sq_nonneg (cutoff N - 1),hQ,
      mul_nonneg (sq_nonneg (cutoff N)) (abs_nonneg t)]
  rw [log_le_iff_le_exp (by positivity)]
  calc
    _ ≤ 18 * T X * (T X + 1 + 3) := by gcongr
    _ ≤ 1000 * (2 * (T X + 1) + 5)^2 := by nlinarith only [ht0,sq_nonneg (T X)]
    _ ≤ _ := (height hy).2

/-- Uniform explicit control for low conductors on the whole strip if the
character is outside the Page set, and away from low heights otherwise. -/
theorem strip_derivative [NeZero p.1] (hn : threshold ≤ N) (hy : 10^38 ≤ y X)
    (hN : log N ≤ 2 * y X) (hp : p ∈ low N N) {σ t : ℝ}
    (hf : p ∉ bad N ∨ 1 / (13000000 * heightLog N t) ≤ |t|)
    (ht : |t| ≤ T X + 1) (hl : 1 - w X ≤ σ) (hu : σ ≤ 2) :
    LFunction p.2 (σ + I*t) ≠ 0 ∧
      ‖deriv (LFunction p.2) (σ + I*t) / LFunction p.2 (σ + I*t)‖ ≤ 2 * y X := by
  obtain ⟨h0,h1⟩ := height_log hn hy hN ht
  have hw : w X ≤ 1 / (13000000 * heightLog N t) := by
    unfold w A81N11.width
    exact one_div_le_one_div_of_le (by positivity) (by linarith only [h0,h1])
  have hn1 : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by have := above hn; omega)
  refine (A81N05.log_deriv hn hn1 le_rfl hp hf ((sub_le_sub_left hw 1).trans hl) hu).imp_right
    (fun h => h.trans ?_)
  calc
    _ ≤ 130016000 * L X ^ 2 := by gcongr
    _ ≤ 2 * y X := by
      unfold L
      linarith only [Article169.A81N11.log_four hy,sq_nonneg (log (y X))]

/-- In particular the analytic hypotheses of the contour estimate hold
for every low primitive character outside the single possible exception. -/
theorem psi_low (hn : threshold ≤ N) (hx : 2 ≤ X) (hy : 10^38 ≤ log X)
    (hN : log N ≤ 2 * log X) (hp : p ∈ low N N \ bad N) :
    ‖BV.psiChi X p.2‖ ≤ 5 * X / log X ^ 15 := by
  obtain ⟨hp,hb⟩ := Finset.mem_sdiff.mp hp
  have hpr := A80N05.in_packet.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
  let : NeZero p.1 := ⟨by have := hpr.1; omega⟩
  have hχ := BV.ne_one_of_isPrimitive hpr.1 hpr.2.2
  have hy' : 10^38 ≤ y X := hy
  obtain ⟨hl,hm,_⟩ := strip hy'
  refine psi_strip p.2 hχ hx hy (hl.trans hm.le)
    (by linarith only [(width_bounds hy').1]) ?_
  intro σ t hσ hσ' ht
  have hr : (log X)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith only [hy])
  exact (strip_derivative hn hy' hN hp (Or.inl hb) (by linarith only [ht] : |t| ≤ T X + 1)
    (hm.le.trans hσ) (by linarith only [hr,hσ'])).imp_right
      fun h => h.trans (by nlinarith only [hy',sq_nonneg (y X - 2)])

open A78N12 (node)

/-- On every nonzero node with the full common low-conductor cutoff. -/
theorem psi_node_all (hn : threshold ≤ N) (hk : k ≠ 0) (hp : p ∈ low N N \ bad N) :
    ‖BV.psiChi (node N k) p.2‖ ≤ 5 * (node N k : ℝ) / log (node N k) ^ 15 := by
  obtain ⟨hx,hy,_⟩ := Small80.at_node hn hk
  exact psi_low hn hx hy (by linarith only [hy,A80N05.node_log hn hk]) hp

theorem psi_node (hn : threshold ≤ N) (hk : k ≠ 0) (hp : p ∈ low N (node N k) \ bad N) :
    ‖BV.psiChi (node N k) p.2‖ ≤ 5 * (node N k : ℝ) / log (node N k) ^ 15 := by
  obtain ⟨hx,hy,_⟩ := Small80.at_node hn hk
  have hu : (node N k:ℝ) ≤ N := Nat.cast_le.mpr ((min_le_left _ _).trans (Nat.sub_le _ _))
  have h0 : 0 ≤ log (node N k) := by linarith
  have h := log_le_log (by linarith only [hx] : 0 < (node N k:ℝ)) hu
  obtain ⟨hp,hb⟩ := Finset.mem_sdiff.mp hp
  obtain ⟨ha,hd⟩ := Finset.mem_filter.mp hp
  exact psi_node_all hn hk (Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨ha,hd.trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 h 7) (by norm_num))⟩,hb⟩)

open Finset
open A80N05 (proj small abs_proj)
open Small80 (bill)

/-- The mass bound pays for the entire complement of the possible Page
exception, even when a correction is retained on that exception. -/
theorem bill_reduced (hn : threshold ≤ N) (hk : k ≠ 0)
    (f : Pair → ℝ) (hf : ∀ p ∈ low N (node N k) \ bad N, f p = 0) :
    bill N (node N k) f ≤ 6 * 10^30 * node N k / log (node N k) ^ 8 +
      ∑ p ∈ low N (node N k) ∩ bad N, |proj (node N k) N p - f p| / p.1.totient := by
  obtain ⟨hx,hy,_⟩ := Small80.at_node hn hk
  set x := (node N k : ℝ) with ex
  have hx0 : 0 < x := by linarith
  have h0 : 0 < log x := by linarith
  have hs : low N x ∩ bad N ⊆ low N x := inter_subset_left
  have hu : low N x \ (low N x ∩ bad N) ⊆ low N x := sdiff_subset
  have hw := (sum_le_sum_of_subset_of_nonneg (f := fun p : Pair => (p.1.totient:ℝ)⁻¹)
    hu (fun _ _ _ => by positivity)).trans
      ((Small80.mass N x).resolve_right (not_lt.mpr h0.le))
  have h : ∑ p ∈ low N x \ (low N x ∩ bad N), |proj x N p - f p| / p.1.totient ≤
      5 * x / log x ^ 15 * Large80.bound x := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hw (by positivity))
    rw [mul_sum]
    refine sum_le_sum fun p hp => ?_
    obtain ⟨hp,ha⟩ := mem_sdiff.mp hp
    have hz : p ∈ low N x \ bad N :=
      mem_sdiff.mpr ⟨hp,fun h => ha (mem_inter.mpr ⟨hp,h⟩)⟩
    rw [hf p hz,sub_zero,div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right ((abs_proj x N p).trans (psi_node hn hk hz)) (by positivity)
  rw [Small80.bill,small,← sum_sdiff hs,← add_assoc]
  refine add_le_add ((add_le_add (A81N11.psi_node hn hk) h).trans ?_) le_rfl
  change x / log x ^ 14 + 5 * x / log x ^ 15 * Large80.bound x ≤ 6 * 10^30 * x / log x ^ 8
  have h6 : 1 ≤ log x ^ 6 := one_le_pow₀ (by linarith)
  unfold Large80.bound
  field_simp
  linarith only [h6]

private theorem proj_bound (x : ℝ) (N : ℕ) (p : Pair) :
    |proj x N p| ≤ Chebyshev.psi x := by
  refine (abs_proj x N p).trans ?_
  rw [BV.psiChi,Chebyshev.psi,show Ioc 0 ⌊x⌋₊ = Icc 1 ⌊x⌋₊ by ext n; simp; omega]
  refine (norm_sum_le _ _).trans (sum_le_sum fun n _ => ?_)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
  exact mul_le_of_le_one_right ArithmeticFunction.vonMangoldt_nonneg (p.2.norm_le_one _)

private theorem bill_tiny (hx : 2 ≤ X) (hy : 10^38 ≤ log X) :
    6 * 10^30 * X / log X ^ 8 ≤ 0.00000001 * X / log X ^ 2 ∧
    X / log X ^ 14 ≤ 0.000001 * X := by
  have hx0 : 0 < X := by linarith
  have h0 : 0 < log X := by linarith
  constructor
  · have h6 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 10^38) hy 6
    field_simp
    linarith only [h6]
  · have h14 : log X ≤ log X ^ 14 := le_self_pow₀ (by linarith) (by decide)
    field_simp
    linarith only [h14,hy]

/-- If the pooled budget fails, a unique Page pair must already account
for virtually the whole shortfall at one of the actual nodes. -/
theorem alternative (hn : threshold ≤ N) (he : Even N) :
    (Joint.Pooled N 1.699998 ∧ Budget64.rowFee N ≤ 1.699998) ∨
    ∃ (p : Pair) (z : ℂ), Page81.Candidate N p z ∧ 10^100 ≤ p.1 ∧
      ∃ k ∈ Nodes78.indices N, k ≠ 0 ∧ p ∈ low N (node N k) ∧
        (p.1.totient:ℝ) < 11.371 * log (node N k)^2 ∧
        0.08794994 * node N k / log (node N k)^2 <
          |proj (node N k) N p| / p.1.totient := by
  by_cases h : Small80.Principal N
  · exact Or.inl (Small80.pooled hn he h)
  right
  unfold Small80.Principal at h
  push Not at h
  obtain ⟨k,hi,hk,hb⟩ := h
  obtain ⟨hx,hy,_⟩ := Small80.at_node hn hk
  obtain ⟨ht,ht'⟩ := bill_tiny hx hy
  have hs := bill_reduced hn hk (fun _ => 0) (fun _ _ => rfl)
  simp only [sub_zero] at hs
  set x := (node N k : ℝ) with ex
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < log x := by linarith
  have hm : 0.08794994 * x / log x ^ 2 <
      ∑ p ∈ low N x ∩ bad N, |proj x N p| / p.1.totient := by
    calc
      _ = 0.08794995 * x / log x ^ 2 - 0.00000001 * x / log x ^ 2 := by ring
      _ < _ := by linarith only [hb,ht,hs]
  have hne : (low N x ∩ bad N).Nonempty := by
    by_contra hh
    rw [not_nonempty_iff_eq_empty.mp hh,sum_empty] at hm
    exact (not_lt.mpr (by positivity)) hm
  obtain ⟨p,hp⟩ := hne
  have hp' := mem_inter.mp hp
  have heq : low N x ∩ bad N = {p} := by
    ext r
    rw [mem_singleton]
    exact ⟨fun hr => card_le_one.mp (A81N05.bad_card hn) r (mem_inter.mp hr).2 p hp'.2,
      fun hr => hr.symm ▸ hp⟩
  rw [heq,sum_singleton] at hm
  obtain ⟨hl,z,hz,hbox⟩ := mem_filter.mp hp'.2
  have hc : Page81.Candidate N p z := ⟨hl,hz,hbox⟩
  have hg := Page81.large hn hc
  refine ⟨p,z,hc,hg,k,hi,hk,hp'.1,?_,hm⟩
  have hφ : 0 < (p.1.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr (by omega))
  have hψ : |proj x N p| ≤ 1.000001 * x := by
    refine (proj_bound x N p).trans ?_
    have hu : |Chebyshev.psi x - x| ≤ x / log x ^ 14 := A81N11.psi_node hn hk
    linarith only [(abs_le.mp hu).2,ht']
  rw [div_lt_div_iff₀ (by positivity) hφ] at hm
  apply lt_of_mul_lt_mul_left _ hx0.le
  linarith only [hm,mul_le_mul_of_nonneg_right hψ (sq_nonneg (log x)),
    show 0 < x * log x ^ 2 by positivity]

/-- A large projection requires a conductor far below every node cutoff.
Choose the Euler bound at the integer just above 8 log log N. -/
theorem conductor (hn : threshold ≤ N) (he : Even N) (hp : p ∈ low N N)
    (hφ : (p.1.totient:ℝ) < 11.371 * log N ^ 2) :
    (p.1:ℝ) < 18 * (log (9 * log (log N)) + 3) * log N ^ 2 ∧
    (p.1:ℝ) ≤ 10^30 * (0.99999 * log N)^7 := by
  set u := log N with eu
  have hu : 10^40 ≤ u := Grid80.tall hn
  have hu1 : 1 ≤ u := by linarith
  have h0 : 0 < u := by linarith
  have hl : 1 ≤ log u := by
    rw [le_log_iff_exp_le h0]
    linarith only [hu,exp_one_lt_d9]
  obtain ⟨ha,hq⟩ := mem_filter.mp hp
  obtain ⟨hs,hc⟩ := mem_filter.mp ha
  have ht := A80N05.in_packet.mp hs
  have hd : p.1 ∈ slice N := mem_filter.mpr
    ⟨mem_Icc.mpr ⟨le_trans (by decide) ht.1,ht.2.1⟩,hc⟩
  have hd0 : 0 < (p.1:ℝ) := Nat.cast_pos.mpr (by have := ht.1; omega)
  have h8 : log p.1 ≤ 8 * log u := by
    have h : (p.1:ℝ) ≤ u ^ 8 := by
      rw [show u ^ 8 = u * u ^ 7 by ring]
      exact hq.trans (mul_le_mul_of_nonneg_right (by linarith only [hu]) (by positivity))
    simpa only [log_pow,Nat.cast_ofNat] using log_le_log hd0 h
  let n := ⌈8 * log u⌉₊
  have hn0 : 8 * log u ≤ n := Nat.le_ceil _
  have hn1 : 1 < (n:ℝ) := by linarith
  have hn2 : (n:ℝ) ≤ 9 * log u := by
    have h : (n:ℝ) < 8 * log u + 1 := Nat.ceil_lt_add_one (by linarith)
    linarith
  have ne := A79N11.euler he hd (show 1 < n by exact_mod_cast hn1)
  have h9 : 0 < 9 * log u := by linarith
  have h3 : 1 ≤ log (9 * log u) := by
    rw [le_log_iff_exp_le h9]
    linarith only [hl,exp_one_lt_d9]
  have hh : log n + log p.1 / n + 2 ≤ log (9 * log u) + 3 := by
    have h : log p.1 / (n:ℝ) ≤ 1 := (div_le_one (by linarith)).mpr (h8.trans hn0)
    linarith only [h,log_le_log (by linarith : 0 < (n:ℝ)) hn2]
  have hmain : (p.1:ℝ) < 18 * (log (9 * log u) + 3) * u ^ 2 := by
    have hh' := ne.trans (mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg _))
    have hz := hh'.trans_lt (mul_lt_mul_of_pos_left hφ (by linarith))
    linarith only [hz,mul_nonneg (by linarith : 0 ≤ log (9 * log u) + 3) (sq_nonneg u)]
  refine ⟨hmain,hmain.le.trans ?_⟩
  have h5 : u ≤ u ^ 5 := le_self_pow₀ hu1 (by decide)
  have hlog : log (9 * log u) + 3 ≤ 9 * u := by
    linarith only [log_le_sub_one_of_pos h9,log_le_sub_one_of_pos h0]
  linarith only [mul_le_mul_of_nonneg_right (hlog.trans
    (mul_le_mul_of_nonneg_left h5 (by norm_num : (0:ℝ) ≤ 9))) (sq_nonneg u),
    show 0 ≤ u ^ 7 by positivity]

/-- Failure of the pooled budget would force a *compensated* error at a
single nonzero node for the unique Page candidate.  All the ordinary
characters and the principal character have been paid for already. -/
theorem corrected_obstruction (hn : threshold ≤ N) (he : Even N)
    (hf : ¬ (Joint.Pooled N 1.699998 ∧ Budget64.rowFee N ≤ 1.699998)) :
    ∃ (p : Pair) (z : ℂ), Page81.Candidate N p z ∧ 10^100 ≤ p.1 ∧
      (p.1:ℝ) < 18 * (log (9 * log (log N)) + 3) * log N ^ 2 ∧
      ∃ k ∈ Nodes78.indices N, k ≠ 0 ∧ p ∈ low N (node N k) ∧
        0.08774994 * node N k / log (node N k)^2 <
          ‖BV.psiChi (node N k) p.2 + (((node N k:ℝ)^z.re / z.re : ℝ) : ℂ)‖ / p.1.totient := by
  obtain ⟨p,z,hc,hg,j,_,hj,_,hφ,_⟩ := (alternative hn he).resolve_left hf
  obtain ⟨hp,hq⟩ := mem_filter.mp hc.1
  have ha := (mem_filter.mp hp).1
  have hu : (node N j:ℝ) ≤ N := Nat.cast_le.mpr ((min_le_left _ _).trans (Nat.sub_le _ _))
  obtain ⟨hx,hy,_⟩ := Small80.at_node hn hj
  have h' := log_le_log (by linarith only [hx] : 0 < (node N j:ℝ)) hu
  obtain ⟨hcq,hcut⟩ := conductor hn he hp (hφ.trans_le
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith only [hy]) h' 2) (by norm_num)))
  refine ⟨p,z,hc,hg,hcq,?_⟩
  obtain ⟨_,hl,hr⟩ := A81N05.real_box hn hc.1 hc.2.1 hc.2.2
  have hσ : |-(p.2 N).re| ≤ 1 := by
    rw [abs_neg]
    exact (Complex.abs_re_le_norm _).trans (p.2.norm_le_one _)
  have hbad : p ∈ bad N := mem_filter.mpr ⟨hc.1,z,hc.2⟩
  by_contra! hmiss
  apply hf
  refine Small80.exceptional hn he (mem_filter.mp ha).1 hl.le hr.le hσ
    (Or.inl ⟨(A80N05.active_real he ha hq).1,(by omega)⟩) hcut ?_
  intro k hi hk
  obtain ⟨hx',hy',_⟩ := Small80.at_node hn hk
  have ht := (bill_tiny hx' hy').1
  have hp' : p ∈ low N (node N k) := mem_filter.mpr ⟨ha,hcut.trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (mul_nonneg (by norm_num) (log_natCast_nonneg _)) (A80N05.node_log hn hk) 7) (by norm_num))⟩
  have heq : low N (node N k) ∩ bad N = {p} := by
    ext r
    rw [mem_singleton]
    exact ⟨fun hr => card_le_one.mp (A81N05.bad_card hn) r (mem_inter.mp hr).2 p hbad,
      fun hr => hr.symm ▸ mem_inter.mpr ⟨hp',hbad⟩⟩
  let t : ℝ := (node N k:ℝ)^z.re / z.re
  let v := -(p.2 N).re * t
  have hs := bill_reduced hn hk (A80N05.spike p v) (by
    intro r h
    have hne : r ≠ p := by rintro rfl; exact (mem_sdiff.mp h).2 hbad
    simp only [A80N05.spike,ite_eq_right hne])
  rw [heq,sum_singleton,show A80N05.spike p v p = v by simp [A80N05.spike]] at hs
  have hid : proj (node N k) N p - v =
      ((starRingEnd ℂ) (p.2 N) * (BV.psiChi (node N k) p.2 + (t:ℂ))).re := by
    rw [mul_add,Complex.add_re,Complex.mul_re _ (t:ℂ),Complex.ofReal_re,Complex.ofReal_im,
      mul_zero,sub_zero,Complex.conj_re]
    unfold v proj
    ring
  rw [hid] at hs
  have hu' := Complex.abs_re_le_norm ((starRingEnd ℂ) (p.2 N) *
    (BV.psiChi (node N k) p.2 + (t:ℂ)))
  rw [norm_mul,Complex.norm_conj] at hu'
  have hp0 := hu'.trans (mul_le_of_le_one_left (norm_nonneg _) (p.2.norm_le_one _))
  refine hs.trans ((add_le_add ht ((div_le_div_of_nonneg_right hp0 (Nat.cast_nonneg _)).trans
    (hmiss k hi hk hp'))).trans_eq ?_)
  ring

#print axioms general
#print axioms cost_tiny
#print axioms half_price
#print axioms parameters
#print axioms node_bounds
#print axioms mellin_bound
#print axioms total_price
#print axioms right_derivative
#print axioms psi_strip
#print axioms height_log
#print axioms strip_derivative
#print axioms psi_low
#print axioms psi_node_all
#print axioms psi_node
#print axioms bill_reduced
#print axioms alternative
#print axioms conductor
#print axioms corrected_obstruction
end Article169.B81N16
