import A81N11
import Vendor.GoldbachLean.LeanLab.PNTPort.PsiChi.Unsmooth

/-! Explicit removal of the A81N11 smoothing for arbitrary Dirichlet characters.
The integer endpoint loss is included in the cardinality estimate. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 1600000
open scoped Classical
namespace Article169.B81N01
open Finset LeanLab.PNTPort A78N12 Wider51
open ArithmeticFunction (vonMangoldt)
open private Article169.A81N11.bump Article169.A81N11.bump_nn
  Article169.A81N11.bump_mass Article169.A81N11.supp Article169.A81N11.bump_smooth
  Article169.A81N11.smooth_size from A81N11

local notation "Λ" => vonMangoldt
local notation "F" => Article169.A81N11.bump

variable {X ε : ℝ} {q : ℕ}

theorem window (hx : 3 ≤ X) (he : 0 < ε) (hu : ε ≤ 1/2) (hw : 2 ≤ X*ε) :
    Chebyshev.psi (X * (1 + 2 * ε)) - Chebyshev.psi (X * (1 - ε)) ≤
      21/4 * ε * X * Real.log X := by
  have hx0 : 0 < X := by linarith
  have hx4 : 4 ≤ X := by linarith only [hw,mul_le_mul_of_nonneg_left hu hx0.le]
  have hl := Real.log_pos (by linarith : 1 < X)
  have ht : 2 * Real.log 2 ≤ Real.log X := by
    have h := Real.log_le_log (show (0:ℝ) < 2*2 by norm_num)
      (show (2:ℝ)*2 ≤ X by linarith)
    rw [Real.log_mul (by norm_num) (by norm_num)] at h
    linarith only [h]
  let a := X * (1 - ε)
  let b := X * (1 + 2 * ε)
  have ha : 0 ≤ a := mul_nonneg hx0.le (by linarith)
  have hab : a ≤ b := mul_le_mul_of_nonneg_left (by linarith) hx0.le
  have hb : b ≤ 2 * X := by
    rw [mul_comm (2:ℝ)]
    exact mul_le_mul_of_nonneg_left (by linarith) hx0.le
  have hc : ((Ioc ⌊a⌋₊ ⌊b⌋₊).card:ℝ) ≤ 7/2 * ε * X := by
    rw [Nat.card_Ioc,Nat.cast_sub (Nat.floor_mono hab)]
    have h1 := Nat.lt_floor_add_one a
    have h2 := Nat.floor_le (ha.trans hab)
    unfold a at h1
    unfold b at h2
    linarith only [h1,h2,hw]
  have hm (n : ℕ) (hn : n ∈ Ioc ⌊a⌋₊ ⌊b⌋₊) : Λ n ≤ 3/2 * Real.log X := by
    obtain ⟨h1,h2⟩ := mem_Ioc.mp hn
    have hn0 : (0:ℝ) < n := by exact_mod_cast (Nat.zero_le _).trans_lt h1
    have hn2 : (n:ℝ) ≤ 2 * X := (Nat.cast_le.mpr h2).trans ((Nat.floor_le (ha.trans hab)).trans hb)
    refine ArithmeticFunction.vonMangoldt_le_log.trans ((Real.log_le_log hn0 hn2).trans ?_)
    rw [Real.log_mul (by norm_num) hx0.ne']
    linarith only [ht]
  rw [PsiChi.psi_sub_eq hab]
  refine (sum_le_sum hm).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ 3/2 * Real.log X)).trans_eq (by ring)

/-- The zero modulus also causes no exception. Its only unit natural input
is 1, whose von Mangoldt coefficient vanishes. -/
private theorem zero_modulus (χ : DirichletCharacter ℂ 0) (X ε : ℝ) :
    BV.psiChi X χ - ∑' n : ℕ, χ (n : ZMod 0) * Λ n * Smooth1 F ε (n/X) = 0 := by
  have h (n : ℕ) : χ (n : ZMod 0) * (Λ n : ℂ) = 0 := by
    by_cases hn : n = 1
    · simp [hn]
    have hu : ¬ IsUnit (n : ZMod 0) := by
      rw [BV.isUnit_natCast_iff]
      simpa using hn
    rw [MulChar.map_nonunit _ hu,zero_mul]
  have hs : BV.psiChi X χ = 0 :=
    sum_eq_zero fun n _ ↦ by rw [mul_comm]; exact h n
  simp only [hs,h,zero_mul,tsum_zero,sub_zero]

theorem unsmooth_sharp (χ : DirichletCharacter ℂ q) (hx : 3 ≤ X)
    (he : 0 < ε) (hu : ε ≤ 1/2) (hw : 2 ≤ X*ε) :
    ‖BV.psiChi X χ - ∑' n : ℕ, χ (n : ZMod q) * Λ n * Smooth1 F ε (n/X)‖ ≤
      21/4 * ε * X * Real.log X := by
  by_cases hq : q = 0
  · subst q
    rw [zero_modulus,norm_zero]
    have hl := Real.log_pos (by linarith : 1 < X)
    have hx0 : 0 < X := by linarith
    positivity
  let _ : NeZero q := ⟨hq⟩
  exact (PsiChi.unsmooth_le Article169.A81N11.bump_nn Article169.A81N11.supp
    Article169.A81N11.bump_mass χ (by linarith : 0 < X) he (by linarith)).trans (window hx he hu hw)

theorem unsmooth (χ : DirichletCharacter ℂ q) (hx : 3 ≤ X)
    (he : 0 < ε) (hu : ε ≤ 1/2) (hw : 2 ≤ X*ε) :
    ‖BV.psiChi X χ - ∑' n : ℕ, χ (n : ZMod q) * Λ n * Smooth1 F ε (n/X)‖ ≤
      40 * ε * X * Real.log X := by
  refine (unsmooth_sharp χ hx he hu hw).trans ?_
  have hl := Real.log_pos (by linarith : 1 < X)
  have hx0 : 0 < X := by linarith
  gcongr
  norm_num

#print axioms unsmooth_sharp
#print axioms unsmooth

private theorem parameters (hx : 0 < X) (hy : 10^38 ≤ Real.log X) :
    3 < X ∧ 0 < (Real.log X ^ 16)⁻¹ ∧ (Real.log X ^ 16)⁻¹ ≤ 1/2 ∧
    2 ≤ X * (Real.log X ^ 16)⁻¹ := by
  have hx3 : 3 < X := by linarith only [hy,Real.log_le_sub_one_of_pos hx]
  have hy0 : 0 < Real.log X := by linarith only [hy]
  refine ⟨hx3,by positivity,?_,Article169.A81N11.smooth_size hx3 hy⟩
  rw [← one_div]
  exact one_div_le_one_div_of_le (by norm_num)
    (le_trans (by linarith only [hy] : 2 ≤ Real.log X)
      (le_self_pow₀ (by linarith only [hy]) (by decide)))

/-- Keep the full extra logarithm for summing across characters. -/
theorem unsmooth_fifteen (χ : DirichletCharacter ℂ q) (hx : 0 < X)
    (hy : 10^38 ≤ Real.log X) :
    ‖BV.psiChi X χ - ∑' n : ℕ, χ (n : ZMod q) * Λ n *
      Smooth1 F ((Real.log X ^ 16)⁻¹) (n/X)‖ ≤ 21/4 * X / Real.log X ^ 15 := by
  obtain ⟨hx3,he,hu,hw⟩ := parameters hx hy
  have hy0 : 0 < Real.log X := by linarith only [hy]
  refine (unsmooth_sharp χ hx3.le he hu hw).trans_eq ?_
  field_simp

theorem unsmooth_fourteen (χ : DirichletCharacter ℂ q) (hx : 0 < X)
    (hy : 10^38 ≤ Real.log X) :
    ‖BV.psiChi X χ - ∑' n : ℕ, χ (n : ZMod q) * Λ n *
      Smooth1 F ((Real.log X ^ 16)⁻¹) (n/X)‖ ≤ 0.01 * X / Real.log X ^ 14 := by
  have hy0 : 0 < Real.log X := by linarith only [hy]
  refine (unsmooth_fifteen χ hx hy).trans ?_
  field_simp
  linarith only [hy]

theorem unsmooth_node {N k : ℕ} (hn : threshold ≤ N) (hk : k ≠ 0)
    (χ : DirichletCharacter ℂ q) :
    ‖BV.psiChi (node N k) χ - ∑' n : ℕ, χ (n : ZMod q) * Λ n *
      Smooth1 F ((Real.log (node N k) ^ 16)⁻¹) (n / (node N k:ℝ))‖ ≤
      0.01 * node N k / Real.log (node N k) ^ 14 := by
  obtain ⟨hx,hy,_⟩ := Small80.at_node hn hk
  exact unsmooth_fourteen χ (by linarith only [hx]) hy

/-- Direct input to a contour shift on the original right edge. -/
theorem unsmooth_vertical [NeZero q] (χ : DirichletCharacter ℂ q) (hx : 0 < X)
    (hy : 10^38 ≤ Real.log X) :
    ‖BV.psiChi X χ - VerticalIntegral'
        (PsiChi.SmoothedChiIntegrand χ F ((Real.log X ^ 16)⁻¹) X)
        (1 + (Real.log X)⁻¹)‖ ≤ 21/4 * X / Real.log X ^ 15 := by
  obtain ⟨hx3,he,hu,_⟩ := parameters hx hy
  rw [PsiChi.smoothedChebyshevChi_eq χ Article169.A81N11.bump_smooth
    Article169.A81N11.bump_nn Article169.A81N11.supp Article169.A81N11.bump_mass
    hx3 he (by linarith only [hu])]
  exact unsmooth_fifteen χ hx hy

#print axioms unsmooth_fifteen
#print axioms unsmooth_fourteen
#print axioms unsmooth_node
#print axioms unsmooth_vertical
end Article169.B81N01
