import Smooth81
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
open Finset Real LeanLab.PNTPort.DirichletZF
open scoped Classical
namespace Article169.Gap81

variable {b : ℕ} {χ : DirichletCharacter ℂ b}

/-! Positivity of the divisor convolution, with one full unit on every square. -/
def coeff (χ : DirichletCharacter ℂ b) (n : ℕ) := ∑ d ∈ n.divisors, v χ d

lemma cast_v (hq : χ ^ 2 = 1) (n : ℕ) : (v χ n : ℂ) = χ n := by
  rcases (MulChar.isQuadratic_iff_sq_eq_one.mpr hq) (n : ZMod b) with h|h|h <;>
    simp [v,h]

lemma coeff_mul (hq : χ ^ 2 = 1) {a c : ℕ} (h : a.Coprime c) :
    coeff χ (a*c) = coeff χ a * coeff χ c := by
  unfold coeff
  rw [h.divisors_mul, sum_map, sum_mul_sum]
  refine (sum_attach _ (fun p : ℕ × ℕ => v χ (p.1*p.2))).trans ?_
  rw [sum_product]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul, cast_v hq,cast_v hq,cast_v hq,Nat.cast_mul,map_mul]

lemma coeff_power (hq : χ ^ 2 = 1) {p : ℕ} (hp : Nat.Prime p) (k : ℕ) :
    coeff χ (p^k) = ∑ i ∈ range (k+1), v χ p ^ i := by
  rw [coeff, Nat.divisors_prime_pow hp, sum_map]
  refine sum_congr rfl fun i _ => ?_
  change v χ (p^i) = _
  apply Complex.ofReal_injective
  rw [Complex.ofReal_pow,cast_v hq,cast_v hq,Nat.cast_pow,map_pow]

lemma geom (hq : χ ^ 2 = 1) (p k : ℕ) :
    0 ≤ ∑ i ∈ range (k+1), v χ p ^ i ∧ 1 ≤ ∑ i ∈ range (2*k+1), v χ p ^ i := by
  by_cases h : 0 ≤ v χ p
  · exact ⟨sum_nonneg fun i _ => pow_nonneg h i, by
      simpa using (single_le_sum (f:=fun i => v χ p ^ i)
        (fun i _ => pow_nonneg h i) (show 0 ∈ range (2*k+1) by simp))⟩
  have hv : v χ p = -1 := by
    rcases (MulChar.isQuadratic_iff_sq_eq_one.mpr hq) (p : ZMod b) with r|r|r <;>
      simp [v,r] at h ⊢
  have g (n : ℕ) : ∑ i ∈ range (n+1), v χ p ^ i =
      if Even n then 1 else 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, ih,hv]
      simp only [Nat.even_add_one]
      by_cases he : Even n
      · simp [he,pow_succ,he.neg_one_pow]
      · simp [he,pow_succ,(Nat.not_even_iff_odd.mp he).neg_one_pow]
  rw [g,g,if_pos (even_two_mul k)]
  split <;> norm_num

lemma coeff_bounds (hq : χ ^ 2 = 1) (n : ℕ) :
    0 ≤ coeff χ n ∧ (n ≠ 0 → 1 ≤ coeff χ (n^2)) := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => simp [coeff]
  | one => simp [coeff,v]
  | prime_pow p k hp hk =>
    rw [← pow_mul,mul_comm k 2,coeff_power hq hp,coeff_power hq hp]
    exact ⟨(geom hq p k).1,fun _ => (geom hq p k).2⟩
  | coprime a c ha hc hac ia ic =>
    rw [mul_pow, coeff_mul hq hac, coeff_mul hq ((hac.pow_left 2).pow_right 2)]
    exact ⟨mul_nonneg ia.1 ic.1, fun _ => one_le_mul_of_one_le_of_one_le
      (ia.2 (by omega)) (ic.2 (by omega))⟩

def smoothed (χ : DirichletCharacter ℂ b) (X : ℕ) :=
  ∑ n ∈ Icc 1 X, coeff χ n * (log X - log n)

lemma squares (hq : χ ^ 2 = 1) {K X : ℕ} (h : 4*K^2 ≤ X) :
    (K:ℝ) ≤ smoothed χ X := by
  let s := Icc 1 K
  have sub : s.image (fun k => k^2) ⊆ Icc 1 X := by
    intro n hn
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hn
    obtain ⟨a,c⟩ := mem_Icc.mp hk
    exact mem_Icc.mpr ⟨one_le_pow₀ a,by nlinarith⟩
  unfold smoothed
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub ?_)
  · rw [sum_image (by intro a _ c _ e; dsimp at e; nlinarith)]
    have e : (K:ℝ) = ∑ _k ∈ s, (1:ℝ) := by simp [s,Nat.card_Icc]
    rw [e]
    refine sum_le_sum fun k hk => ?_
    obtain ⟨a,c⟩ := mem_Icc.mp hk
    apply one_le_mul_of_one_le_of_one_le ((coeff_bounds hq k).2 (by omega))
    have kpos : 0 < (k:ℝ)^2 := by positivity
    have l : (2:ℝ)^2 * k^2 ≤ X := by
      exact_mod_cast (show (2:ℕ)^2 * k^2 ≤ X by nlinarith)
    have t := log_le_log (by positivity) l
    rw [log_mul (by norm_num) kpos.ne', log_pow] at t
    rw [Nat.cast_pow]
    push_cast at t
    linarith [Real.log_two_gt_d9]
  · intro n hn _
    obtain ⟨a,c⟩ := mem_Icc.mp hn
    exact mul_nonneg (coeff_bounds hq n).1
      (sub_nonneg.mpr (log_le_log (by positivity) (by exact_mod_cast c)))

