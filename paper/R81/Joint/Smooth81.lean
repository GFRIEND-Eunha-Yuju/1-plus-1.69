import Mathlib
import Vendor.GoldbachLean.LeanLab.PNTPort.DirichletZF.Growth
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
open Finset Real LeanLab.PNTPort.DirichletZF
open scoped Classical
namespace Article169.Gap81

/-! The logarithmic smoothing defect grows by at most the logarithmic increment.
The term introduced at an integer endpoint has weight zero. -/
def defect (n : ℕ) (x : ℝ) := x - ∑ k ∈ Icc 1 n, (log x - log k)

lemma step {n : ℕ} {a b : ℝ} (h : 0 < a) (hl : n ≤ a)
    (hab : a ≤ b) (hr : b ≤ (n:ℝ)+1) :
    defect n a ≤ defect n b ∧ defect n b ≤ defect n a + (log b - log a) := by
  have hb := h.trans_le hab
  have l := log_le_sub_one_of_pos (div_pos hb h)
  have u := log_le_sub_one_of_pos (div_pos h hb)
  rw [log_div hb.ne' h.ne'] at l
  rw [log_div h.ne' hb.ne'] at u
  have h₁ := (le_div_iff₀ h).mp (show log b - log a + 1 ≤ b/a by linarith)
  have h₂ := (le_div_iff₀ hb).mp (show log a - log b + 1 ≤ a/b by linarith)
  have hp := sub_nonneg.mpr (log_le_log h hab)
  simp only [defect, sum_sub_distrib, sum_const, nsmul_eq_mul, Nat.card_Icc,
    Nat.add_sub_cancel]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_right hl hp]
  · nlinarith [mul_le_mul_of_nonneg_right hr hp]

lemma boundary (n : ℕ) : defect (n+1) ((n:ℝ)+1) = defect n ((n:ℝ)+1) := by
  simp [defect, sum_Icc_succ_top (show 1 ≤ n+1 by omega)]

lemma span {m n : ℕ} {a b : ℝ} (h : 1 ≤ a) (hl : m ≤ a) (ha : a ≤ (m:ℝ)+1)
    (hb : n ≤ b) (hr : b ≤ (n:ℝ)+1) (hab : a ≤ b) (hmn : m ≤ n) :
    defect m a ≤ defect n b ∧ defect n b ≤ defect m a + (log b - log a) := by
  induction n, hmn using Nat.le_induction generalizing b with
  | base => exact step (by linarith) hl hab hr
  | succ n hn ih =>
    push_cast at hb hr
    have ham : a ≤ (n:ℝ)+1 := ha.trans (by gcongr)
    obtain ⟨p,q⟩ := ih (b := (n:ℝ)+1) (by linarith) le_rfl ham
    obtain ⟨r,s⟩ := step (n:=n+1) (by positivity) (by push_cast; exact le_rfl)
      hb (by push_cast; exact hr)
    rw [boundary] at r s
    exact ⟨p.trans r, by linarith⟩

def loss (x : ℝ) := defect ⌊x⌋₊ x

lemma loss_span {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    loss a ≤ loss b ∧ loss b ≤ loss a + (log b - log a) :=
  span ha (Nat.floor_le (by linarith)) (Nat.lt_floor_add_one a).le
    (Nat.floor_le (by linarith)) (Nat.lt_floor_add_one b).le hab (Nat.floor_mono hab)

lemma loss_bounds {x : ℝ} (h : 1 ≤ x) : 0 ≤ loss x ∧ loss x ≤ 1 + log x := by
  have e : loss 1 = 1 := by simp [loss,defect]
  obtain ⟨a,b⟩ := loss_span le_rfl h
  rw [e,log_one,sub_zero] at b
  exact ⟨by linarith,b⟩

lemma abel (f : ℕ → ℝ) {B : ℝ} (hf : ∀ n, ∑ i ∈ Icc 1 n, f i ≤ B)
    {n : ℕ} (hn : 1 ≤ n) (w : ℕ → ℝ)
    (hp : ∀ i ∈ Icc 1 n, 0 ≤ w i)
    (hm : ∀ i ∈ Icc 1 n, ∀ j ∈ Icc 1 n, i ≤ j → w j ≤ w i) :
    ∑ i ∈ Icc 1 n, f i * w i ≤ B * w 1 := by
  induction n, hn using Nat.le_induction generalizing w with
  | base =>
    simpa using mul_le_mul_of_nonneg_right (hf 1) (hp 1 (by simp))
  | succ n hn ih =>
    have sub : Icc 1 n ⊆ Icc 1 (n+1) := Icc_subset_Icc_right (Nat.le_succ n)
    have last : n+1 ∈ Icc 1 (n+1) := by simp
    have a := ih (fun i => w i - w (n+1))
      (fun i hi => sub_nonneg.mpr (hm i (sub hi) _ last (mem_Icc.mp (sub hi)).2))
      (fun i hi j hj he => sub_le_sub (hm i (sub hi) j (sub hj) he) le_rfl)
    have b := mul_le_mul_of_nonneg_right (hf (n+1)) (hp _ last)
    rw [sum_Icc_succ_top (by omega)] at b ⊢
    simp only [mul_sub, sum_sub_distrib, ← sum_mul] at a
    linarith

variable {b : ℕ} {χ : DirichletCharacter ℂ b}

def v (χ : DirichletCharacter ℂ b) (n : ℕ) := (χ n).re

lemma partial_bound [NeZero b] (hc : χ ≠ 1) (n : ℕ) :
    |∑ i ∈ Icc 1 n, v χ i| ≤ b := by
  unfold v
  rw [← Complex.re_sum]
  exact (Complex.abs_re_le_norm _).trans (norm_sum_Icc_le hc n)

lemma loss_sum [NeZero b] (hc : χ ≠ 1) {X : ℕ} (hX : 1 ≤ X) :
    ∑ d ∈ Icc 1 X, v χ d * loss (X / (d:ℝ)) ≥ -(b:ℝ) * (1 + log X) := by
  have lo : ∀ i ∈ Icc 1 X, 1 ≤ (X:ℝ) / i := by
    intro i hi
    obtain ⟨hi,hj⟩ := mem_Icc.mp hi
    exact (one_le_div (by positivity : 0 < (i:ℝ))).mpr (by exact_mod_cast hj)
  have r := abel (fun i => -v χ i) (B:=(b:ℝ)) (fun n => by
    rw [sum_neg_distrib]
    exact (neg_le_abs _).trans (partial_bound hc n)) hX (fun i => loss ((X:ℝ)/i))
    (fun i hi => (loss_bounds (lo i hi)).1) (by
      intro i hi j hj hij
      have h1 := (mem_Icc.mp hi).1
      exact (loss_span (lo j hj) (div_le_div_of_nonneg_left (by positivity)
        (by positivity) (by exact_mod_cast hij))).1)
  simp only [neg_mul,sum_neg_distrib,Nat.cast_one,div_one] at r
  have a := mul_le_mul_of_nonneg_left (loss_bounds (show 1 ≤ (X:ℝ) by exact_mod_cast hX)).2
    (Nat.cast_nonneg b)
  linarith

