import Squares81
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
open Finset Real LeanLab.PNTPort.DirichletZF
open scoped Classical
namespace Article169.Gap81

variable {b : ℕ} {χ : DirichletCharacter ℂ b}

lemma swap (χ : DirichletCharacter ℂ b) (X : ℕ) :
    smoothed χ X = ∑ d ∈ Icc 1 X, ∑ k ∈ Icc 1 (X/d),
      v χ d * (log X - log ((d*k:ℕ):ℝ)) := by
  simp only [smoothed,coeff,sum_mul]
  rw [sum_sigma',sum_sigma']
  symm
  refine sum_bij' (fun p _ => ⟨p.1*p.2,p.1⟩) (fun p _ => ⟨p.2,p.1/p.2⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨d,k⟩ hp
    simp only [mem_sigma, mem_Icc] at hp
    obtain ⟨⟨hd,_⟩,hk,h⟩ := hp
    have a := (Nat.le_div_iff_mul_le hd).mp h
    rw [mul_comm] at a
    have p : 0 < d*k := by positivity
    exact mem_sigma.mpr ⟨mem_Icc.mpr ⟨p,a⟩,Nat.mem_divisors.mpr
      ⟨dvd_mul_right _ _, p.ne'⟩⟩
  · rintro ⟨n,d⟩ hp
    simp only [mem_sigma, mem_Icc,Nat.mem_divisors] at hp
    obtain ⟨⟨hn,h⟩,hd,_⟩ := hp
    have a := Nat.pos_of_dvd_of_pos hd hn
    have c := Nat.le_of_dvd hn hd
    exact mem_sigma.mpr ⟨mem_Icc.mpr ⟨a,c.trans h⟩,mem_Icc.mpr
      ⟨(Nat.le_div_iff_mul_le a).mpr (by simpa),Nat.div_le_div_right h⟩⟩
  · rintro ⟨d,k⟩ hp
    have h : 0 < d := (mem_Icc.mp (mem_sigma.mp hp).1).1
    simp [Nat.mul_div_cancel_left _ h]
  · rintro ⟨n,d⟩ hp
    have h : d ∣ n := (Nat.mem_divisors.mp (mem_sigma.mp hp).2).1
    simp [Nat.mul_div_cancel' h]
  · intros; rfl

def finiteL (χ : DirichletCharacter ℂ b) (X : ℕ) (s : ℝ) :=
  ∑ d ∈ Icc 1 X, v χ d / (d:ℝ)^s

lemma identity (χ : DirichletCharacter ℂ b) {X : ℕ} (hX : 1 ≤ X) :
    (X:ℝ) * finiteL χ X 1 = smoothed χ X +
      ∑ d ∈ Icc 1 X, v χ d * loss (X / (d:ℝ)) := by
  rw [finiteL, mul_sum,swap,← sum_add_distrib]
  refine sum_congr rfl fun d hd => ?_
  have h := (mem_Icc.mp hd).1
  rw [loss,defect,Nat.floor_div_natCast,Nat.floor_natCast,rpow_one,← mul_sum]
  have eq : ∑ k ∈ Icc 1 (X/d), (log X - log ((d*k:ℕ):ℝ)) =
      ∑ k ∈ Icc 1 (X/d), (log ((X:ℝ)/d) - log k) := by
    refine sum_congr rfl fun k hk => ?_
    have t := (mem_Icc.mp hk).1
    rw [Nat.cast_mul,log_mul (by positivity) (by positivity),
      log_div (by positivity) (by positivity)]
    ring
  rw [eq]
  ring

lemma finite_lower [NeZero b] (hc : χ ≠ 1) (hq : χ^2 = 1)
    {K X : ℕ} (hX : 1 ≤ X) (h : 4*K^2 ≤ X) :
    (K:ℝ) - b * (1 + log X) ≤ X * finiteL χ X 1 := by
  rw [identity χ hX]
  linarith [squares hq h,loss_sum hc hX]

