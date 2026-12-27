import Gap81
import A81N05

/-! In the article range every real exceptional zero in the explicit Page
box has large conductor. Its pair and its ordinate are unique. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option exponentiation.threshold 1024
set_option maxHeartbeats 2500000
open scoped Classical
namespace Article169.Page81
open Finset Real A80N05 A81N05
variable {N : ℕ} {p : Pair} {z : ℂ}

theorem principal_excluded [NeZero p.1] (hp : p ∈ active N) : p.2 ≠ 1 := by
  intro h
  obtain ⟨ha,_,hc⟩ := in_packet.mp (mem_filter.mp hp).1
  change p.2.conductor = p.1 at hc
  rw [h,DirichletCharacter.conductor_one] at hc
  omega

theorem effective (hn : threshold ≤ N) (he : Even N) (hp : p ∈ active N)
    (hq : p.2^2 = 1) (ht : (p.1:ℝ) ≤ 10^30 * (0.99999 * log N)^7)
    {β : ℝ} (hl : 1/2 ≤ β) (hu : β ≤ 1) (hz : Root p β)
    (ha : Correct80.Test N p.1 (Power79.value β (-(p.2 N).re))) :
    Joint.Pooled N 1.699998 ∧ Budget64.rowFee N ≤ 1.699998 := by
  obtain ⟨h,hz⟩ := hz
  exact Correct80.fixed_gap hn he hp hq ht hl hu
    (Gap81.small (principal_excluded hp) hq hl hu hz) ha

lemma log_tower (k : ℕ) : (k:ℝ) ≤ log (↑(10^k:ℕ):ℝ) := by
  rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
  exact le_mul_of_one_le_right (Nat.cast_nonneg _)
    ((le_log_iff_exp_le (by norm_num)).mpr (exp_one_lt_three.le.trans (by norm_num)))

theorem radius_le (hn : threshold ≤ N) :
    radius (cutoff N) ≤ 1 / 10^400 := by
  have a : 10^400 ≤ E 5 14000 := by
    refine le_trans ?_ ((P20.steps 14000 (by decide)).monotone (show 1 ≤ 5 by decide))
    change 10^400 ≤ E (0+1) 14000
    rw [E_step]
    exact Nat.pow_le_pow_right (by decide) (show 400 ≤ 14000 by decide)
  have t := Level79.tower hn
  rw [E_step 5] at t
  have h : (10:ℝ)^400 ≤ log (log N) := by
    refine (show (10:ℝ)^400 ≤ E 5 14000 by exact_mod_cast a).trans ?_
    exact (log_tower (E 5 14000)).trans
      (log_le_log (by positivity) t)
  have b : 1 ≤ log N := by linarith only [Grid80.tall hn]
  have c : log N ≤ cutoff N :=
    (show log N ≤ log N ^ 7 by simpa using pow_le_pow_right₀ b (show 1 ≤ 7 by decide)).trans
      (le_mul_of_one_le_left (by positivity) (by norm_num))
  have d := log_le_log (show 0 < log N by linarith)
    (show log N ≤ 18 * cutoff N ^ 2 by nlinarith only [b,c])
  exact one_div_le_one_div_of_le (by positivity) ((h.trans d).trans
    (le_mul_of_one_le_left (by linarith only [h,d]) (by norm_num)))

def Candidate (N : ℕ) (p : Pair) (z : ℂ) :=
  p ∈ lowReal N N ∧ Root p z ∧ Box (radius (cutoff N)) z

theorem unique (hn : threshold ≤ N) {r : Pair} {w : ℂ}
    (h : Candidate N p z) (h' : Candidate N r w) : p = r ∧ z = w :=
  low_unique hn h.1 h'.1 h.2.1 h'.2.1 h.2.2 h'.2.2

theorem large (hn : threshold ≤ N) (h : Candidate N p z) : 10^100 ≤ p.1 := by
  obtain ⟨hi,hl,hu⟩ := real_box hn h.1 h.2.1 h.2.2
  obtain ⟨ha,hq⟩ := mem_filter.mp h.1
  have hp := (mem_filter.mp ha).1
  obtain ⟨inst,hz⟩ := h.2.1
  have e : (z.re : ℂ) = z := by apply Complex.ext <;> simp [hi]
  have a := Gap81.gap (principal_excluded hp) hq hl.le hu.le (by rw [e];exact hz)
  have d := h.2.2.1
  by_contra! hb
  have h1 : 1 ≤ (p.1:ℝ) := by exact_mod_cast (show 1 ≤ p.1 from NeZero.one_le)
  have h0 : 0 < (p.1:ℝ) := by linarith
  have h2 : (p.1:ℝ) ≤ 10^100 := by exact_mod_cast hb.le
  have h3 := log_nonneg h1
  have c : 1 / (5880 * (10^100:ℝ)^2 * 10^100) ≤ 1 - z.re := by
    refine le_trans ?_ a
    apply one_div_le_one_div_of_le (by positivity)
    have u : 1+log p.1 ≤ 10^100 := by linarith [log_le_sub_one_of_pos h0]
    gcongr
  linarith only [radius_le hn,d,c]

