import Route54.Root54
import Route54.U04
import Route54.U10
import Route54.U11
import Route54.U13

/-! Simultaneous lower bounds for the two actual root counts, then a
positive part of the signed ledger using the first two zero-label moments. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 24576
set_option maxHeartbeats 4500000
open scoped Classical
namespace Article169.Positive54
open Finset Real Sift Book52 Kernel53 Root54 Filter GoldbachBelowTwo.Sieve
attribute [local irreducible] Mertens52.eps
variable {N : ℕ} {c : ℝ}

theorem eps_small : 25000 * Mertens52.eps ≤ 1 /10^6 := by
  rw [S12.preGen_error]
  exact one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by norm_num) (by decide : 6 ≤ 9995))

theorem density (hn : threshold ≤ N) (he : Even N) :
    10.36657 * CN N / log N ≤ Q11.density (small N shifted) := by
  have h := Ux11.density hn he
  have hc : Q11.density (small N ordinary) * (100 / 1149) ≤
      (1 + Mertens52.eps) * (Q11.density (small N shifted) * (21 / 200)) :=
    S17.density_compare hn (a := ordinary) (c := shifted)
      (by norm_num [ordinary]) (by norm_num [ordinary, shifted])
  have hs := (positive_density he shifted).le
  have hl := mul_le_mul_of_nonneg_right eps_small hs
  rw [mul_div_assoc] at h ⊢
  linarith only [h, hc, hs, hl]

theorem factor_lower (hn : threshold ≤ N) (hc : 0 < c) (hu : c ≤ shifted) :
    0.971999 ≤ Kernel53.factor false N c (scale N) := by
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have hp := zero_lt_one.trans hN
  have hz := (S10.z_gt_one_iff hn).mpr hc
  have hs : 4 ≤ log (Kernel53.level N c (scale N)) / log (Core53.z N c) := by
    rw [le_div_iff₀ (log_pos hz)]
    refine le_trans ?_ (log_le_log (rpow_pos_of_pos hp (0.49:ℝ)) (le_max_right _ _))
    rw [Core53.z, log_rpow hp, log_rpow hp, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by unfold shifted at hu; linarith only [hu]) (log_pos hN).le
  simp only [Kernel53.factor, Bool.false_eq_true, ite_false]
  linarith only [Ux10.buchstabf_lower hs,eps_small]

theorem beta (hn : threshold ≤ N) (he : Even N) (hc : ordinary ≤ c) :
    |T04.beta false N c (scale N)| ≤ 2 := by
  refine (Ux04.beta_small hn he hc _).trans ?_
  exact div_le_self (by norm_num) (one_le_pow₀ (by norm_num))

theorem roots : ∀ᶠ N : ℕ in atTop, Even N →
    12.15654 * H N < sift N ordinary ∧ 10.07629 * H N < sift N shifted := by
  filter_upwards [Root54.ordinary_shifted,eventually_ge_atTop threshold] with N h hn he
  have ho : ordinary ≤ shifted := by norm_num [ordinary,shifted]
  have h₁ := h he ordinary (Or.inl rfl) 12.50675 0.971999 (by norm_num) (by norm_num)
    (Ux11.density hn he) (factor_lower hn (by norm_num [ordinary]) ho) (beta hn he le_rfl)
  have h₂ := h he shifted (Or.inr rfl) 10.36657 0.971999 (by norm_num) (by norm_num)
    (density hn he) (factor_lower hn (by norm_num [shifted]) le_rfl) (beta hn he ho)
  constructor <;> linarith only [h₁,h₂,P13.hpos (above hn)]

theorem both_roots : ∀ᶠ N : ℕ in atTop, Even N →
    207.74922 * H N < 12.6792453 * sift N ordinary + 5.3207547 * sift N shifted := by
  filter_upwards [roots,eventually_ge_atTop threshold] with N h hn he
  linarith only [(h he).1,(h he).2,P13.hpos (above hn)]

/-- Mix the two pointwise lower estimates to remove the adverse rounding term. -/
theorem block (hn : threshold ≤ N) (he : Even N) (hr : 10.07629 * H N < sift N shifted) :
    127.75975 * H N + 3.169811 * Ux13.spread N < T13.block N := by
  linarith only [hr, T13.block_lower hn he,Ux13.block_lower N,Ux13.spread_nonneg N,
    P13.hpos (above hn)]

def others (N : ℕ) := Book52.total (obs N) T13.other / 10^7

theorem signed : ∀ᶠ N : ℕ in atTop, Even N →
    181.37321 * H N + 3.169811 * Ux13.spread N + others N <
      sumAP N (small N ordinary) (Joint.combined N) := by
  filter_upwards [roots,eventually_ge_atTop threshold] with N h hn he
  rw [T13.ledger_eq,others]
  linarith only [block hn he (h he).2,(h he).2,P13.hpos (above hn)]

theorem pooled : ∀ᶠ N : ℕ in atTop, Even N →
    -87.02723 * H N ≤ others N + 3.169811 * Ux13.spread N →
      Joint.Pooled N (23333/10^9) := by
  filter_upwards [signed,eventually_ge_atTop threshold] with N h hn he ho
  refine ⟨(small N ordinary).card,?_⟩
  rw [Joint.full_lower]
  unfold R
  linarith only [h he,ho,P13.hpos (above hn)]

end Article169.Positive54
