import R74Quartic

/-!
# A smaller additive charge in the marked fourth moment

This specializes the factor and price argument in R74Quartic.lean to
10^(-30). The recursive cover and all input moments are unchanged.
The numerical margin is proved from S12.preGen_error.
-/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
open scoped Classical
namespace Article169.QuarticEnvelope74
open Finset Real Sift Duo55 Charge55 GoldbachBelowTwo.Sieve R74Marked
open R74Quartic (g band wt layer cover_sum budget)
open private Article169.R74Quartic.gn from R74Quartic
attribute [local irreducible] Mertens52.eps
local notation "z" => (0.079899 : ℝ)
variable {N : ℕ} {t : Finset ℕ}

theorem residual : 25000 * Mertens52.eps ≤ 1 / 10^30 := by
  rw [S12.preGen_error]
  exact one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by norm_num) (by decide : 30 ≤ 9995))

def tariff (N : ℕ) (t : Finset ℕ) :=
  3.5621452 * z * cover (g N) 4 t + 1 / 10^30

theorem factor (hn : threshold ≤ N) (ht : t ∈ Quartic70.window N) :
    Kernel53.factor true N z (BE07.radius N t) ≤ tariff N t := by
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  obtain ⟨hl,hu⟩ := Quartic70.size_sum ht
  let s := (0.499899 - (4 * ordinary + Quartic70.excess N t)) / z
  have hs : log (Kernel53.level N z (BE07.radius N t)) / log (Core53.z N z) = s := by
    rw [Quartic70.level_eq hn ht, Core53.z, log_rpow (zero_lt_one.trans hN),
      log_rpow (zero_lt_one.trans hN)]
    exact mul_div_mul_right _ _ (log_pos hN).ne'
  have hp : 0 < s := div_pos (by linarith only [hu]) (by norm_num)
  have ht' : s ≤ 3 := by
    unfold s ordinary
    rw [div_le_iff₀ (by norm_num : 0 < z)]
    linarith only [hl]
  simp only [Kernel53.factor, ite_true, hs, tariff]
  rw [buchstabF_on_zero_three _ hp ht']
  refine add_le_add ?_ residual
  rw [div_le_iff₀ hp]
  refine BP15.constant_upper.trans ?_
  have gw (p : ℕ) (hp : p ∈ band N) : g N p ≤ 0.105 - ordinary :=
    sub_le_sub_right (BM19.band_size hp).2.le _
  obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp ht
  have h := reciprocal Article169.R74Quartic.gn gw 4 hsub hcard
  change 1 ≤ (den 4 - Quartic70.excess N t) * _ at h
  unfold den at h
  unfold s
  push_cast at h
  rw [← mul_div_assoc, le_div_iff₀ (by norm_num : 0 < z)]
  linarith only [h]

theorem integrated (hn : threshold ≤ N) :
    (∑ t ∈ Quartic70.window N, tariff N t * wt t) ≤
      0.00012898074648583430869088784 := by
  have h := cover_sum hn 4
  have h4 := layer hn 4
  change (∑ t ∈ (band N).powersetCard 4, tariff N t * wt t) ≤ _
  simp only [tariff, add_mul, mul_assoc, sum_add_distrib, ← mul_sum]
  norm_num [budget, den, ordinary, Nat.factorial] at h h4
  linarith only [h, h4]

theorem price (hn : threshold ≤ N) (he : Even N) :
    (∑ t ∈ Quartic70.window N,
      Ideal53.price true N (modulus t) z (BE07.radius N t) (T09.X N)) ≤
    0.0018127252336441469372391 * H N := by
  have hx := mul_nonneg (BL01.mass_nonneg N) (positive_density he z).le
  have h := mul_le_mul (integrated hn) (Quartic70.scale hn he) hx (by norm_num)
  refine le_trans ?_ (h.trans ?_)
  · rw [sum_mul]
    refine sum_le_sum fun t ht ↦ ?_
    have hw := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (factor hn ht) (by unfold wt; positivity : 0 ≤ wt t)) hx
    unfold Ideal53.price
    unfold wt at hw ⊢
    convert hw using 1
    ring
  · linarith only [P13.hpos (above hn)]

theorem bound (hn : threshold ≤ N) (he : Even N) :
    Quartic70.fourth N ≤ 0.0018127252336441469372391 * H N + 3.9 * totalErr N := by
  rw [Quartic70.fourth, Quartic70.anchor_eq]
  exact (Cut70.upper (s := Quartic70.window N) (D := BE07.radius N)
    hn he (by norm_num : 0 < z) (by norm_num [ordinary])
    (fun _ ht ↦ Quartic70.eligible hn ht) (fun _ ht ↦ Quartic70.support hn ht)).trans
      (add_le_add (price hn he) le_rfl)

#print axioms residual
#print axioms factor
#print axioms integrated
#print axioms price
#print axioms bound
end Article169.QuarticEnvelope74
