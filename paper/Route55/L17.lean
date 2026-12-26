import Route54.U17
import Route54.U06

/-! Direct estimates for arbitrary subsets of the eligible marks of a single key.
The base moduli are distinct, so their signed corrections cost one discrepancy sum. -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000
open scoped Classical
namespace Article169.BL17
open Finset Filter Real Kernel53 Ideal53 Scheme53 Sift
open GoldbachBelowTwo GoldbachBelowTwo.Sieve

variable {N : ℕ} {k : List ℕ} {s : Finset (Finset ℕ)} {D : Finset ℕ → ℝ} {B : ℝ}

/-- The base moduli alone use at most one copy of the unweighted discrepancy. -/
theorem modulus_sum (hn : threshold ≤ N) (hs : s ⊆ eligible N k)
    (hu : ∀ t ∈ s, (modulus t:ℝ) * level N ordinary (D t) ≤ (N:ℝ)^(0.499899:ℝ)) :
    (∑ t ∈ s, |Ux17.E N (modulus t)|) ≤ ∑ m ∈ Wider51.slice N, |Ux17.E N m| := by
  have hN : (1:ℝ) ≤ N := by exact_mod_cast (show 1 < N from above hn).le
  have hsub : s.image modulus ⊆ Wider51.slice N := by
    intro m hm
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hm
    have he := hs ht
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨T02.modulus_pos he, Nat.le_floor ?_⟩,
      (mem_filter.mp he).2.symm⟩
    have hl : 1 ≤ level N ordinary (D t) :=
      (one_le_rpow hN (by norm_num [ordinary] : 0 ≤ ordinary)).trans (le_max_left _ _)
    exact (le_mul_of_one_le_right (Nat.cast_nonneg _) hl).trans
      ((hu t ht).trans (rpow_le_rpow_of_exponent_le hN (by norm_num)))
  have hi : Set.InjOn modulus ↑s := (T02.modulus_injOn N k).mono hs
  calc
    _ = ∑ m ∈ s.image modulus, |Ux17.E N m| := (sum_image hi).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => abs_nonneg _

/-- Bound the absolute corrections before summing, even for varying levels. -/
theorem center_abs_sum (hn : threshold ≤ N) (hs : s ⊆ eligible N k)
    (hu : ∀ t ∈ s, (modulus t:ℝ) * level N ordinary (D t) ≤ (N:ℝ)^(0.499899:ℝ))
    (up : Bool) (hB : 0 ≤ B) (hb : ∀ t ∈ s, |T04.beta up N ordinary (D t)| ≤ B) :
    (∑ t ∈ s, |Ux17.center up N (modulus t) ordinary (D t) -
      price up N (modulus t) ordinary (D t) (T09.X N)|) ≤
      B * ∑ m ∈ Wider51.slice N, |Ux17.E N m| := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (modulus_sum hn hs hu) hB)
  rw [mul_sum]
  refine sum_le_sum fun t ht => ?_
  rw [Ux17.center, T04.center, add_sub_cancel_left, abs_mul]
  exact mul_le_mul_of_nonneg_right (hb t ht) (abs_nonneg _)

/-- The tail and the base give a single absolute error estimate for the ideal prices. -/
theorem marks_abs_sum (hn : threshold ≤ N) (hs : s ⊆ eligible N k)
    (hu : ∀ t ∈ s, (modulus t:ℝ) * level N ordinary (D t) ≤ (N:ℝ)^(0.499899:ℝ))
    (up : Bool) (hB : 0 ≤ B) (hb : ∀ t ∈ s, |T04.beta up N ordinary (D t)| ≤ B) :
    (∑ t ∈ s, |test up N (modulus t) ordinary (D t) (realAP N) -
      price up N (modulus t) ordinary (D t) (T09.X N)|) ≤
      (1 + B) * ∑ m ∈ Wider51.slice N, |Ux17.E N m| := by
  rw [add_mul, one_mul]
  refine le_trans ?_ (add_le_add (Ux17.marks_bound hn hs D hu up)
    (center_abs_sum hn hs hu up hB hb))
  rw [← sum_add_distrib]
  exact sum_le_sum fun _ _ => abs_sub_le _ _ _

/-- The density estimate supplies the required bound for both signs at every level. -/
theorem beta_le_two (hn : threshold ≤ N) (he : Even N) (up : Bool) (L : ℝ) :
    |T04.beta up N ordinary L| ≤ 2 := by
  have hpow : (10:ℝ) ≤ 10 ^ 10001 :=
    (pow_one _).symm.le.trans (pow_le_pow_right₀ (by norm_num) (by decide))
  have hv := (T10.density_le hn he (le_refl ordinary)).trans
    (one_div_le_one_div_of_le (by norm_num) hpow)
  exact (Ux06.beta_density hn (by norm_num [ordinary] : 0 < ordinary) up L).trans
    ((mul_le_mul_of_nonneg_left hv (by norm_num : (0:ℝ) ≤ 2.9)).trans (by norm_num))

/-- Both sieve tests have the same absolute error bound, without a cardinality factor. -/
theorem full_abs_sum : ∀ᶠ N : ℕ in atTop, Even N → ∀ (k : List ℕ) (s : Finset (Finset ℕ)),
    s ⊆ eligible N k → ∀ D : Finset ℕ → ℝ,
    (∀ t ∈ s, (modulus t:ℝ) * level N ordinary (D t) ≤ (N:ℝ)^(0.499899:ℝ)) →
    ∀ up : Bool, (∑ t ∈ s, |test up N (modulus t) ordinary (D t) (realAP N) -
      price up N (modulus t) ordinary (D t) (T09.X N)|) ≤ 3 * (H N / 10^149) := by
  filter_upwards [Ux17.bv_l1, eventually_ge_atTop threshold] with N hv hn he k s hs D hu up
  have h := marks_abs_sum hn hs hu up (by norm_num : (0:ℝ) ≤ 2)
    (fun _ _ => beta_le_two hn he up _)
  rw [show (1:ℝ) + 2 = 3 by norm_num] at h
  exact h.trans (mul_le_mul_of_nonneg_left hv (by norm_num))

/-- Only the coefficient for the selected sign is needed. A smaller bound on it
improves the error term without changing the level condition. -/
theorem uniform_of_beta : ∀ᶠ N : ℕ in atTop, Even N → ∀ (k : List ℕ) (s : Finset (Finset ℕ)),
    s ⊆ eligible N k → ∀ D : Finset ℕ → ℝ,
    (∀ t ∈ s, (modulus t:ℝ) * level N ordinary (D t) ≤ (N:ℝ)^(0.499899:ℝ)) →
    ∀ σ B : ℝ, 0 ≤ B → (∀ t ∈ s, |T04.beta (decide (σ < 0)) N ordinary (D t)| ≤ B) →
    σ * (∑ t ∈ s, price (decide (σ < 0)) N (modulus t) ordinary (D t) (T09.X N)) -
      (1 + B) * |σ| * (H N / 10^149) ≤
      σ * ∑ t ∈ s, V04.restricted N ordinary (fun _ => 1) (modulus t) := by
  filter_upwards [Ux17.uniform_sign, Ux17.bv_l1, eventually_ge_atTop threshold]
    with N h hv hn he k s hs D hu σ B hB hb
  refine le_trans ?_ (h he k s hs D hu σ)
  have hc := (abs_sum_le_sum_abs _ _).trans ((center_abs_sum hn hs hu _ hB hb).trans
    (mul_le_mul_of_nonneg_left hv hB))
  rw [sum_sub_distrib] at hc
  have hm := mul_le_mul_of_nonneg_left hc (abs_nonneg σ)
  rw [← abs_mul] at hm
  linarith only [(abs_le.mp hm).1]

/-- Signed comparison with the ideal prices on any subset of one key.
The multiplier may have either sign and each mark may use its own level. -/
theorem uniform_full : ∀ᶠ N : ℕ in atTop, Even N → ∀ (k : List ℕ) (s : Finset (Finset ℕ)),
    s ⊆ eligible N k → ∀ D : Finset ℕ → ℝ,
    (∀ t ∈ s, (modulus t:ℝ) * level N ordinary (D t) ≤ (N:ℝ)^(0.499899:ℝ)) →
    ∀ σ : ℝ, σ * (∑ t ∈ s, price (decide (σ < 0)) N (modulus t) ordinary (D t) (T09.X N)) -
      3 * |σ| * (H N / 10^149) ≤ σ * ∑ t ∈ s, V04.restricted N ordinary (fun _ => 1) (modulus t) := by
  filter_upwards [uniform_of_beta, eventually_ge_atTop threshold] with N h hn he k s hs D hu σ
  simpa only [show (1:ℝ) + 2 = 3 by norm_num] using
    h he k s hs D hu σ 2 (by norm_num) (fun _ _ => beta_le_two hn he _ _)

end Article169.BL17
