import Route54.U17
import Route54.U06

/-! A single absolute error estimate for all ordinary marks of a given key. -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000
open scoped Classical

namespace Article169.BL08
open Finset Filter Sift Kernel53 Ideal53 Scheme53 Wider51

variable {N : ℕ} {k : List ℕ} {s : Finset (Finset ℕ)} {B : ℝ}

/-- The fixed moduli themselves are in the reduced slice, even for the empty mark. -/
theorem base_subset (hn : threshold ≤ N) (hs : s ⊆ eligible N k)
    (D : Finset ℕ → ℝ)
    (hu : ∀ t ∈ s, (modulus t : ℝ) * Kernel53.level N ordinary (D t) ≤
      (N : ℝ)^(0.499899 : ℝ)) :
    s.image modulus ⊆ slice N := by
  intro m hm
  obtain ⟨t, ht, rfl⟩ := mem_image.mp hm
  have he := hs ht
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨T02.modulus_pos he, Nat.le_floor ?_⟩,
    (mem_filter.mp he).2.symm⟩
  have hz := (S10.z_gt_one_iff hn).mpr (by norm_num [ordinary] : 0 < ordinary)
  have hl : 1 ≤ Kernel53.level N ordinary (D t) := hz.le.trans (le_max_left _ _)
  have hN : (1:ℝ) ≤ N := by exact_mod_cast (show 1 < N from above hn).le
  exact (le_mul_of_one_le_right (Nat.cast_nonneg _) hl).trans
    ((hu t ht).trans (Real.rpow_le_rpow_of_exponent_le hN (by norm_num)))

/-- Inserting one mark adds exactly one new base modulus to the correction sum. -/
theorem correction_bound (hs : s ⊆ eligible N k) (D : Finset ℕ → ℝ) (up : Bool)
    (hb : ∀ t ∈ s, |T04.beta up N ordinary (D t)| ≤ B) :
    (∑ t ∈ s, |Ux17.center up N (modulus t) ordinary (D t) -
      price up N (modulus t) ordinary (D t) (T09.X N)|) ≤
      B * ∑ m ∈ s.image modulus, |Ux17.E N m| := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert t s ht ih =>
    have hs' : s ⊆ eligible N k := (subset_insert t s).trans hs
    have he := hs (mem_insert_self t s)
    have hnew : modulus t ∉ s.image modulus := by
      intro hm
      obtain ⟨u, hu, eq⟩ := mem_image.mp hm
      exact ht ((T02.modulus_injOn N k (hs' hu) he eq) ▸ hu)
    rw [sum_insert ht, image_insert, sum_insert hnew, mul_add]
    refine add_le_add ?_ (ih hs' fun u hu => hb u (mem_insert_of_mem hu))
    rw [Ux17.center, T04.center, add_sub_cancel_left, abs_mul]
    exact mul_le_mul_of_nonneg_right (hb t (mem_insert_self _ _)) (abs_nonneg _)

/-- The centered error costs one slice sum and the base correction costs at most B more. -/
theorem marks_bound_of_beta (hn : threshold ≤ N) (hs : s ⊆ eligible N k)
    (D : Finset ℕ → ℝ)
    (hu : ∀ t ∈ s, (modulus t : ℝ) * Kernel53.level N ordinary (D t) ≤
      (N : ℝ)^(0.499899 : ℝ)) (up : Bool) (hB : 0 ≤ B)
    (hb : ∀ t ∈ s, |T04.beta up N ordinary (D t)| ≤ B) :
    (∑ t ∈ s, |test up N (modulus t) ordinary (D t) (realAP N) -
      price up N (modulus t) ordinary (D t) (T09.X N)|) ≤
      (1+B) * ∑ m ∈ slice N, |Ux17.E N m| := by
  refine (sum_le_sum (s := s) fun t _ =>
    abs_sub_le _ (Ux17.center up N (modulus t) ordinary (D t)) _).trans ?_
  rw [sum_add_distrib, add_mul, one_mul]
  exact add_le_add (Ux17.marks_bound hn hs D hu up)
    ((correction_bound hs D up hb).trans (mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg (base_subset hn hs D hu) fun _ _ _ => abs_nonneg _) hB))

/-- At the ordinary cutoff both sieve directions satisfy the required coefficient bound. -/
theorem beta_le (hn : threshold ≤ N) (he : Even N) (up : Bool) (D : ℝ) :
    |T04.beta up N ordinary D| ≤ 2 := by
  refine (Ux06.beta_density hn (by norm_num [ordinary] : 0 < ordinary) up D).trans ?_
  have hv : Q11.density (small N ordinary) ≤ 1 / 10 :=
    (T10.density_le hn he le_rfl).trans (one_div_le_one_div_of_le (by norm_num)
      (le_self_pow₀ (by norm_num) (by decide : (10001 : ℕ) ≠ 0)))
  linarith only [hv]

/-- Finite form with an explicit discrepancy hypothesis. No parity condition is needed
when the bound on the base coefficient is supplied. -/
theorem ideal_error_of_beta (hn : threshold ≤ N)
    (hv : (∑ m ∈ slice N, |Ux17.E N m|) ≤ H N / 10^149)
    (hs : s ⊆ eligible N k) (D : Finset ℕ → ℝ)
    (hu : ∀ t ∈ s, (modulus t : ℝ) * Kernel53.level N ordinary (D t) ≤
      (N : ℝ)^(0.499899 : ℝ)) (up : Bool)
    (hb : ∀ t ∈ s, |T04.beta up N ordinary (D t)| ≤ 2) :
    (∑ t ∈ s, |test up N (modulus t) ordinary (D t) (realAP N) -
      price up N (modulus t) ordinary (D t) (T09.X N)|) ≤ 3 * H N / 10^149 := by
  refine (marks_bound_of_beta hn hs D hu up (by norm_num) hb).trans ?_
  rw [show (1:ℝ) + 2 = 3 by norm_num, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hv (by norm_num)

/-- One threshold works simultaneously for every key, subfamily, radius and sign. -/
theorem uniform_of_beta : ∀ᶠ N : ℕ in atTop, ∀ (k : List ℕ) (s : Finset (Finset ℕ)),
    s ⊆ eligible N k → ∀ D : Finset ℕ → ℝ,
    (∀ t ∈ s, (modulus t : ℝ) * Kernel53.level N ordinary (D t) ≤ (N : ℝ)^(0.499899 : ℝ)) →
    ∀ up : Bool, (∀ t ∈ s, |T04.beta up N ordinary (D t)| ≤ 2) →
    (∑ t ∈ s, |test up N (modulus t) ordinary (D t) (realAP N) -
      price up N (modulus t) ordinary (D t) (T09.X N)|) ≤ 3 * H N / 10^149 := by
  filter_upwards [Ux17.bv_l1, eventually_ge_atTop threshold] with N hv hn k s hs D hu up hb
  exact ideal_error_of_beta hn hv hs D hu up hb

/-- For even targets the absolute bound needs no separate beta hypothesis. -/
theorem marks_bound : ∀ᶠ N : ℕ in atTop, Even N → ∀ (k : List ℕ) (s : Finset (Finset ℕ)),
    s ⊆ eligible N k → ∀ D : Finset ℕ → ℝ,
    (∀ t ∈ s, (modulus t : ℝ) * Kernel53.level N ordinary (D t) ≤ (N : ℝ)^(0.499899 : ℝ)) →
    ∀ up : Bool, (∑ t ∈ s, |test up N (modulus t) ordinary (D t) (realAP N) -
      price up N (modulus t) ordinary (D t) (T09.X N)|) ≤ 3 * H N / 10^149 := by
  filter_upwards [uniform_of_beta, eventually_ge_atTop threshold] with N h hn he k s hs D hu up
  exact h k s hs D hu up (fun _ _ => beta_le hn he up _)

/-- Two-sided deviation of the entire sum of tests from its ideal price. -/
theorem ideal_error : ∀ᶠ N : ℕ in atTop, Even N → ∀ (k : List ℕ) (s : Finset (Finset ℕ)),
    s ⊆ eligible N k → ∀ D : Finset ℕ → ℝ,
    (∀ t ∈ s, (modulus t : ℝ) * Kernel53.level N ordinary (D t) ≤ (N : ℝ)^(0.499899 : ℝ)) →
    ∀ up : Bool,
    |(∑ t ∈ s, test up N (modulus t) ordinary (D t) (realAP N)) -
      (∑ t ∈ s, price up N (modulus t) ordinary (D t) (T09.X N))| ≤ 3 * H N / 10^149 := by
  filter_upwards [marks_bound] with N h he k s hs D hu up
  rw [← sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans (h he k s hs D hu up)

/-- The actual restricted sum lies between the two ideal prices with one error per side. -/
theorem restricted_bounds : ∀ᶠ N : ℕ in atTop, Even N → ∀ (k : List ℕ) (s : Finset (Finset ℕ)),
    s ⊆ eligible N k → ∀ D : Finset ℕ → ℝ,
    (∀ t ∈ s, (modulus t : ℝ) * Kernel53.level N ordinary (D t) ≤ (N : ℝ)^(0.499899 : ℝ)) →
    (∑ t ∈ s, price false N (modulus t) ordinary (D t) (T09.X N)) - 3 * H N / 10^149 ≤
      (∑ t ∈ s, V04.restricted N ordinary (fun _ => 1) (modulus t)) ∧
    (∑ t ∈ s, V04.restricted N ordinary (fun _ => 1) (modulus t)) ≤
      (∑ t ∈ s, price true N (modulus t) ordinary (D t) (T09.X N)) + 3 * H N / 10^149 := by
  filter_upwards [ideal_error, eventually_ge_atTop threshold] with N h hn he k s hs D hu
  have ht (t : Finset ℕ) := Test53.tests hn he (by norm_num [ordinary] : 0 < ordinary)
    (modulus t) (D t)
  have hv := h he k s hs D hu
  constructor
  · refine le_trans ?_ (sum_le_sum (s := s) fun t _ => (ht t).1)
    linarith only [(abs_le.mp (hv false)).1]
  · refine le_trans (sum_le_sum (s := s) fun t _ => (ht t).2) ?_
    linarith only [(abs_le.mp (hv true)).2]

/-- Negative multipliers exchange the upper and lower prices. -/
theorem uniform_sign : ∀ᶠ N : ℕ in atTop, Even N → ∀ (k : List ℕ) (s : Finset (Finset ℕ)),
    s ⊆ eligible N k → ∀ D : Finset ℕ → ℝ,
    (∀ t ∈ s, (modulus t : ℝ) * Kernel53.level N ordinary (D t) ≤ (N : ℝ)^(0.499899 : ℝ)) →
    ∀ σ : ℝ,
    σ * (∑ t ∈ s, price (decide (σ < 0)) N (modulus t) ordinary (D t) (T09.X N)) -
      |σ| * (3 * H N / 10^149) ≤
        σ * (∑ t ∈ s, V04.restricted N ordinary (fun _ => 1) (modulus t)) ∧
    σ * (∑ t ∈ s, V04.restricted N ordinary (fun _ => 1) (modulus t)) ≤
      σ * (∑ t ∈ s, price (decide (0 ≤ σ)) N (modulus t) ordinary (D t) (T09.X N)) +
        |σ| * (3 * H N / 10^149) := by
  filter_upwards [restricted_bounds] with N h he k s hs D hu σ
  obtain ⟨hl,hr⟩ := h he k s hs D hu
  rcases lt_or_ge σ 0 with hσ | hσ
  · rw [decide_eq_true hσ, decide_eq_false hσ.not_ge, abs_of_neg hσ]
    constructor
    · linarith only [mul_le_mul_of_nonpos_left hr hσ.le]
    · linarith only [mul_le_mul_of_nonpos_left hl hσ.le]
  · rw [decide_eq_false hσ.not_gt, decide_eq_true hσ, abs_of_nonneg hσ]
    exact ⟨by simpa only [mul_sub] using mul_le_mul_of_nonneg_left hl hσ,
      by simpa only [mul_add] using mul_le_mul_of_nonneg_left hr hσ⟩

/-- Every signed ledger observation has a unit multiplier in absolute value. -/
theorem row_bounds : ∀ᶠ N : ℕ in atTop, Even N → ∀ r ∈ Book52.marked, ∀ D : Finset ℕ → ℝ,
    (∀ t ∈ eligible N r.key, (modulus t : ℝ) * Kernel53.level N ordinary (D t) ≤
      (N : ℝ)^(0.499899 : ℝ)) →
    (r.sign : ℝ) * (∑ t ∈ eligible N r.key,
      price (decide (r.sign < 0)) N (modulus t) ordinary (D t) (T09.X N)) -
      3 * H N / 10^149 ≤ Book52.obs N r ∧
    Book52.obs N r ≤ (r.sign : ℝ) * (∑ t ∈ eligible N r.key,
      price (decide (0 ≤ r.sign)) N (modulus t) ordinary (D t) (T09.X N)) +
      3 * H N / 10^149 := by
  filter_upwards [uniform_sign] with N h he r hr D hu
  have ha : |(r.sign : ℝ)| = 1 := by
    exact_mod_cast Q12.row_abs_sign r (List.mem_filter.mp hr).1
  rw [Marked53.exact_obs hr, Scheme53.restrict]
  have hsign : (0 : ℝ) ≤ (r.sign : ℝ) ↔ 0 ≤ r.sign := by norm_cast
  simpa only [ha, one_mul, Int.cast_lt_zero, hsign] using
    h he r.key (eligible N r.key) (Subset.refl _) D hu (r.sign : ℝ)

end Article169.BL08
