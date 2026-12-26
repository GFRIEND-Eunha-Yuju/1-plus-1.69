import Route54.T02
import Route54.T04
import Route54.T09
import Route54.T17

/-! Unweighted prime counts at the enlarged level. The error is shared by
all eligible marks of one key, since their supported moduli are distinct. -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3500000
open scoped Classical
namespace Article169.Ux17
open Finset Filter Real Kernel53 Ideal53 Scheme53 Sift Wider51
open GoldbachBelowTwo GoldbachBelowTwo.Sieve GoldbachBelowTwo.Lower170.Decomp

variable {N d q : ℕ} {a c D : ℝ} {k : List ℕ}

def E (N : ℕ) : Data := T04.err (realAP N) (T09.X N)
def center (up : Bool) (N d : ℕ) (c D : ℝ) :=
  T04.center up N d c D (realAP N) (T09.X N)

theorem bv_l1 : ∀ᶠ N : ℕ in atTop, (∑ m ∈ slice N, |E N m|) ≤ H N / 10^149 := by
  filter_upwards [T09.realAP_small] with N h
  have hc : ∀ q ∈ slice N, 0 ≤ (1:ℝ) ∧ (1:ℝ) ≤ 54 * Weighted.tau q ^ 3 := by
    intro q hq
    have hp : 1 ≤ Weighted.tau q := by
      unfold Weighted.tau
      exact_mod_cast (show 1 ≤ q.divisors.card from card_pos.mpr
        ⟨1,Nat.one_mem_divisors.mpr (Nat.one_le_iff_ne_zero.mp
          (mem_Icc.mp (mem_filter.mp hq).1).1)⟩)
    exact ⟨zero_le_one, by linarith only [one_le_pow₀ hp (n:=3)]⟩
  simpa only [one_mul, E, T04.err] using h (fun _ => 1) hc

/-- An exact product condition, allowing the level to depend on the mark. -/
theorem width_le (hn : threshold ≤ N)
    (h : (d:ℝ) * Kernel53.level N c D ≤ (N:ℝ)^(0.499899:ℝ)) :
    (d:ℝ) * T04.width N c D ≤ (N:ℝ)^(0.4999:ℝ) := by
  have hp : 0 < (N:ℝ) := by exact_mod_cast zero_lt_one.trans (show 1 < N from above hn)
  have hl : 0 ≤ Kernel53.level N c D :=
    (rpow_pos_of_pos hp c).le.trans (le_max_left _ _)
  change (d:ℝ) * (T17.pre N c * Kernel53.level N c D) ≤ _
  rw [mul_left_comm]
  refine (mul_le_mul (T17.pre_le hn c) h (by positivity) (by positivity)).trans_eq ?_
  rw [← rpow_add hp]
  norm_num

/-- Both signs use the same unweighted discrepancy, including the base correction. -/
theorem test_eq (hs : separated N d c) (up : Bool) (D : ℝ) :
    test up N d c D (realAP N) - center up N d c D =
      ∑ q ∈ (modulus (small N c)).divisors,
        Kernel53.coeff up N c D q * E N (Nat.lcm d q) := by
  rw [center, T04.center, ← sub_sub, ← Ideal53.value hs, ← test_sub]
  unfold test Kernel53.tail T04.beta
  simp only [Pi.sub_apply, ideal, T04.err, E, mul_sub, sum_sub_distrib]
  simp only [Lower170.wDensity, modulus, sub_mul, sum_mul, mul_assoc]
  ring

theorem centered : ∀ᶠ N : ℕ in atTop, Even N → ∀ (d : ℕ) (c D : ℝ),
    0 < d → d.Coprime N → 0 < c → separated N d c →
    (d:ℝ) * Kernel53.level N c D ≤ (N:ℝ)^(0.499899:ℝ) → ∀ up : Bool,
    |test up N d c D (realAP N) - center up N d c D| ≤ H N / 10^149 := by
  filter_upwards [bv_l1, eventually_ge_atTop threshold] with N hb hn he d c D hd hr hc hs h up
  rw [center, T04.center, ← sub_sub]
  exact (T04.test_bound hn he hc hd hr hs (width_le hn h) up _ _).trans hb

theorem bv_direct : ∀ᶠ N : ℕ in atTop, ∀ (d : ℕ) (a c D : ℝ) (up : Bool),
    0 < d → d.Coprime N → (d:ℝ) ≤ (N:ℝ)^a → 0 < c → a + c ≤ 0.499899 →
    D ≤ (N:ℝ)^(0.499899 - a) → separated N d c →
    |∑ q ∈ (modulus (small N c)).divisors,
      Kernel53.coeff up N c D q * E N (Nat.lcm d q)| ≤ H N / 10^149 := by
  filter_upwards [bv_l1, eventually_ge_atTop threshold] with N hb hn d a c D up hd hr hu hc ha hD hs
  let f : Data := fun m => if m.Coprime N then E N m else 0
  have h := T17.bv_sum hn hd hu hc ha hD hs up f
  have eq : ∀ q ∈ (modulus (small N c)).divisors, f (Nat.lcm d q) = E N (Nat.lcm d q) := by
    intro q hq
    have hp : (modulus (small N c)).Coprime N :=
      (Sift.coprime (mem_powerset.mpr (Subset.refl _))).symm
    have hq' := Nat.Coprime.of_dvd_left (Nat.mem_divisors.mp hq).1 hp
    exact ite_eq_left ((hr.mul_left hq').of_dvd_left (Nat.lcm_dvd_mul _ _))
  refine le_trans (le_of_eq (congrArg abs (sum_congr rfl fun q hq =>
    congrArg (_ * ·) (eq q hq).symm))) (h.trans ?_)
  simpa only [Wider51.slice, sum_filter, f, apply_ite abs, abs_zero] using hb

theorem restricted_bounds : ∀ᶠ N : ℕ in atTop, Even N → ∀ (d : ℕ) (c D : ℝ),
    0 < d → d.Coprime N → 0 < c → separated N d c →
    (d:ℝ) * Kernel53.level N c D ≤ (N:ℝ)^(0.499899:ℝ) →
    center false N d c D - H N / 10^149 ≤ V04.restricted N c (fun _ => 1) d ∧
    V04.restricted N c (fun _ => 1) d ≤ center true N d c D + H N / 10^149 := by
  filter_upwards [centered, eventually_ge_atTop threshold] with N ht hn he d c D hd hr hc hs hD
  have h := ht he d c D hd hr hc hs hD
  obtain ⟨hl,hu⟩ := Test53.tests hn he hc d D
  exact ⟨le_trans (by linarith only [(abs_le.mp (h false)).1]) hl,
    hu.trans (by linarith only [(abs_le.mp (h true)).2])⟩

theorem signed_mark : ∀ᶠ N : ℕ in atTop, Even N → ∀ (k : List ℕ) (t : Finset ℕ), t ∈ eligible N k →
    ∀ (D : ℝ), (modulus t : ℝ) * Kernel53.level N ordinary D ≤ (N:ℝ)^(0.499899:ℝ) →
    ∀ σ : ℝ, σ * center (decide (σ < 0)) N (modulus t) ordinary D -
      |σ| * (H N / 10^149) ≤ σ * V04.restricted N ordinary (fun _ => 1) (modulus t) := by
  filter_upwards [restricted_bounds] with N h he k t ht D hD σ
  obtain ⟨hl,hu⟩ := h he _ _ D (T02.modulus_pos ht) (mem_filter.mp ht).2.symm
    (by norm_num [ordinary]) (T02.eligible_separated ht) hD
  by_cases hs : σ < 0
  · rw [decide_eq_true hs, abs_of_neg hs]
    linarith only [mul_le_mul_of_nonpos_left hu hs.le]
  · rw [decide_eq_false hs,abs_of_nonneg (le_of_not_gt hs)]
    linarith only [mul_le_mul_of_nonneg_left hl (le_of_not_gt hs)]

/-- A single discrepancy budget for a whole family with mark-dependent levels. -/
theorem marks_bound (hn : threshold ≤ N) {s : Finset (Finset ℕ)} (hs : s ⊆ eligible N k)
    (D : Finset ℕ → ℝ) (hu : ∀ t ∈ s, (modulus t:ℝ) * Kernel53.level N ordinary (D t) ≤
      (N:ℝ)^(0.499899:ℝ)) (up : Bool) :
    (∑ t ∈ s, |test up N (modulus t) ordinary (D t) (realAP N) -
      center up N (modulus t) ordinary (D t)|) ≤ ∑ m ∈ Wider51.slice N, |E N m| := by
  let P := (modulus (small N ordinary)).divisors
  let w (x : Finset ℕ × ℕ) := Kernel53.coeff up N ordinary (D x.1) x.2
  let F := fun x : Finset ℕ × ℕ => Nat.lcm (modulus x.1) x.2
  let R := (s ×ˢ P).filter fun x => w x ≠ 0
  have hinj : Set.InjOn F (↑R : Set (Finset ℕ × ℕ)) := by
    apply (T02.lcm_injOn N k).mono
    intro x hx
    obtain ⟨ht,hq⟩ := mem_product.mp (mem_filter.mp (show x ∈ R from hx)).1
    exact mem_product.mpr ⟨hs ht,hq⟩
  have ho : 0 < ordinary := by norm_num [ordinary]
  have hsub : R.image F ⊆ Wider51.slice N := by
    intro m hm
    obtain ⟨⟨t,q⟩,hx,rfl⟩ := mem_image.mp hm
    obtain ⟨htq,hw⟩ := mem_filter.mp hx
    obtain ⟨ht,hq⟩ := mem_product.mp htq
    have hq' := (Nat.mem_divisors.mp hq).1
    have hte := hs ht
    change Nat.lcm (modulus t) q ∈ _
    rw [(T02.coprime_of_dvd hte hq').lcm_eq_mul]
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨T02.modulus_mul_pos hte hq',Nat.le_floor ?_⟩,
      (T02.coprime_mul hte hq').symm⟩
    rw [Nat.cast_mul]
    have hqle := (T17.coeff_bounds (D := D t) hn ho up hq).2 hw
    exact (mul_le_mul_of_nonneg_left hqle.le (Nat.cast_nonneg _)).trans (width_le hn (hu t ht))
  calc
    _ ≤ ∑ x ∈ s ×ˢ P, |w x * E N (F x)| := by
      rw [sum_product]
      refine sum_le_sum fun t ht => ?_
      rw [test_eq (T02.eligible_separated (hs ht))]
      exact abs_sum_le_sum_abs _ _
    _ = ∑ x ∈ R, |w x * E N (F x)| := by
      symm
      refine sum_subset (filter_subset _ _) fun x h hx => ?_
      rw [show w x = 0 from not_ne_iff.mp (fun ne => hx (mem_filter.mpr ⟨h,ne⟩)),zero_mul,abs_zero]
    _ ≤ ∑ m ∈ R.image F, |E N m| := by
      rw [sum_image hinj]
      refine sum_le_sum fun x hx => ?_
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (T17.coeff_bounds (D := D x.1) hn ho up
        (mem_product.mp (mem_filter.mp hx).1).2).1
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => abs_nonneg _

/-- A common signed multiplier costs one error term, independent of the family size. -/
theorem uniform_sign : ∀ᶠ N : ℕ in atTop, Even N → ∀ (k : List ℕ) (s : Finset (Finset ℕ)),
    s ⊆ eligible N k → ∀ D : Finset ℕ → ℝ,
    (∀ t ∈ s, (modulus t:ℝ) * Kernel53.level N ordinary (D t) ≤ (N:ℝ)^(0.499899:ℝ)) →
    ∀ σ : ℝ, σ * (∑ t ∈ s, center (decide (σ < 0)) N (modulus t) ordinary (D t)) -
      |σ| * (H N / 10^149) ≤ σ * ∑ t ∈ s, V04.restricted N ordinary (fun _ => 1) (modulus t) := by
  filter_upwards [bv_l1, eventually_ge_atTop threshold] with N hb hn he k s hs D hu σ
  have h (up : Bool) := (abs_sum_le_sum_abs _ _).trans ((marks_bound hn hs D hu up).trans hb)
  simp only [sum_sub_distrib, abs_le] at h
  have ht (t : Finset ℕ) := Test53.tests hn he (by norm_num [ordinary] : 0 < ordinary)
    (modulus t) (D t)
  by_cases hσ : σ < 0
  · rw [decide_eq_true hσ, abs_of_neg hσ]
    have hu' := sum_le_sum (s := s) fun t _ => (ht t).2
    linarith only [mul_le_mul_of_nonpos_left hu' hσ.le,
      mul_le_mul_of_nonpos_left (h true).2 hσ.le]
  · rw [decide_eq_false hσ, abs_of_nonneg (le_of_not_gt hσ)]
    have hl := sum_le_sum (s := s) fun t _ => (ht t).1
    linarith only [mul_le_mul_of_nonneg_left hl (le_of_not_gt hσ),
      mul_le_mul_of_nonneg_left (h false).1 (le_of_not_gt hσ)]

end Article169.Ux17
