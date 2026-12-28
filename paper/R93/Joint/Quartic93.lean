import Interior93

/-! Recursion with a correction depending on the location of the erased prime. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 11000000
open scoped Classical
namespace Article169.Quartic93
open Finset Real Sift Charge55 GoldbachBelowTwo.Sieve R74Marked
open R74Quartic (band g wt layer)
open Interior93 (limits tilt tilt_nn price reduced)
open private Article169.R74Quartic.primes from R74Quartic
attribute [local irreducible] Mertens52.eps
variable {N : ℕ} {t : Finset ℕ}
local notation "w" => ((0.105 : ℝ) - ordinary)
local notation "z" => (0.079899 : ℝ)

def eval (N : ℕ) : ℕ → Finset ℕ → ℝ
  | 0, _ => 1 / den 0
  | k+1, t => (1 + ∑ p ∈ t, tilt N (k+1) p * eval N k (t.erase p)) / den (k+1)

theorem nn (k : ℕ) (ht : t ⊆ band N) : 0 ≤ eval N k t := by
  induction k generalizing t with
  | zero => exact div_nonneg zero_le_one (den_pos 0).le
  | succ k ih =>
    rw [eval]
    exact div_nonneg (add_nonneg zero_le_one (sum_nonneg fun p hp =>
      mul_nonneg (tilt_nn _ p (ht hp)) (ih ((erase_subset p t).trans ht)))) (den_pos _).le

theorem reciprocal (k : ℕ) (ht : t ⊆ band N) (hc : t.card = k) :
    1 ≤ (den k - ∑ p ∈ t, g N p) * eval N k t := by
  induction k generalizing t with
  | zero =>
    rw [card_eq_zero.mp hc,sum_empty,sub_zero,eval,mul_one_div,div_self (den_pos 0).ne']
  | succ k ih =>
    let D := den (k+1) - ∑ p ∈ t, g N p
    have upper : D ≤ den (k+1) :=
      sub_le_self _ (sum_nonneg fun p hp => (limits (ht hp)).1)
    have each (p : ℕ) (hp : p ∈ t) :
        g N p ≤ D * (tilt N (k+1) p * eval N k (t.erase p)) := by
      have sub := (erase_subset p t).trans ht
      have card : (t.erase p).card = k := by rw [card_erase_of_mem hp,hc]; rfl
      obtain ⟨hl,hu⟩ := limits (ht hp)
      have ed : den (k+1) = den k + w := by unfold den; push_cast; ring
      have eq : den k - ∑ q ∈ t.erase p, g N q = D - (w - g N p) := by
        unfold D
        linarith only [add_sum_erase t (g N) hp,ed]
      have corr : D * (Interior93.shape (g N p) / den (k+1)) ≤ Interior93.shape (g N p) := by
        rw [← mul_div_assoc,div_le_iff₀ (den_pos _),mul_comm D]
        exact mul_le_mul_of_nonneg_left upper (mul_nonneg hl (sub_nonneg.mpr hu))
      have hh : g N p * (den k - ∑ q ∈ t.erase p, g N q) ≤ D * tilt N (k+1) p := by
        rw [eq,tilt,mul_sub D]
        unfold Interior93.shape at corr ⊢
        linarith only [corr]
      rw [← mul_assoc]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right hh (nn _ sub))
      rw [mul_assoc]
      exact le_mul_of_one_le_right hl (ih sub card)
    have h := sum_le_sum each
    rw [← mul_sum] at h
    rw [eval,← mul_div_assoc,le_div_iff₀ (den_pos _)]
    unfold D at h
    linarith only [h]

def budget : ℕ → ℝ
  | 0 => 1 / den 0
  | k+1 => (0.187682164^(k+1) / ((k+1).factorial:ℝ) + price (k+1) * budget k) / den (k+1)

theorem integrated (hn : threshold ≤ N) (k : ℕ) :
    (∑ t ∈ (band N).powersetCard k, eval N k t * wt t) ≤ budget k := by
  induction k with
  | zero =>
    simp only [budget,eval,← mul_sum]
    have h := layer hn 0
    simp only [pow_zero,Nat.factorial_zero,Nat.cast_one,div_one] at h
    exact (mul_le_mul_of_nonneg_left h (div_nonneg zero_le_one (den_pos 0).le)).trans
      (le_of_eq (mul_one _))
  | succ k ih =>
    have hf (u : Finset ℕ) (hu : u ∈ (band N).powersetCard k) : 0 ≤ eval N k u :=
      nn _ (mem_powersetCard.mp hu).1
    have hl := reduced hn (k+1)
    have hsum : 0 ≤ ∑ u ∈ (band N).powersetCard k, eval N k u * wt u :=
      sum_nonneg fun u hu => mul_nonneg (hf u hu) (by unfold wt; positivity)
    have hpos := (sum_nonneg fun p hp => mul_nonneg
      (tilt_nn (k+1) p hp) (Interior93.weight_nn hp)).trans hl
    have h := (mark Article169.R74Quartic.primes (tilt_nn (k+1)) k _ hf).trans
      (mul_le_mul hl ih hsum hpos)
    simp only [budget,eval,div_mul_eq_mul_div,← sum_div,add_mul,one_mul,sum_add_distrib]
    exact div_le_div_of_nonneg_right (add_le_add (layer hn (k+1)) h) (den_pos _).le

#print axioms reciprocal
#print axioms integrated

def tariff (N : ℕ) (t : Finset ℕ) :=
  3.56214483598042 * z * eval N 4 t + 1 / 10^30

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
  refine add_le_add ?_ QuarticEnvelope74.residual
  rw [div_le_iff₀ hp]
  refine A90N06.c_upper.trans ?_
  obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp ht
  have h := reciprocal 4 hsub hcard
  change 1 ≤ (den 4 - Quartic70.excess N t) * _ at h
  unfold den at h
  unfold s
  push_cast at h
  rw [← mul_div_assoc, le_div_iff₀ (by norm_num : 0 < z)]
  linarith only [h]

theorem tariff_bound (hn : threshold ≤ N) :
    (∑ t ∈ Quartic70.window N, tariff N t * wt t) ≤
      0.000127396732892394 := by
  have h := integrated hn 4
  have h4 := layer hn 4
  change (∑ t ∈ (band N).powersetCard 4, tariff N t * wt t) ≤ _
  simp only [tariff, add_mul, mul_assoc, sum_add_distrib, ← mul_sum]
  norm_num [budget, price, den, ordinary, Nat.factorial] at h h4
  linarith only [h, h4]

theorem upper (hn : threshold ≤ N) (he : Even N) :
    (∑ t ∈ Quartic70.window N,
      Ideal53.price true N (modulus t) z (BE07.radius N t) (T09.X N)) ≤
    0.00179046314035118 * H N := by
  have hx := mul_nonneg (BL01.mass_nonneg N) (positive_density he z).le
  have h := mul_le_mul (tariff_bound hn) (Quartic70.scale hn he) hx (by norm_num)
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

theorem quartic (a : A85N12.Account N) (hn : threshold ≤ N) (he : Even N) :
    Quartic70.fourth N ≤ 0.00179046314035118 * H N +
      1.00000000000001 * A85N12.fee a 4 := by
  rw [Quartic70.fourth, Quartic70.anchor_eq]
  have hc : (0.079899:ℝ) ≤ ordinary := by norm_num [ordinary]
  have h := A85N12.localized a (s := Quartic70.window N) (D := BE07.radius N) (k := 4)
    hn he le_rfl hc (fun _ ht ↦ Quartic70.eligible hn ht)
    (fun _ ht => (mem_powersetCard.mp ht).2) (fun _ ht ↦ Quartic70.support hn ht) true
  refine le_trans ?_ (add_le_add (upper hn he) h)
  rw [← sum_add_distrib]
  refine sum_le_sum fun t _ => (Cut70.monotone N _ hc).trans
    ((Test53.tests hn he (by norm_num : (0:ℝ) < 0.079899) _ (BE07.radius N t)).2.trans ?_)
  rw [add_comm,← sub_le_iff_le_add]
  exact le_abs_self _


theorem fourth (hn : threshold ≤ N) (he : Even N) :
    Quartic70.fourth N ≤ 0.001790463146385 * H N := by
  obtain ⟨a,ha⟩ := A88N12.full_account hn he
  have h := quartic a hn he
  have hx (i : ℕ) : 0 ≤ A85N12.net a i := sum_nonneg fun _ _ => abs_nonneg _
  unfold A85N12.fee at h
  linarith only [h,ha,A85N12.split_net a,hx 1,hx 2,hx 3,hx 4,P13.hpos (above hn)]

#print axioms tariff_bound
#print axioms upper
#print axioms fourth
end Article169.Quartic93
