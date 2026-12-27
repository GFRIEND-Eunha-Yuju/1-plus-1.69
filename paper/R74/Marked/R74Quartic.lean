import R74Marked

/-! Pointwise upper bound for the fourth moment via recursive marked sums. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 10000000
open scoped Classical
namespace Article169.R74Quartic
open Finset Real Sift Duo55 Charge55 GoldbachBelowTwo.Sieve R74Marked
open private Article169.BM17.in_early from Route57.M17
attribute [local irreducible] Mertens52.eps

local notation "z" => (0.079899 : ℝ)
local notation "M" => (0.187682164 : ℝ)
local notation "L" => (0.00163340617768 : ℝ)
local notation "B" => (3.5621452 : ℝ)
variable {N : ℕ} {t : Finset ℕ}

def band (N : ℕ) := J12a.band N 0
def g (N p : ℕ) := V04.size N p - ordinary
def wt (u : Finset ℕ) : ℝ := 1 / ((modulus u).totient : ℝ)
def budget : ℕ → ℝ
  | 0 => 1 / den 0
  | k+1 => (M^(k+1) / ((k+1).factorial : ℝ) + L * budget k) / den (k+1)

private theorem primes (p : ℕ) (hp : p ∈ band N) : p.Prime :=
  BD05.early_prime N p (Article169.BM17.in_early hp)

private theorem gn (p : ℕ) (hp : p ∈ band N) : 0 ≤ g N p :=
  sub_nonneg.mpr (BM19.band_size hp).1

theorem layer (hn : threshold ≤ N) (k : ℕ) :
    (∑ t ∈ (band N).powersetCard k, wt t) ≤ M^k / (k.factorial : ℝ) := by
  have hu : Z10.mass (band N) ≤ M := by
    refine le_trans (BL09.band_numeric hn (by decide : 0 < 16)) ?_
    norm_num [BL09.width, List.getD]
  exact (Z10.layer_le _ primes k).trans (div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (Z10.mass_nonneg _ primes) hu k) (Nat.cast_nonneg _))

theorem cover_sum (hn : threshold ≤ N) (k : ℕ) :
    (∑ t ∈ (band N).powersetCard k, cover (g N) k t * wt t) ≤ budget k := by
  induction k with
  | zero =>
    simp only [budget, cover, ← mul_sum]
    have h := layer hn 0
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one] at h
    exact (mul_le_mul_of_nonneg_left h (div_nonneg zero_le_one (den_pos 0).le)).trans
      (le_of_eq (mul_one _))
  | succ k ih =>
    have hf (u : Finset ℕ) (hu : u ∈ (band N).powersetCard k) : 0 ≤ cover (g N) k u :=
      cover_nonneg gn _ (mem_powersetCard.mp hu).1
    have hl : (∑ p ∈ band N, g N p * Z13.a p) ≤ L := R71A14.moment_refined hn
    have hsum : 0 ≤ ∑ u ∈ (band N).powersetCard k, cover (g N) k u * wt u :=
      sum_nonneg fun u hu ↦ mul_nonneg (hf u hu) (by unfold wt; positivity)
    have h := (mark primes gn k _ hf).trans (mul_le_mul hl ih hsum (by norm_num))
    simp only [budget, cover, div_mul_eq_mul_div, ← sum_div, add_mul, one_mul, sum_add_distrib]
    exact div_le_div_of_nonneg_right (add_le_add (layer hn (k+1)) h) (den_pos _).le

def tariff (N : ℕ) (t : Finset ℕ) := B * z * cover (g N) 4 t + 1 / 10^6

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
  refine add_le_add ?_ Positive54.eps_small
  rw [div_le_iff₀ hp]
  refine BP15.constant_upper.trans ?_
  have gw (p : ℕ) (hp : p ∈ band N) : g N p ≤ 0.105 - ordinary :=
    sub_le_sub_right (BM19.band_size hp).2.le _
  obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp ht
  have h := reciprocal gn gw 4 hsub hcard
  change 1 ≤ (den 4 - Quartic70.excess N t) * _ at h
  unfold den at h
  unfold s
  push_cast at h
  rw [← mul_div_assoc, le_div_iff₀ (by norm_num : 0 < z)]
  linarith only [h]

theorem integrated (hn : threshold ≤ N) :
    (∑ t ∈ Quartic70.window N, tariff N t * wt t) ≤ 0.000128980798184671 := by
  have h := cover_sum hn 4
  have h4 := layer hn 4
  change (∑ t ∈ (band N).powersetCard 4, tariff N t * wt t) ≤ _
  simp only [tariff, add_mul, mul_assoc, sum_add_distrib, ← mul_sum]
  norm_num [budget, den, ordinary, Nat.factorial] at h h4
  linarith only [h, h4]

theorem price (hn : threshold ≤ N) (he : Even N) :
    (∑ t ∈ Quartic70.window N,
      Ideal53.price true N (modulus t) z (BE07.radius N t) (T09.X N)) ≤
    0.001812725960232 * H N := by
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
    Quartic70.fourth N ≤ 0.001812725960232 * H N + 3.9 * totalErr N := by
  rw [Quartic70.fourth, Quartic70.anchor_eq]
  exact (Cut70.upper (s := Quartic70.window N) (D := BE07.radius N)
    hn he (by norm_num : 0 < z) (by norm_num [ordinary])
    (fun _ ht ↦ Quartic70.eligible hn ht) (fun _ ht ↦ Quartic70.support hn ht)).trans
      (add_le_add (price hn he) le_rfl)

end Article169.R74Quartic
