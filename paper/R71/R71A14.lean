import Quartic70

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 6500000
open scoped Classical

namespace Article169.R71A14
open Finset Real Sift Duo55 Charge55 GoldbachBelowTwo.Sieve
open private Article169.BM17.in_early from Route57.M17

variable {N p : ℕ} {t : Finset ℕ}
local notation "z" => (0.079899 : ℝ)

/-- The public pair-layer certificate sharpens the first-band mass used in
the quartic moment. -/
theorem mass_lower (hn : threshold ≤ N) :
    0.18768216303 ≤ Z10.mass (J12a.band N 0) := by
  have pr (p : ℕ) (hp : p ∈ J12a.band N 0) :=
    BD05.early_prime N p (Article169.BM17.in_early hp)
  have hp := Article169.R66A08.pair_mass hn
  have hu := Z10.layer_le (J12a.band N 0) pr 2
  have hm := Z10.mass_nonneg (J12a.band N 0) pr
  norm_num [Nat.factorial] at hu
  have hnum : (0.18768216303 : ℝ)^2 ≤
      2 * (0.01761229716056047 : ℝ) := by norm_num
  have hpair : 2 * (0.01761229716056047 : ℝ) ≤
      2 * Z10.layer (J12a.band N 0) 2 := by linarith
  have hlayer : 2 * Z10.layer (J12a.band N 0) 2 ≤
      (Z10.mass (J12a.band N 0))^2 := by linarith
  have hsquare : (0.18768216303 : ℝ)^2 ≤
      (Z10.mass (J12a.band N 0))^2 :=
    hnum.trans (hpair.trans hlayer)
  nlinarith only [hsquare, hm]

/-- Recompute the first logarithmic excess moment with the sharper
actual-prime mass lower bound. -/
theorem moment_refined (hn : threshold ≤ N) :
    (∑ p ∈ J12a.band N 0, (V04.size N p - ordinary) * Z13.a p) ≤
      0.00163340617768 := by
  have hm := BE15.moment hn (by decide : 0 < 16)
  rw [show Range52.edge 0 = 100/1149 by
      norm_num [Range52.edge, Tables.edges, List.getD],
    show Range52.edge (0+1) = 0.105 by
      norm_num [Range52.edge, Tables.edges, List.getD]] at hm
  have hl : 0.18768216303 ≤
      ∑ p ∈ J12a.band N 0, Z13.a p := by
    simpa only [Z10.mass, Z13.a] using mass_lower hn
  have hu : (∑ p ∈ J12a.band N 0, V04.size N p * Z13.a p) ≤
      0.105 - 100/1149 + 1/10^12 := by
    simpa only [V04.size, Z13.a, mul_one_div] using hm
  simp only [ordinary, sub_mul, sum_sub_distrib, ← mul_sum]
  linarith

/-- The refined moment is inserted into the same variable-level layer
decomposition, retaining the original fourth-layer support estimate. -/
theorem integrated_refined (hn : threshold ≤ N) :
    (∑ t ∈ Quartic70.window N,
      (1.8752826 + 23.470651 * Quartic70.excess N t) *
        (1 / ((modulus t).totient : ℝ))) ≤
      0.000139191209681 := by
  have pr (p : ℕ) (hp : p ∈ J12a.band N 0) :=
    BD05.early_prime N p (Article169.BM17.in_early hp)
  have hu : Z10.mass (J12a.band N 0) ≤ 0.187682164 := by
    refine le_trans (BL09.band_numeric hn (by decide : 0 < 16)) ?_
    norm_num [BL09.width, List.getD]
  have ht (k : ℕ) : Z10.layer (J12a.band N 0) k ≤
      0.187682164^k / (k.factorial : ℝ) :=
    (Z10.layer_le _ pr k).trans (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (Z10.mass_nonneg _ pr) hu k)
      (Nat.cast_nonneg _))
  have hh := Quartic70.weighted_layer _ pr
    (fun p ↦ V04.size N p - ordinary)
    (fun p hp ↦ sub_nonneg.mpr (BM19.band_size hp).1)
  have hz : 0 ≤ Z10.layer (J12a.band N 0) 3 :=
    sum_nonneg fun _ _ ↦ by positivity
  have h := hh.trans (mul_le_mul (moment_refined hn) (ht 3) hz (by norm_num))
  have h4 := ht 4
  norm_num [Nat.factorial] at h h4
  unfold Quartic70.window Quartic70.excess
  simp only [add_mul, mul_assoc, sum_add_distrib, ← mul_sum]
  unfold Z10.layer at h4
  norm_num at h4 ⊢
  linarith only [h, h4]

/-- Stronger quartic main term obtained from the refined first-band moment. -/
theorem main_refined (hn : threshold ≤ N) (he : Even N) :
    (∑ t ∈ Quartic70.window N,
      Ideal53.price true N (modulus t) z (BE07.radius N t) (T09.X N)) ≤
    0.0019562254443 * H N := by
  have hx := mul_nonneg (BL01.mass_nonneg N)
    (positive_density he z).le
  have h := mul_le_mul (integrated_refined hn) (Quartic70.scale hn he) hx
    (by norm_num)
  refine le_trans ?_ (h.trans ?_)
  · rw [sum_mul]
    refine sum_le_sum fun t ht ↦ ?_
    have hw := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (Quartic70.factor hn ht)
        (by positivity : (0 : ℝ) ≤ 1 / ((modulus t).totient : ℝ))) hx
    unfold Ideal53.price
    convert hw using 1
    ring
  · linarith only [P13.hpos (above hn)]

/-- The quartic bound with the refined coefficient. -/
theorem bound_refined (hn : threshold ≤ N) (he : Even N) :
    Quartic70.fourth N ≤
      0.0019562254443 * H N + 3.9 * totalErr N := by
  rw [Quartic70.fourth, Quartic70.anchor_eq]
  exact (Cut70.upper (s := Quartic70.window N) (D := BE07.radius N)
    hn he (by norm_num : 0 < z) (by norm_num [ordinary])
    (fun _ ht ↦ Quartic70.eligible hn ht)
    (fun _ ht ↦ Quartic70.support hn ht)).trans
      (add_le_add (main_refined hn he) le_rfl)

end Article169.R71A14

#print axioms Article169.R71A14.mass_lower
#print axioms Article169.R71A14.moment_refined
#print axioms Article169.R71A14.integrated_refined
#print axioms Article169.R71A14.main_refined
#print axioms Article169.R71A14.bound_refined
