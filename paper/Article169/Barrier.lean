import Article169.Width
import Article169.Z03
import Article169.Z05
import Article169.Z06

/-! The product-level restriction in the first Selberg bound makes
its main price alone exceed twice the intended price at small fees. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1700000
open scoped Classical
namespace Article169.Barrier
open Finset Real Width Selberg Z05 Moment
variable {N D : ℕ}

theorem factor_bound (hn : threshold ≤ N) :
    ∏ p ∈ box N, X02.factor p ≤ (122:ℝ)/1000 * log N := by
  have hp := box_spec N
  have hf := X02.factor_prod_nonneg (s:=box N) fun p h => (hp p h).1
  have h := mul_le_mul_of_nonneg_right (correction_lower _ hp) hf
  rw [mul_assoc,← prod_mul_distrib] at h
  have eq : (∏ p ∈ box N, (1 - 1/(p:ℝ)) * X02.factor p) = 1 := by
    apply prod_eq_one
    intro p hh
    have h₁ : 1 < (p:ℝ) := by exact_mod_cast (hp p hh).1.one_lt
    rw [X02.factor,one_div,mul_inv_cancel₀ (sub_pos.mpr (inv_lt_one_of_one_lt₀ h₁)).ne']
  rw [eq,mul_one] at h
  linarith only [h,box_mass hn,Sector.at_tower hn]

theorem G_bound (hn : threshold ≤ N) (he : Even N) (hd : 1 ≤ D)
    (hu : (D:ℝ) ≤ (N:ℝ) ^ (3/25:ℝ)) (r : ℕ) :
    CN N * G N r D ≤ 3/100 * (log N)^2 := by
  have hc : ∀ p : ℕ, p.Prime → 2 < p → p ≤ D → p ∈ box N := by
    intro p hp h2 hle
    exact mem_union_left _ (mem_erase.mpr ⟨by omega,
      Nat.mem_primesLE.mpr ⟨hle.trans (Nat.le_floor hu),hp⟩⟩)
  have h₁ := Z06.G_le he hd (box_spec N) hc r
  have h₂ := Z09.cancel N (box N) (box_spec N) (fun _ hp => mem_union_right _ hp)
  have h₃ := pow_le_pow_left₀ (X02.factor_prod_nonneg (s:=box N)
    (fun p hp => (box_spec N p hp).1)) (factor_bound hn) 2
  have hcn : 0 ≤ CN N := by linarith only [Sector.cn N]
  linarith only [mul_le_mul_of_nonneg_left h₁ hcn,h₂,h₃,sq_nonneg (log N)]

theorem reciprocal (hn : threshold ≤ N) :
    (159:ℝ)/1000 ≤ ∑ r ∈ strip N, 1/(r:ℝ) := by
  apply strip_mass hn
  have ht := (Z15.two_le_bot hn).trans (Z15.bot_le_top hn)
  linarith only [Z03.first_lower ht]

theorem price_floor (hn : threshold ≤ N) (he : Even N) (hd : 1 ≤ D)
    (hu : (D:ℝ) ≤ (N:ℝ) ^ (3/25:ℝ)) :
    (477:ℝ)/100 * H N ≤ price N D :=
  price_lower hn he hd (G_bound hn he hd hu) (reciprocal hn)

theorem double_target (hn : threshold ≤ N) (he : Even N) (hd : 1 ≤ D)
    (hu : (D:ℝ) ≤ (N:ℝ) ^ (3/25:ℝ)) {e : ℝ} (he' : e ≤ 1/25000) :
    2 * ((Pricing.adjusted * log (500000/349999) + e) * H N) < price N D := by
  have h := P13.hpos (above hn)
  linarith only [price_floor hn he hd hu,mul_lt_mul_of_pos_right (benchmark he') h,h]

/-- This rules out the sufficient premise in Selberg.upper_of_price
for these levels and fees. It says nothing adverse about Pricing.Upper. -/
theorem no_price (hn : threshold ≤ N) (he : Even N) (hd : 1 ≤ D)
    (hu : (D:ℝ) ≤ (N:ℝ) ^ (3/25:ℝ)) {e : ℝ} (he' : e ≤ 1/25000) :
    ¬ price N D + 2 * (H N / 10^100) ≤
      (Pricing.adjusted * log (500000/349999) + e) * H N := by
  have h := P13.hpos (above hn)
  linarith only [price_floor hn he hd hu,mul_lt_mul_of_pos_right (benchmark he') h,h]

end Article169.Barrier
