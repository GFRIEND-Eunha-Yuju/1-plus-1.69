import AP85
/-! A signed upper sieve for the actual off-diagonal count.
The sorted factorization argument follows Article169.Q02.exact_pairs. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000
open scoped Classical
namespace Article169.Product85
open Finset Real
variable {N z : ℕ} {a : ℕ → ℝ}

def tiny (N z : ℕ) := (region N).filter fun p => N - p.1*p.2 ≤ z

theorem tiny_le (N z : ℕ) : (tiny N z).card ≤ 2 * (z + 1) := by
  let S := (tiny N z).filter fun p => p.1 ≤ p.2
  let f := fun p : ℕ × ℕ => N - p.1*p.2
  have hsub : S.image f ⊆ range (z+1) := by
    intro n hn
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hn
    exact mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp (mem_filter.mp hp).1).2)
  have hsort : tiny N z ⊆ S ∪ S.image Prod.swap := by
    rintro ⟨r,t⟩ h
    rcases le_total r t with hrt|hrt
    · exact mem_union_left _ (mem_filter.mpr ⟨h,hrt⟩)
    refine mem_union_right _ (mem_image.mpr ⟨(t,r),mem_filter.mpr ⟨?_,hrt⟩,rfl⟩)
    simp only [tiny,region,mem_filter,mem_product] at h ⊢
    rw [Nat.mul_comm t r]
    exact ⟨⟨h.1.1.symm,h.1.2⟩,h.2⟩
  have hc : S.card ≤ z+1 := by
    rw [← card_range (z+1)]
    refine le_trans (le_of_eq (card_image_of_injOn (s := S) (f := f) ?_).symm)
      (card_le_card hsub)
    rintro ⟨r,q⟩ hx ⟨s,t⟩ hy he
    simp only [S,mem_coe,tiny,region,mem_filter,mem_product,OffDiagonal.outer,primes] at hx hy
    obtain ⟨⟨⟨⟨⟨⟨_,hr⟩,_⟩,⟨⟨_,hq⟩,_⟩⟩,hxN⟩,_⟩,hrq⟩ := hx
    obtain ⟨⟨⟨⟨⟨⟨_,hs⟩,_⟩,⟨⟨_,ht⟩,_⟩⟩,hyN⟩,_⟩,hst⟩ := hy
    change N - r * q = N - s * t at he
    have hprod : r * q = s * t := by omega
    have upper {a b c : ℕ} (ha : a.Prime) (hb : b.Prime) (hc : c.Prime)
        (hbc : b ≤ c) (hd : a ∣ b * c) : a ≤ c := by
      rcases ha.dvd_mul.mp hd with h | h
      · exact ((Nat.prime_dvd_prime_iff_eq ha hb).mp h).le.trans hbc
      · exact ((Nat.prime_dvd_prime_iff_eq ha hc).mp h).le
    have hqt : q = t := le_antisymm
      (upper hq hs ht hst (hprod ▸ dvd_mul_left q r : q ∣ s * t))
      (upper ht hr hq hrq (hprod.symm ▸ dvd_mul_left t s : t ∣ r * q))
    subst t
    exact Prod.ext (Nat.eq_of_mul_eq_mul_right hq.pos hprod) rfl
  have hd := (card_le_card hsort).trans (card_union_le S (S.image Prod.swap))
  rw [card_image_of_injective _ Prod.swap_injective] at hd
  omega

def payment (N : ℕ) (a : ℕ → ℝ) (p : ℕ × ℕ) :=
  ∑ q ∈ moduli N, if (N : ZMod q) = ((p.1*p.2:ℕ):ZMod q) then a q else 0

structure Upper (N z : ℕ) (a : ℕ → ℝ) : Prop where
  unit : ∀ q ∈ moduli N, |a q| ≤ 1
  nn : ∀ p ∈ region N, 0 ≤ payment N a p
  prime : ∀ p ∈ survivors N, z < N - p.1*p.2 → 1 ≤ payment N a p

def mainCost (N : ℕ) (a : ℕ → ℝ) :=
  ∑ q ∈ moduli N, a q * model N q

def price (N z : ℕ) (a : ℕ → ℝ) :=
  (z:ℝ) + 1 + (mainCost N a + (N:ℝ)/(10^25 * log N ^ 4)) / 2

theorem weighted (hn : threshold ≤ N) (he : Even N) (ha : ∀ q ∈ moduli N, |a q| ≤ 1) :
    ∑ p ∈ region N, payment N a p ≤ mainCost N a + (N:ℝ)/(10^25 * log N ^ 4) := by
  unfold payment mainCost
  rw [sum_comm]
  refine le_trans ?_ (add_le_add le_rfl (distribution hn he))
  rw [← sum_add_distrib]
  refine sum_le_sum fun q hq => ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  change ((onAP N q).card:ℝ) * a q ≤ _
  have h := mul_le_of_le_one_left (abs_nonneg (((onAP N q).card:ℝ) - model N q)) (ha q hq)
  rw [← abs_mul] at h
  linarith only [(le_abs_self _).trans h]

theorem sieve (hn : threshold ≤ N) (he : Even N) (ha : Upper N z a) :
    (OffDiagonal.count N:ℝ) ≤ price N z a := by
  have h : ((survivors N).card:ℝ) ≤ (tiny N z).card + ∑ p ∈ region N, payment N a p := by
    unfold survivors tiny
    simp only [card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,Nat.cast_zero]
    rw [← sum_add_distrib]
    refine sum_le_sum fun p hp => ?_
    by_cases h : (N - p.1*p.2).Prime
    · by_cases ht : N - p.1*p.2 ≤ z
      · simp [h,ht,ha.nn p hp]
      simpa only [ite_eq_left h,ite_eq_right ht,zero_add] using
        ha.prime p (mem_filter.mpr ⟨hp,h⟩) (not_le.mp ht)
    simp only [ite_eq_right h]
    exact add_nonneg (by split <;> norm_num) (ha.nn p hp)
  have ht : ((tiny N z).card:ℝ) ≤ 2 * ((z:ℝ)+1) := by exact_mod_cast tiny_le N z
  have hd : 2 * (OffDiagonal.count N:ℝ) ≤ (survivors N).card := by exact_mod_cast twice N
  unfold price
  linarith only [h,ht,hd,weighted hn he ha.unit]

#print axioms tiny_le
#print axioms sieve
end Article169.Product85
