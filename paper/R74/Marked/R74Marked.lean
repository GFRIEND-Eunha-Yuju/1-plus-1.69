import R71A14

/-! A reciprocal majorant on finite prime sets. Successive marks are distinct. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 8500000
open scoped Classical
namespace Article169.R74Marked
open Finset Sift Charge55
local notation "z" => (0.079899 : ℝ)
local notation "w" => ((0.105 : ℝ) - ordinary)

def den (k : ℕ) : ℝ := z + k * w

theorem den_pos (k : ℕ) : 0 < den k := by
  have hw : 0 ≤ w := by norm_num [ordinary]
  unfold den
  positivity

def cover (g : ℕ → ℝ) : ℕ → Finset ℕ → ℝ
  | 0, _ => 1 / den 0
  | k+1, t => (1 + ∑ p ∈ t, g p * cover g k (t.erase p)) / den (k+1)

variable {g : ℕ → ℝ} {S t : Finset ℕ}

theorem cover_nonneg (hg : ∀ p ∈ S, 0 ≤ g p) (k : ℕ) (ht : t ⊆ S) :
    0 ≤ cover g k t := by
  induction k generalizing t with
  | zero => exact div_nonneg zero_le_one (den_pos 0).le
  | succ k ih =>
    rw [cover]
    exact div_nonneg (add_nonneg zero_le_one (sum_nonneg fun p hp ↦
      mul_nonneg (hg p (ht hp)) (ih ((erase_subset p t).trans ht)))) (den_pos _).le

/-- Deleting one mark can reduce the denominator by at most the band width. -/
theorem reciprocal (hg : ∀ p ∈ S, 0 ≤ g p) (hu : ∀ p ∈ S, g p ≤ w)
    (k : ℕ) (ht : t ⊆ S) (hc : t.card = k) :
    1 ≤ (den k - ∑ p ∈ t, g p) * cover g k t := by
  induction k generalizing t with
  | zero =>
    rw [card_eq_zero.mp hc, sum_empty, sub_zero, cover, mul_one_div,
      div_self (den_pos 0).ne']
  | succ k ih =>
    let D := den (k+1) - ∑ p ∈ t, g p
    have each (p : ℕ) (hp : p ∈ t) :
        g p ≤ D * (g p * cover g k (t.erase p)) := by
      have sub := (erase_subset p t).trans ht
      have hcard : (t.erase p).card = k := by rw [card_erase_of_mem hp, hc]; rfl
      have hd : den k - ∑ q ∈ t.erase p, g q ≤ D := by
        have he := add_sum_erase t g hp
        have ed : den (k+1) = den k + w := by unfold den; push_cast; ring
        unfold D
        linarith only [he, ed, hu p (ht hp)]
      have hh := (ih sub hcard).trans
        (mul_le_mul_of_nonneg_right hd (cover_nonneg hg k sub))
      simpa only [mul_one, mul_left_comm (g p) D] using
        (mul_le_mul_of_nonneg_left hh (hg p (ht hp)))
    have a := sum_le_sum each
    rw [← mul_sum] at a
    rw [cover, ← mul_div_assoc, le_div_iff₀ (den_pos _)]
    unfold D at a
    linarith only [a]

/-- Mark one prime, then bound the unmarked sum on all k-subsets. -/
theorem mark (hs : ∀ p ∈ S, p.Prime) (hg : ∀ p ∈ S, 0 ≤ g p)
    (k : ℕ) (F : Finset ℕ → ℝ) (hF : ∀ u ∈ S.powersetCard k, 0 ≤ F u) :
    (∑ t ∈ S.powersetCard (k+1), (∑ p ∈ t, g p * F (t.erase p)) *
      (1 / ((modulus t).totient : ℝ))) ≤
    (∑ p ∈ S, g p * Z13.a p) * ∑ u ∈ S.powersetCard k, F u *
      (1 / ((modulus u).totient : ℝ)) := by
  let wt (u : Finset ℕ) : ℝ := 1 / ((modulus u).totient : ℝ)
  have e (t : Finset ℕ) (ht : t ∈ S.powersetCard (k+1)) :
      (∑ p ∈ t, g p * F (t.erase p)) * wt t =
      ∑ p ∈ S, if p ∈ t then g p * F (t.erase p) * wt t else 0 := by
    rw [sum_mul, ← sum_filter]
    have he : S.filter (fun p ↦ p ∈ t) = t := by
      ext p
      exact mem_filter.trans ⟨fun hp ↦ hp.2, fun hp ↦ ⟨(mem_powersetCard.mp ht).1 hp,hp⟩⟩
    rw [he]
  rw [sum_congr rfl e, sum_comm, sum_mul]
  refine sum_le_sum fun p hp ↦ ?_
  rw [← sum_filter]
  have hsub : (S.erase p).powersetCard k ⊆ S.powersetCard k :=
    fun u hu ↦ mem_powersetCard.mpr
      ⟨(mem_powersetCard.mp hu).1.trans (erase_subset p S), (mem_powersetCard.mp hu).2⟩
  have ha : 0 ≤ Z13.a p := div_nonneg zero_le_one
    (sub_nonneg.mpr (by exact_mod_cast (hs p hp).one_le))
  have ler : (∑ u ∈ (S.erase p).powersetCard k, F u * wt u) ≤
      ∑ u ∈ S.powersetCard k, F u * wt u :=
    sum_le_sum_of_subset_of_nonneg hsub fun u hu _ ↦
      mul_nonneg (hF u hu) (by unfold wt; positivity)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ler (mul_nonneg (hg p hp) ha))
  rw [mul_sum]
  apply le_of_eq
  symm
  have out (u : Finset ℕ) (hu : u ∈ (S.erase p).powersetCard k) : p ∉ u :=
    fun h ↦ notMem_erase _ _ ((mem_powersetCard.mp hu).1 h)
  refine sum_bij (fun u _ ↦ insert p u) ?_ ?_ ?_ ?_
  · intro u hu
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨insert_subset hp ((mem_powersetCard.mp (hsub hu)).1),
      by rw [card_insert_of_notMem (out u hu), (mem_powersetCard.mp hu).2]⟩, mem_insert_self _ _⟩
  · intro u hu v hv h
    simpa only [erase_insert (out u hu), erase_insert (out v hv)] using
      congrArg (fun a : Finset ℕ ↦ a.erase p) h
  · intro u hu
    obtain ⟨hu, hpu⟩ := mem_filter.mp hu
    obtain ⟨hu, hcu⟩ := mem_powersetCard.mp hu
    exact ⟨u.erase p, mem_powersetCard.mpr ⟨erase_subset_erase _ hu,
      by rw [card_erase_of_mem hpu, hcu]; rfl⟩, insert_erase hpu⟩
  · intro u hu
    have hc : p.Coprime (modulus u) := by
      refine Nat.coprime_prod_right_iff.mpr fun q hq ↦ ?_
      exact (Nat.coprime_primes (hs p hp) (hs q ((mem_powersetCard.mp (hsub hu)).1 hq))).mpr
        (fun e ↦ out u hu (e.symm ▸ hq))
    unfold wt Z13.a
    rw [erase_insert (out u hu), show modulus (insert p u) = p * modulus u from prod_insert (out u hu),
      Nat.totient_mul hc, Nat.cast_mul, Nat.totient_prime (hs p hp),
      Nat.cast_sub (hs p hp).one_le, Nat.cast_one]
    simp only [one_div, mul_inv]
    ring
end Article169.R74Marked
