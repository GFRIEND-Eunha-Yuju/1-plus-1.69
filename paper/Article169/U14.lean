import Article169.Basic

/-! Local residue count for the two linear factors in the upper sieve. -/

namespace Article169.U14

variable {ℓ N r : ℕ}

/-- Integer subtraction keeps the criterion valid even when r * n > N. -/
theorem dvd_product_iff (hℓ : ℓ.Prime) (n : ℕ) :
    (ℓ : ℤ) ∣ (n : ℤ) * ((N : ℤ) - (r : ℤ) * n) ↔
      ℓ ∣ n ∨ r * n ≡ N [MOD ℓ] := by
  rw [(Nat.prime_iff_prime_int.mp hℓ).dvd_mul, Int.natCast_dvd_natCast,
    Nat.modEq_iff_dvd, Int.natCast_mul]

/-- Away from N * r, the roots are zero and the nonzero class N / r. -/
theorem card_local_residues (hℓ : ℓ.Prime) (h : ¬ ℓ ∣ N * r) :
    ((Finset.range ℓ).filter fun n => ℓ ∣ n ∨ r * n ≡ N [MOD ℓ]).card = 2 := by
  let _ : Fact ℓ.Prime := ⟨hℓ⟩
  have hN : (N : ZMod ℓ) ≠ 0 := fun e =>
    h (dvd_mul_of_dvd_left ((ZMod.natCast_eq_zero_iff N ℓ).mp e) r)
  have hr : (r : ZMod ℓ) ≠ 0 := fun e =>
    h (dvd_mul_of_dvd_right ((ZMod.natCast_eq_zero_iff r ℓ).mp e) N)
  let a : ZMod ℓ := (N : ZMod ℓ) / r
  have ha : a.val ≠ 0 := a.val_ne_zero.mpr (div_ne_zero hN hr)
  refine Finset.card_eq_two.mpr ⟨0, a.val, ha.symm, ?_⟩
  ext n
  have root : r * n ≡ N [MOD ℓ] ↔ (n : ZMod ℓ) = a := by
    unfold a
    rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_mul, mul_comm, eq_div_iff hr]
  rw [Finset.mem_filter, Finset.mem_range, ← ZMod.natCast_eq_zero_iff, root,
    Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hn, hzero | heq⟩
    · exact Or.inl (by rw [← ZMod.val_natCast_of_lt hn, hzero, ZMod.val_zero])
    · exact Or.inr (by rw [← ZMod.val_natCast_of_lt hn, heq])
  · rintro (rfl | rfl)
    · exact ⟨hℓ.pos, Or.inl (Nat.cast_zero)⟩
    · exact ⟨a.val_lt, Or.inr (ZMod.natCast_zmod_val a)⟩

/-- The same count for divisibility of the integer product. -/
theorem card_product_residues (hℓ : ℓ.Prime) (h : ¬ ℓ ∣ N * r) :
    ((Finset.range ℓ).filter fun n : ℕ =>
      (ℓ : ℤ) ∣ (n : ℤ) * ((N : ℤ) - (r : ℤ) * n)).card = 2 := by
  simp_rw [dvd_product_iff hℓ]
  exact card_local_residues hℓ h

end Article169.U14
