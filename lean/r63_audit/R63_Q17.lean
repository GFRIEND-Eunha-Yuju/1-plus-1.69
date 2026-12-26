import Article169

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 100000
namespace Article169.R63Q17

/-- The all-even conclusion encoded by Article169.AllEven.lean. -/
def AllEvenOutput : Prop :=
  ∀ N : ℕ, Even N → 4 ≤ N →
    ∃ p r q : ℕ, p.Prime ∧ (r = 1 ∨ r.Prime) ∧ q.Prime ∧
      N = p + r*q ∧ r^2500 ≤ q^2499

/-- The target conclusion at the explicit 1+1.699998 exponent. -/
def StrictOutput : Prop :=
  ∀ N : ℕ, Even N → Article169.threshold ≤ N →
    ∃ p r q : ℕ, p.Prime ∧ (r = 1 ∨ r.Prime) ∧ q.Prime ∧
      N = p + r*q ∧ r^500000 ≤ q^349999

/-- Exactly the four arguments accepted by `Article169.all_even_exponent`. -/
def AllEvenInputs : Prop :=
  Article169.PublishedFinite ∧ Article169.CellEstimates ∧
    Article169.BridgeEstimates ∧ Article169.TailEstimates

/-- The source-level candidate is a valid conditional producer. -/
theorem all_even_from_inputs (h : AllEvenInputs) : AllEvenOutput := by
  rcases h with ⟨hf, hc, hb, ht⟩
  intro N he hn
  exact Article169.all_even_exponent hf hc hb ht N he hn

/-- The strict witness bound implies the all-even witness bound at the same N. -/
theorem strict_witness_implies_all_even_witness {r q : ℕ}
    (hq : q.Prime) (hpow : r^500000 ≤ q^349999) :
    r^2500 ≤ q^2499 := by
  apply Article169.P17.pinAll.mp
  apply le_trans (Article169.P17.pin170.mpr hpow)
  exact Real.rpow_le_rpow_of_exponent_le
    (by exact_mod_cast hq.one_le)
    (by norm_num [Article169.b170, Article169.bAll])

/-- A strict representation can be converted to an all-even representation locally. -/
theorem strict_output_implies_all_even_at_same_N {N : ℕ}
    (h : ∃ p r q : ℕ, p.Prime ∧ (r = 1 ∨ r.Prime) ∧ q.Prime ∧
      N = p + r*q ∧ r^500000 ≤ q^349999) :
    ∃ p r q : ℕ, p.Prime ∧ (r = 1 ∨ r.Prime) ∧ q.Prime ∧
      N = p + r*q ∧ r^2500 ≤ q^2499 := by
  rcases h with ⟨p, r, q, hp, hr, hq, hs, hpow⟩
  exact ⟨p, r, q, hp, hr, hq, hs, strict_witness_implies_all_even_witness hq hpow⟩

/-- The two exponents are different, with the 1.699998 condition stricter. -/
theorem exponent_order : Article169.b170 < Article169.bAll := by
  norm_num [Article169.b170, Article169.bAll]

/-- There is no generic conversion in the reverse direction. This is a
witness-level obstruction, so it prevents silently replacing the strict target
by the all-even exponent inequality. -/
theorem weak_power_does_not_imply_strict_power :
    ¬ (∀ r q : ℕ, r^2500 ≤ q^2499 → r^500000 ≤ q^349999) := by
  intro h
  have hweak : (5 : ℕ)^2500 ≤ 7^2499 := by
    have hblock : (5 : ℕ)^6 ≤ 7^5 := by norm_num
    have hblocks : ((5 : ℕ)^6)^416 ≤ (7^5)^416 :=
      Nat.pow_le_pow_left hblock 416
    have hrem : (5 : ℕ)^4 ≤ 7^419 := by
      calc
        (5 : ℕ)^4 ≤ 7^4 := by norm_num
        _ ≤ 7^419 := Nat.pow_le_pow_right (by norm_num) (by norm_num)
    calc
      (5 : ℕ)^2500 = ((5 : ℕ)^6)^416 * 5^4 := by
        rw [← pow_mul, ← pow_add]
      _ ≤ (7^5)^416 * 7^419 := Nat.mul_le_mul hblocks hrem
      _ = 7^2499 := by
        rw [← pow_mul, ← pow_add]
  have hstrict : (5 : ℕ)^500000 ≤ 7^349999 := h 5 7 hweak
  have hsmall : (7 : ℕ)^5 < 5^7 := by norm_num
  have hpow : (7 : ℕ)^357140 < 5^499996 := by
    calc
      (7 : ℕ)^357140 = 7^(5*71428) := by norm_num
      _ = (7^5)^71428 := by rw [pow_mul]
      _ < (5^7)^71428 := Nat.pow_lt_pow_left hsmall (by norm_num)
      _ = 5^(7*71428) := by rw [pow_mul]
      _ = 5^499996 := by norm_num
  have h7 : (7 : ℕ)^349999 ≤ 7^357140 :=
    Nat.pow_le_pow_right (by norm_num) (by norm_num)
  have h5 : (5 : ℕ)^499996 < 5^500000 :=
    Nat.pow_lt_pow_right (by norm_num) (by norm_num)
  have hcontra : (5 : ℕ)^499996 < 7^349999 := lt_of_lt_of_le h5 hstrict
  exact (not_lt_of_ge (le_trans h7 (le_of_lt hpow))) hcontra

#print axioms Article169.all_even_exponent
#print axioms all_even_from_inputs
#print axioms strict_witness_implies_all_even_witness
#print axioms weak_power_does_not_imply_strict_power

end Article169.R63Q17
