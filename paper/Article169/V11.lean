import Article169.Stops

/-! Transfer the absolute error on retained prime sets to a sum over ordinary moduli. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace Article169.V11
open Finset Sift Joint

variable {N D : ℕ} {T : Finset (Finset ℕ)}

/-- Each squarefree product determines the prime set, including the empty set at one. -/
theorem modulus_injOn (hp : ∀ t ∈ T, ∀ p ∈ t, Nat.Prime p) :
    Set.InjOn modulus (↑T : Set (Finset ℕ)) := by
  have recover (t : Finset ℕ) (ht : t ∈ T) : (modulus t).primeFactors = t :=
    Nat.primeFactors_prod (hp t ht)
  intro s hs t ht h
  exact (recover s hs).symm.trans ((congrArg Nat.primeFactors h).trans (recover t ht))

/-- The comparison set may impose further support conditions on the moduli. -/
theorem retained_l1_le_on {A : Finset ℕ} (N : ℕ) (w : ℕ → ℝ) (M : ℝ)
    (hp : ∀ t ∈ T, ∀ p ∈ t, Nat.Prime p) (hs : ∀ t ∈ T, modulus t ∈ A) :
    (∑ t ∈ T, U10.cost N w M t) ≤ ∑ d ∈ A, |U12.discrepancy N w M d| := by
  have sub : T.image modulus ⊆ A := by
    intro d hd
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hd
    exact hs t ht
  calc
    _ = ∑ d ∈ T.image modulus, |U12.discrepancy N w M d| := by
      rw [sum_image (modulus_injOn hp)]
      rfl
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => abs_nonneg _

/-- The distribution sum includes all positive coprime moduli through the level. -/
def l1 (N D : ℕ) (w : ℕ → ℝ) (M : ℝ) : ℝ :=
  ∑ d ∈ Icc 1 D with N.Coprime d, |ap N w d - M / (Nat.totient d : ℝ)|

theorem retained_l1_le (w : ℕ → ℝ) (M : ℝ)
    (hp : ∀ t ∈ T, ∀ p ∈ t, Nat.Prime p)
    (hc : ∀ t ∈ T, N.Coprime (modulus t)) (hd : ∀ t ∈ T, modulus t ≤ D) :
    (∑ t ∈ T, U10.cost N w M t) ≤ l1 N D w M := by
  unfold l1
  refine retained_l1_le_on N w M hp fun t ht => ?_
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Moment.mp (hp t ht), hd t ht⟩, hc t ht⟩

/-- Sieve support supplies both primality and coprimality. -/
theorem retained_l1_le_of_small {c : ℝ} (w : ℕ → ℝ) (M : ℝ)
    (hs : ∀ t ∈ T, t ⊆ small N c) (hd : ∀ t ∈ T, modulus t ≤ D) :
    (∑ t ∈ T, |ap N w (modulus t) - M / (Nat.totient (modulus t) : ℝ)|) ≤ l1 N D w M :=
  retained_l1_le w M (fun t ht p h => is_prime N c p (hs t ht h))
    (fun t ht => Sift.coprime (mem_powerset.mpr (hs t ht))) hd

def restrictedValue (N : ℕ) (T : Finset (Finset ℕ)) (w : ℕ → ℝ) : ℝ :=
  ∑ t ∈ T, (-1 : ℝ) ^ t.card * ap N w (modulus t)

def density (T : Finset (Finset ℕ)) : ℝ :=
  ∑ t ∈ T, (-1 : ℝ) ^ t.card / (Nat.totient (modulus t) : ℝ)

/-- Alternating signs cost at most one absolute error per retained term. -/
theorem restricted_error_le_cost (N : ℕ) (T : Finset (Finset ℕ)) (w : ℕ → ℝ) (M : ℝ) :
    |restrictedValue N T w - M * density T| ≤ ∑ t ∈ T, U10.cost N w M t := by
  unfold restrictedValue density
  rw [mul_sum, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun t _ => ?_)
  rw [← mul_div_assoc, mul_comm M, mul_div_assoc, ← mul_sub, abs_mul]
  simp only [abs_pow, abs_neg, abs_one, one_pow, one_mul, U10.cost]

theorem restricted_error_le {c : ℝ} (w : ℕ → ℝ) (M : ℝ)
    (hs : ∀ t ∈ T, t ⊆ small N c) (hd : ∀ t ∈ T, modulus t ≤ D) :
    |restrictedValue N T w - M * density T| ≤ l1 N D w M :=
  (restricted_error_le_cost N T w M).trans (retained_l1_le_of_small w M hs hd)

/-- Any subfamily of a stopped sieve, with a level required only on that subfamily. -/
theorem stops_restricted_error_le {b : ℕ} {a : ℕ → ℕ} (w : ℕ → ℝ) (M : ℝ)
    (hs : T ⊆ Stops.terms N b a) (hd : ∀ t ∈ T, modulus t ≤ D) :
    |restrictedValue N T w - M * density T| ≤ l1 N D w M := by
  refine restricted_error_le (c := ordinary) w M (fun t ht => ?_) hd
  have h := U08.support b (fun k m => a k ≤ m)
    (qs := (small N ordinary).toList) (a := ∅) (hs ht)
  simpa using h.2

theorem stops_value_error_le {b : ℕ} {a : ℕ → ℕ} (w : ℕ → ℝ) (M : ℝ)
    (hd : ∀ t ∈ Stops.terms N b a, modulus t ≤ D) :
    |Stops.value N b a w - M * density (Stops.terms N b a)| ≤ l1 N D w M :=
  stops_restricted_error_le w M (Subset.refl _) hd

/-- Independent levels and masses for the positive and negative parts. -/
theorem stops_bound_lower {a b : ℕ → ℕ} {D₁ D₂ : ℕ} (M₁ M₂ : ℝ)
    (ha : ∀ t ∈ Stops.terms N 1 a, modulus t ≤ D₁)
    (hb : ∀ t ∈ Stops.terms N 0 b, modulus t ≤ D₂) :
    M₁ * density (Stops.terms N 1 a) - M₂ * density (Stops.terms N 0 b) -
      (l1 N D₁ (fun p => max (combined N p) 0) M₁ +
       l1 N D₂ (fun p => max (-(combined N p)) 0) M₂) ≤ Stops.bound N a b := by
  have h₁ := (abs_le.mp (stops_value_error_le (fun p => max (combined N p) 0) M₁ ha)).1
  have h₂ := (abs_le.mp (stops_value_error_le (fun p => max (-(combined N p)) 0) M₂ hb)).2
  unfold Stops.bound
  linarith only [h₁, h₂]

theorem pooled_of_l1 {a b : ℕ → ℕ} {D₁ D₂ : ℕ} {er M₁ M₂ : ℝ}
    (ha : ∀ t ∈ Stops.terms N 1 a, modulus t ≤ D₁)
    (hb : ∀ t ∈ Stops.terms N 0 b, modulus t ≤ D₂)
    (h : (R - 18 * er) * H N +
      (l1 N D₁ (fun p => max (combined N p) 0) M₁ +
       l1 N D₂ (fun p => max (-(combined N p)) 0) M₂) ≤
      M₁ * density (Stops.terms N 1 a) - M₂ * density (Stops.terms N 0 b)) :
    Joint.Pooled N er :=
  Stops.pooled ((le_sub_iff_add_le.mpr h).trans (stops_bound_lower M₁ M₂ ha hb))

end Article169.V11
