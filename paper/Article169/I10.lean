import Article169.Separated

/-! One-residue mass on the full family and comparison of normalized retained masses. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace Article169.I10
open Separated Finset Y05 Sift

variable {N D p : ℕ} {s : Finset ℕ}

/-- The single reduced residue has zero rate at primes dividing N. -/
def rate (N p : ℕ) : ℝ := if p ∣ N then 0 else Z13.a p

theorem rate_le (N : ℕ) (hp : p.Prime) :
    0 ≤ rate N p ∧ rate N p ≤ Y15.a N p := by
  have ht : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hd : 0 < (p : ℝ) - 1 := by linarith
  have hp' : (0 : ℝ) < p := by linarith
  unfold rate Z13.a Y15.a
  split
  · exact ⟨le_rfl, by positivity⟩
  · exact ⟨by positivity, (div_le_div_iff₀ hd hp').mpr (by linarith)⟩

theorem rate_eq (N : ℕ) (hp : p.Prime) :
    rate N p = ((p : ℝ) * Y15.a N p - 1) / ((p : ℝ) - 1) := by
  have h : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  unfold rate Z13.a Y15.a
  rw [mul_div_cancel₀ _ h]
  split <;> norm_num

theorem rho_eq (N : ℕ) (hs : ∀ p ∈ s, p.Prime) :
    rho (rate N) s = if (modulus s).Coprime N then 1 / ((modulus s).totient : ℝ) else 0 := by
  split
  · rename_i h
    rw [← Z13.rho_eq hs]
    refine prod_congr rfl fun p hp => ite_eq_right ?_
    exact (hs p hp).coprime_iff_not_dvd.mp (Nat.coprime_prod_left_iff.mp h p hp)
  · rename_i h
    unfold modulus at h
    rw [Nat.coprime_prod_left_iff] at h
    push Not at h
    obtain ⟨p, hp, hc⟩ := h
    exact prod_eq_zero hp (ite_eq_left (not_not.mp (mt (hs p hp).coprime_iff_not_dvd.mpr hc)))

theorem density_eq (N : ℕ) (hs : ∀ p ∈ s, p.Prime) :
    Separated.density N (modulus s) = Weighted.x N * rho (rate N) s := by
  rw [Separated.density, rho_eq N hs, mul_ite, mul_one_div, mul_zero]

theorem g_eq (hs : s ∈ Y15.family (Cut.low N) D) :
    g (rate N) s = if s ⊆ G19.early N then g Z13.a s else 0 := by
  split
  · rename_i h
    refine prod_congr rfl fun p hp => ?_
    rw [rate, ite_eq_right (mem_filter.mp (h hp)).2]
  · rename_i h
    obtain ⟨p, hp, ho⟩ := Finset.not_subset.mp h
    have hd : p ∣ N := by
      by_contra hn
      exact ho (mem_filter.mpr ⟨Y15.allowed hs hp, hn⟩)
    exact prod_eq_zero hp (by simp [rate, hd])

/-- For even N the only zeros of the one-residue weights come from divisors of N. -/
theorem support_eq_filter (he : Even N) (D : ℕ) :
    G19.support N D = (Y15.family (Cut.low N) D).filter (fun s => g (rate N) s ≠ 0) := by
  refine filter_congr fun s hs => ?_
  rw [g_eq hs]
  by_cases h : s ⊆ G19.early N
  · rw [ite_eq_left h]
    exact iff_of_true h (g_pos (fun p hp => by
      have hlt : (2 : ℝ) < p := by
        exact_mod_cast (Y15.all_prime hs hp).two_le.lt_of_ne
          (fun e => (mem_filter.mp (h hp)).2 (e ▸ even_iff_two_dvd.mp he))
      unfold Z13.a
      have hd : (1 : ℝ) < p - 1 := by linarith
      exact ⟨div_pos zero_lt_one (zero_lt_one.trans hd),
        (div_lt_one (zero_lt_one.trans hd)).mpr hd⟩)).ne'
  · simp [h]

/-- Extension by zero preserves all weighted sums, including the cardinality moment. -/
theorem sum_eq (N D : ℕ) (f : Weights) :
    (∑ s ∈ G19.support N D, f s * g Z13.a s) =
      ∑ s ∈ Y15.family (Cut.low N) D, f s * g (rate N) s := by
  rw [G19.support, sum_filter]
  exact sum_congr rfl fun _ hs => by rw [g_eq hs, mul_ite, mul_zero]

theorem G_eq (N D : ℕ) :
    Z13.G (G19.support N D) = Z13.mass (rate N) (Y15.family (Cut.low N) D) := by
  simpa only [Z13.G, Z13.mass, one_mul] using sum_eq N D (fun _ => 1)


/-- Expected value of f under independent local rates. -/
private def mean (P : Finset ℕ) (a : ℕ → ℝ) (f : Weights) :=
  (∏ p ∈ P, (1 - a p)) * ∑ s ∈ P.powerset, g a s * f s

private theorem mean_insert {P : Finset ℕ} {a : ℕ → ℝ} (hp : p ∉ P) (ha : a p < 1)
    (f : Weights) :
    mean (insert p P) a f = (1 - a p) * mean P a f +
      a p * mean P a (fun s => f (insert p s)) := by
  have h (s : Finset ℕ) (hs : s ∈ P.powerset) :
      g a (insert p s) * f (insert p s) =
        a p / (1 - a p) * (g a s * f (insert p s)) := by
    have hps := notMem_mono (mem_powerset.mp hs) hp
    rw [g, prod_insert hps, g, mul_assoc]
  unfold mean
  rw [prod_insert hp, sum_powerset_insert hp, sum_congr rfl h, ← mul_sum]
  have hh := (sub_pos.mpr ha).ne'
  field_simp

/-- Decreasing events gain probability when the local rates decrease. -/
private theorem mean_mono (P : Finset ℕ) (a b : ℕ → ℝ)
    (h : ∀ p ∈ P, 0 ≤ a p ∧ a p ≤ b p ∧ b p < 1) (f : Weights)
    (hf : ∀ s ⊆ P, ∀ t ⊆ s, f s ≤ f t) :
    mean P b f ≤ mean P a f := by
  induction P using Finset.induction_on generalizing f with
  | empty => simp [mean, g]
  | @insert p P hp ih =>
    have ht : ∀ q ∈ P, 0 ≤ a q ∧ a q ≤ b q ∧ b q < 1 :=
      fun q hq => h q (mem_insert_of_mem hq)
    obtain ⟨ha, hab, hb⟩ := h p (mem_insert_self _ _)
    have h₁ := ih ht f (fun s hs => hf s (hs.trans (subset_insert _ _)))
    have h₂ := ih ht (fun s => f (insert p s)) (fun s hs t hts =>
      hf _ (insert_subset_insert p hs) _ (insert_subset_insert p hts))
    have h₃ : mean P a (fun s => f (insert p s)) ≤ mean P a f := by
      have hpos (q : ℕ) (hq : q ∈ P) : 0 ≤ 1 - a q :=
        sub_nonneg.mpr ((ht q hq).2.1.trans (ht q hq).2.2.le)
      refine mul_le_mul_of_nonneg_left (sum_le_sum ?_) (prod_nonneg hpos)
      intro s hs
      have sub := mem_powerset.mp hs
      exact mul_le_mul_of_nonneg_left (hf _ (insert_subset_insert p sub) _ (subset_insert _ _))
        (prod_nonneg fun q hq => div_nonneg (ht q (sub hq)).1 (hpos q (sub hq)))
    rw [mean_insert hp hb, mean_insert hp (hab.trans_lt hb)]
    refine le_trans (add_le_add (mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr hb.le))
      (mul_le_mul_of_nonneg_left h₂ (ha.trans hab))) ?_
    linarith only [mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr h₃)]

private theorem mean_cut (z D : ℕ) (a : ℕ → ℝ) :
    mean (primes z) a (fun s => if modulus s ≤ D then 1 else 0) =
      (∏ p ∈ primes z, (1 - a p)) * Z13.mass a (Y15.family z D) := by
  simp only [mean, Z13.mass, Y15.family, sum_filter, mul_ite, mul_one, mul_zero]

/-- Normalized retained mass for one residue dominates that for the two linear forms. -/
theorem retained_ge (he : Even N) (D : ℕ) :
    Selberg.G N (Cut.low N) D / K13.A N (Cut.low N) ≤
      Q11.density (G19.early N) * Z13.G (G19.support N D) := by
  have h (p : ℕ) (hp : p ∈ primes (Cut.low N)) :
      0 ≤ rate N p ∧ rate N p ≤ Y15.a N p ∧ Y15.a N p < 1 :=
    let h' := rate_le N (mem_filter.mp hp).2
    ⟨h'.1, h'.2, (Y15.a_mem_Ioo he (mem_filter.mp hp).2).2⟩
  have hmono := mean_mono _ _ _ h (fun s => if modulus s ≤ D then 1 else 0) (by
    intro s hs t ht
    by_cases hd : modulus s ≤ D
    · have hd' := (Y15.mem_family.mp (Y15.downward _ _ s
        (Y15.mem_family.mpr ⟨hs, hd⟩) t ht)).2
      simp only [hd, hd', ite_true, le_refl]
    · rw [ite_eq_right hd]
      split <;> norm_num)
  have e : Q11.density (G19.early N) = ∏ p ∈ primes (Cut.low N), (1 - rate N p) := by
    rw [Q11.density, G19.early, F11.eligible, prod_filter]
    refine prod_congr rfl fun p _ => ?_
    by_cases hd : p ∣ N <;> simp [hd, rate, Z13.a]
  rw [mean_cut, mean_cut] at hmono
  rw [e, G_eq, K13.A, prod_inv_distrib, div_inv_eq_mul, mul_comm]
  exact hmono

/-- Transfer a retained fraction directly from the existing concentration bound. -/
theorem of_retained (he : Even N) {r : ℝ}
    (hr : K13.A N (Cut.low N) * r ≤ Selberg.G N (Cut.low N) D) :
    r ≤ Q11.density (G19.early N) * Z13.G (G19.support N D) := by
  have ha : 0 < K13.A N (Cut.low N) := prod_pos fun p hp =>
    inv_pos.mpr (sub_pos.mpr (Y15.a_mem_Ioo he (mem_filter.mp hp).2).2)
  exact ((le_div_iff₀' ha).mpr hr).trans (retained_ge he D)


/-- On eligible primes the two-residue odds are twice the one-residue odds. -/
theorem g_on_support (he : Even N) (hs : s ∈ G19.support N D) :
    g (Y15.a N) s = 2 ^ s.card * g Z13.a s := by
  rw [g, g, ← prod_const, ← prod_mul_distrib]
  refine prod_congr rfl fun p hp => ?_
  obtain ⟨h, hd⟩ := mem_filter.mp ((mem_filter.mp hs).2 hp)
  have h₂ : (2 : ℝ) < p := by
    exact_mod_cast (mem_filter.mp h).2.two_le.lt_of_ne
      (fun e => hd (e ▸ even_iff_two_dvd.mp he))
  have h0 : 0 < (p : ℝ) := by linarith
  have h1 : 0 < (p : ℝ) - 1 := by linarith
  rw [Y15.a, ite_eq_right hd, Z13.a,
    show 1 - 2 / (p : ℝ) = (p - 2) / (p : ℝ) by field_simp,
    show 1 - 1 / ((p : ℝ) - 1) = (p - 2) / ((p : ℝ) - 1) by field_simp; ring,
    div_div_div_cancel_right₀ h0.ne', div_div_div_cancel_right₀ h1.ne', mul_one_div]

/-- Exact conversion using the weights of the two-form denominator. -/
theorem G_eq_reweighted (he : Even N) (D : ℕ) :
    Z13.G (G19.support N D) =
      ∑ s ∈ Y15.family (Cut.low N) D, if (modulus s).Coprime N then
        g (Y15.a N) s / 2 ^ s.card else 0 := by
  rw [← sum_filter]
  have h : (Y15.family (Cut.low N) D).filter (fun s => (modulus s).Coprime N) =
      G19.support N D := by
    refine filter_congr fun t ht => ?_
    rw [modulus, Nat.coprime_prod_left_iff]
    exact ⟨fun hc p hp => mem_filter.mpr ⟨Y15.allowed ht hp,
        (Y15.all_prime ht hp).coprime_iff_not_dvd.mp (hc p hp)⟩,
      fun hu p hp => (Y15.all_prime ht hp).coprime_iff_not_dvd.mpr
        (mem_filter.mp (hu hp)).2⟩
  rw [h]
  refine sum_congr rfl fun t ht => ?_
  rw [g_on_support he ht, mul_div_cancel_left₀ _ (by positivity)]

/-- Both moments in the deficit use the same extension by zero. -/
theorem deficit_eq (N D : ℕ) :
    deficit N D = (∑ p ∈ primes (Cut.low N), rate N p) -
      (∑ s ∈ Y15.family (Cut.low N) D, (s.card : ℝ) * g (rate N) s) /
        Z13.mass (rate N) (Y15.family (Cut.low N) D) := by
  rw [deficit, G_eq, sum_eq N D (fun s => (s.card : ℝ)), G19.early, F11.eligible, sum_filter]
  simp only [rate, ite_not]

private theorem two_mem (hn : threshold ≤ N) (hd : 2 ≤ D) :
    {2} ∈ Y15.family (Cut.low N) D := by
  have hz : 3 ≤ Cut.low N := R51.three_le_z hn (by norm_num [Sift.ordinary])
  exact Y15.mem_family.mpr ⟨singleton_subset_iff.mpr
    (mem_filter.mpr ⟨mem_range.mpr hz, Nat.prime_two⟩), by simpa [modulus] using hd⟩

/-- The singleton 2 has positive two-form weight and is missing from the support. -/
theorem support_ne_filter (hn : threshold ≤ N) (he : Even N) (hd : 2 ≤ D) :
    G19.support N D ≠ (Y15.family (Cut.low N) D).filter (fun s => g (Y15.a N) s ≠ 0) := by
  have ht := two_mem hn hd
  have hg := g_pos (Y15.a_bounds he _ _ _ ht)
  intro h
  have hm : {2} ∈ G19.support N D := h.symm ▸ mem_filter.mpr ⟨ht, hg.ne'⟩
  exact (mem_filter.mp ((mem_filter.mp hm).2 (mem_singleton_self 2))).2
    (even_iff_two_dvd.mp he)

/-- The unnormalized denominators differ strictly as soon as 2 is available. -/
theorem G_lt_selberg (hn : threshold ≤ N) (he : Even N) (hd : 2 ≤ D) :
    Z13.G (G19.support N D) < Selberg.G N (Cut.low N) D := by
  rw [G_eq_reweighted he]
  apply sum_lt_sum
  · intro t ht
    have hg := g_pos (Y15.a_bounds he _ _ _ ht)
    split
    · exact div_le_self hg.le (one_le_pow₀ (by norm_num))
    · exact hg.le
  · have ht := two_mem hn hd
    refine ⟨{2}, ht, ?_⟩
    have hc : ¬ (modulus {2}).Coprime N := by
      rw [modulus, prod_singleton, Nat.prime_two.coprime_iff_not_dvd]
      exact not_not.mpr (even_iff_two_dvd.mp he)
    rw [ite_eq_right hc]
    exact g_pos (Y15.a_bounds he _ _ _ ht)

end Article169.I10
