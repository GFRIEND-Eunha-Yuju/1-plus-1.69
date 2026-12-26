import Article169.I10

/-! A comparison with the divisor sum on integers coprime to 30.
We reuse the finite decreasing-event calculation of I10 for new local rates. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1900000
open scoped Classical
namespace Article169.Dominance
open Finset Sift Y05 Separated Real
variable {N D p r : ℕ}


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


def rate (p : ℕ) : ℝ := if p ≤ 5 then 0 else 2 / ((p:ℝ) + 2)
def ratio (p : ℕ) := (1 - rate p) / (1 - Y15.a 2 p)
def model (D : ℕ) := ∑ n ∈ Icc 1 D with n.Coprime 30, (n.divisors.card:ℝ) / n

theorem prime_rate (hp : p.Prime) :
    0 ≤ rate p ∧ rate p ≤ Y15.a 2 p ∧ Y15.a 2 p < 1 := by
  have h := Y15.a_mem_Ioo (N:=2) (by decide) hp
  refine ⟨by unfold rate; split <;> positivity,?_,h.2⟩
  rw [rate]
  split
  · exact h.1.le
  · have hn : ¬ p ∣ 2 := fun hd => by have := Nat.le_of_dvd (by decide) hd; omega
    rw [Y15.a,ite_eq_right hn]
    exact div_le_div_of_nonneg_left (by norm_num) (by exact_mod_cast hp.pos) (by linarith)

theorem dominated (he : Even N) (r D : ℕ) : Selberg.G N r D ≤ Selberg.G 2 r D := by
  refine sum_le_sum fun s hs => prod_le_prod₀ (fun p hp => ?_) (fun p hp => ?_)
  · have h := Y15.a_mem_Ioo he (Y15.all_prime hs hp)
    exact div_nonneg h.1.le (sub_pos.mpr h.2).le
  · have h : Y15.a N p ≤ Y15.a 2 p := by
      unfold Y15.a
      apply div_le_div_of_nonneg_right _ (by positivity)
      split_ifs with h₁ h₂ h₃ <;> norm_num
      exact False.elim (h₁ (dvd_trans h₃ (even_iff_two_dvd.mp he)))
    have ha := Y15.a_mem_Ioo (N:=2) (by decide) (Y15.all_prime hs hp)
    rw [div_le_div_iff₀ (sub_pos.mpr (h.trans_lt ha.2)) (sub_pos.mpr ha.2)]
    exact mul_le_mul h (sub_le_sub_left h _) (sub_pos.mpr ha.2).le ha.1.le

theorem compare (r D : ℕ) :
    Selberg.G 2 r D ≤ (∏ p ∈ primes r, ratio p) * Z13.mass rate (Y15.family r D) := by
  have h := mean_mono (primes r) rate (Y15.a 2)
    (fun _ hp => prime_rate (mem_filter.mp hp).2)
    (fun s => if modulus s ≤ D then 1 else 0) (by
      intro s hs t ht
      by_cases hd : modulus s ≤ D
      · have hd' := (Y15.mem_family.mp (Y15.downward _ _ s (Y15.mem_family.mpr ⟨hs,hd⟩) t ht)).2
        simp [hd,hd']
      · rw [ite_eq_right hd]
        split <;> norm_num)
  rw [mean_cut,mean_cut] at h
  have hpos : 0 < ∏ p ∈ primes r, (1 - Y15.a 2 p) :=
    prod_pos fun _ hp => sub_pos.mpr (prime_rate (mem_filter.mp hp).2).2.2
  simp only [ratio, prod_div_distrib,div_mul_eq_mul_div]
  rw [le_div_iff₀ hpos, mul_comm]
  exact h

theorem mass_le (r D : ℕ) : Z13.mass rate (Y15.family r D) ≤ model D := by
  let T := (Y15.family r D).filter fun s => ∀ p ∈ s, 5 < p
  have cut : (∑ s ∈ T, g rate s) = Z13.mass rate (Y15.family r D) := by
    refine sum_subset (filter_subset _ _) fun s hs hn => ?_
    have h : ¬ ∀ p ∈ s, 5 < p := fun h => hn (mem_filter.mpr ⟨hs,h⟩)
    push Not at h
    obtain ⟨p,hp,hp'⟩ := h
    exact prod_eq_zero hp (by simp [rate,hp'])
  have hp (s : Finset ℕ) (hs : s ∈ T) (p : ℕ) (h : p ∈ s) : p.Prime :=
    Y15.all_prime (mem_filter.mp hs).1 h
  have inj : Set.InjOn modulus (↑T : Set (Finset ℕ)) := by
    intro s hs t ht h
    rw [← Nat.primeFactors_prod (hp s hs), ← Nat.primeFactors_prod (hp t ht)]
    exact congrArg Nat.primeFactors h
  have sub : T.image modulus ⊆ (Icc 1 D).filter fun n => n.Coprime 30 := by
    intro n hn
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hn
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨prod_pos fun p h => (hp s hs p h).pos,
      (Y15.mem_family.mp (mem_filter.mp hs).1).2⟩, Nat.coprime_prod_left_iff.mpr ?_⟩
    intro p h
    have hh := (mem_filter.mp hs).2 p h
    apply (hp s hs p h).coprime_iff_not_dvd.mpr
    rw [show 30 = 2 * 3 * 5 by decide, (hp s hs p h).dvd_mul,(hp s hs p h).dvd_mul]
    rintro ((h₂ | h₃) | h₅)
    · exact (show p ≤ 2 from Nat.le_of_dvd (by decide) h₂).not_gt (by omega)
    · exact (show p ≤ 3 from Nat.le_of_dvd (by decide) h₃).not_gt (by omega)
    · exact (show p ≤ 5 from Nat.le_of_dvd (by decide) h₅).not_gt hh
  rw [← cut,model]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity))
  rw [sum_image inj]
  refine sum_le_sum fun s hs => ?_
  have hg : g rate s = (2:ℝ)^s.card / modulus s := by
    rw [g,modulus,Nat.cast_prod,← prod_const,← prod_div_distrib]
    refine prod_congr rfl fun p h => ?_
    rw [rate,ite_eq_right ((mem_filter.mp hs).2 p h).not_ge]
    have hp0 : 0 < (p:ℝ) := by exact_mod_cast (hp s hs p h).pos
    have he : 1 - 2 / ((p:ℝ)+2) = p / ((p:ℝ)+2) := by field_simp; ring
    rw [he]
    field_simp
  rw [hg]
  exact div_le_div_of_nonneg_right (by exact_mod_cast Y09.pow_card_le_divisors (hp s hs))
    (Nat.cast_nonneg _)

end Article169.Dominance
