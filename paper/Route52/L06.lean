import Article169

/-! A finite convolution majorant for the two-residue Selberg denominator. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open scoped Classical
namespace Article169.L06
open Finset Sift Y15

/-- Ordered positive pairs with the product cutoff and both factors coprime to 30. -/
def pairs (D : ℕ) : Finset (ℕ × ℕ) :=
  (Icc 1 D ×ˢ Icc 1 D).filter fun x =>
    x.1 * x.2 ≤ D ∧ x.1.Coprime 30 ∧ x.2.Coprime 30

def convolution (D : ℕ) : ℝ :=
  ∑ x ∈ pairs D, 1 / ((x.1 : ℝ) * x.2)

variable {N p r D : ℕ} {s t : Finset ℕ}

theorem mem_pairs {a b : ℕ} : (a, b) ∈ pairs D ↔
    0 < a ∧ 0 < b ∧ a * b ≤ D ∧ a.Coprime 30 ∧ b.Coprime 30 := by
  simp only [pairs, mem_filter, mem_product, mem_Icc]
  constructor
  · rintro ⟨⟨ha, hb⟩, h⟩
    exact ⟨ha.1, hb.1, h⟩
  · rintro ⟨ha, hb, h, hc⟩
    exact ⟨⟨⟨ha, (Nat.le_mul_of_pos_right a hb).trans h⟩,
      ⟨hb, (Nat.le_mul_of_pos_left b ha).trans h⟩⟩, h, hc⟩

/-- The inner harmonic sum stops at the integer quotient, including equality. -/
theorem convolution_eq (D : ℕ) :
    convolution D =
      ∑ a ∈ (Icc 1 D).filter (fun a => a.Coprime 30),
        ∑ b ∈ (Icc 1 (D / a)).filter (fun b => b.Coprime 30), 1 / ((a : ℝ) * b) := by
  rw [convolution, pairs, sum_filter, sum_product, sum_filter]
  refine sum_congr rfl fun a ha => ?_
  have ha0 : 0 < a := (mem_Icc.mp ha).1
  by_cases h : a.Coprime 30
  · rw [ite_eq_left h, ← sum_filter]
    refine sum_congr ?_ (fun _ _ => rfl)
    ext b
    simp only [mem_filter, mem_Icc, Nat.le_div_iff_mul_le ha0, Nat.mul_comm b a]
    exact ⟨fun u => ⟨⟨u.1.1, u.2.1⟩, u.2.2.2⟩,
      fun u => ⟨⟨u.1.1, (Nat.le_mul_of_pos_left b ha0).trans u.1.2⟩, u.1.2, h, u.2⟩⟩
  · simp [h]

theorem convolution_nonneg (D : ℕ) : 0 ≤ convolution D :=
  sum_nonneg fun _ _ => by positivity

private def extra (p : ℕ) : ℝ :=
  if 7 ≤ p then 4 / ((p : ℝ) * (p - 2))
  else if p = 2 then 1 else if p = 3 then 2 else 2 / 3

private def bulk (p : ℕ) : ℝ := if 7 ≤ p then 2 / (p : ℝ) else 0

private theorem extra_nonneg (p : ℕ) : 0 ≤ extra p := by
  unfold extra
  split
  · rename_i hp
    have hl : (7 : ℝ) ≤ p := by exact_mod_cast hp
    exact div_nonneg (by norm_num) (mul_nonneg (Nat.cast_nonneg _) (by linarith))
  · split_ifs <;> norm_num

private theorem small_prime : ∀ n : ℕ, n < 7 → n.Prime → n = 2 ∨ n = 3 ∨ n = 5 := by
  decide +kernel

/-- The local majorant above the three exceptional primes. -/
theorem local_le (he : Even N) (hp : p.Prime) (h7 : 7 ≤ p) :
    a N p / (1 - a N p) ≤ 2 / (p : ℝ) + 4 / ((p : ℝ) * (p - 2)) := by
  have hl : (7 : ℝ) ≤ p := by exact_mod_cast h7
  have h0 : (0 : ℝ) < p := by linarith
  have hd : 0 < (p : ℝ) - 2 := by linarith
  have h : a N p * p ≤ 2 := by
    rw [a, div_mul_cancel₀ _ h0.ne']
    split <;> norm_num
  calc
    _ ≤ 2 / ((p : ℝ) - 2) := by
      rw [div_le_div_iff₀ (sub_pos.mpr (a_mem_Ioo he hp).2) hd]
      linarith only [h]
    _ = _ := by field_simp; ring

private theorem local_split (he : Even N) (hp : p.Prime) :
    a N p / (1 - a N p) ≤ extra p + bulk p := by
  by_cases h7 : 7 ≤ p
  · rw [extra, bulk, ite_eq_left h7, ite_eq_left h7, add_comm]
    exact local_le he hp h7
  rcases small_prime p (not_le.mp h7) hp with rfl | rfl | rfl
  · norm_num [a, even_iff_two_dvd.mp he, extra, bulk]
  · by_cases h : 3 ∣ N <;> norm_num [a, h, extra, bulk]
  · by_cases h : 5 ∣ N <;> norm_num [a, h, extra, bulk]

private theorem extra_product (r : ℕ) :
    (∏ p ∈ primes r, (1 + extra p)) ≤
      (2 * 3 * 5 / 3 : ℝ) * ∏ p ∈ (primes r).filter (7 ≤ ·),
        (1 + 4 / ((p : ℝ) * (p - 2))) := by
  let P := (primes r).filter (7 ≤ ·)
  have sub : primes r ⊆ insert 2 (insert 3 (insert 5 P)) := by
    intro p hp
    by_cases h : 7 ≤ p
    · exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_filter.mpr ⟨hp, h⟩)))
    rcases small_prime p (not_le.mp h) (mem_filter.mp hp).2 with rfl | rfl | rfl <;> simp
  have h2 : 2 ∉ P := fun h => (by decide : ¬ 7 ≤ 2) (mem_filter.mp h).2
  have h3 : 3 ∉ P := fun h => (by decide : ¬ 7 ≤ 3) (mem_filter.mp h).2
  have h5 : 5 ∉ P := fun h => (by decide : ¬ 7 ≤ 5) (mem_filter.mp h).2
  refine (prod_le_prod_of_subset_of_one_le₀ sub
    (fun p _ => add_nonneg zero_le_one (extra_nonneg p))
    (fun p _ _ => le_add_of_nonneg_right (extra_nonneg p))).trans_eq ?_
  rw [prod_insert (by simp [h2]), prod_insert (by simp [h3]), prod_insert h5]
  have e : (∏ p ∈ P, (1 + extra p)) =
      ∏ p ∈ P, (1 + 4 / ((p : ℝ) * (p - 2))) := by
    exact prod_congr rfl fun p hp => by rw [extra, ite_eq_left (mem_filter.mp hp).2]
  rw [e]
  norm_num [extra]
  ring

/-- The two disjoint parts recover the original support and the chosen subset. -/
private theorem recover {u v : Finset ℕ} (ht : t ⊆ s) (hv : v ⊆ u)
    (h₁ : t = v) (h₂ : s \ t = u \ v) :
    (⟨s, t⟩ : Σ _ : Finset ℕ, Finset ℕ) = ⟨u, v⟩ := by
  have h : s = u := by
    rw [← sdiff_union_of_subset ht, h₂, h₁, sdiff_union_of_subset hv]
  subst u
  subst v
  rfl

/-- Color the correction primes first. Only their product cutoff is discarded. -/
private theorem separate (r D : ℕ) :
    (∑ s ∈ family r D, ∏ p ∈ s, (extra p + bulk p)) ≤
      (∏ p ∈ primes r, (1 + extra p)) * ∑ s ∈ family r D, ∏ p ∈ s, bulk p := by
  simp_rw [prod_add extra bulk]
  rw [sum_sigma', prod_one_add, sum_mul_sum, ← sum_product']
  let e : (Σ _ : Finset ℕ, Finset ℕ) → Finset ℕ × Finset ℕ :=
    fun x => (x.2, x.1 \ x.2)
  apply sum_le_sum_of_injOn e
  · rintro ⟨s,t⟩ hx ⟨u,v⟩ hy h
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
    exact recover (mem_powerset.mp (mem_sigma.mp hx).2)
      (mem_powerset.mp (mem_sigma.mp hy).2) h₁ h₂
  · intro x hx
    obtain ⟨⟨s,t⟩, h, rfl⟩ := mem_image.mp hx
    obtain ⟨hs, ht⟩ := mem_sigma.mp h
    exact mem_product.mpr ⟨mem_powerset.mpr ((mem_powerset.mp ht).trans (allowed hs)),
      downward r D s hs (s \ t) sdiff_subset⟩
  · exact fun _ _ => le_rfl
  · intro x _ _
    refine mul_nonneg (prod_nonneg fun p _ => extra_nonneg p) (prod_nonneg fun p _ => ?_)
    unfold bulk
    split <;> positivity

private def largeFamily (r D : ℕ) :=
  (family r D).filter fun s => ∀ p ∈ s, 7 ≤ p

private theorem bulk_eq (r D : ℕ) :
    (∑ s ∈ family r D, ∏ p ∈ s, bulk p) =
      ∑ s ∈ largeFamily r D, ∏ p ∈ s, ((1 : ℝ) / p + 1 / p) := by
  calc
    _ = ∑ s ∈ largeFamily r D, ∏ p ∈ s, bulk p := by
      symm
      refine sum_subset (filter_subset _ _) fun s hs h => ?_
      have hx : ¬ ∀ p ∈ s, 7 ≤ p := fun he => h (mem_filter.mpr ⟨hs, he⟩)
      push Not at hx
      obtain ⟨p, hp, hl⟩ := hx
      exact prod_eq_zero hp (ite_eq_right hl.not_ge)
    _ = _ := by
      refine sum_congr rfl fun s hs => prod_congr rfl fun p hp => ?_
      rw [bulk, ite_eq_left ((mem_filter.mp hs).2 p hp)]
      ring

private theorem coprime_thirty (hp : p.Prime) (h7 : 7 ≤ p) : p.Coprime 30 := by
  rw [show 30 = 2 * 3 * 5 by rfl, Nat.coprime_mul_iff_right, Nat.coprime_mul_iff_right]
  exact ⟨⟨(Nat.coprime_primes hp Nat.prime_two).mpr (by omega),
    (Nat.coprime_primes hp (by decide)).mpr (by omega)⟩,
    (Nat.coprime_primes hp (by decide)).mpr (by omega)⟩

private theorem part_spec (hs : s ∈ largeFamily r D) (ht : t ⊆ s) :
    (modulus t).primeFactors = t ∧ 0 < modulus t ∧ (modulus t).Coprime 30 := by
  obtain ⟨hf, h7⟩ := mem_filter.mp hs
  have hp : ∀ p ∈ t, Nat.Prime p := fun _ h => all_prime hf (ht h)
  exact ⟨Nat.primeFactors_prod hp, prod_pos fun p h => (hp p h).pos,
    Nat.coprime_prod_left_iff.mpr fun p h => coprime_thirty (hp p h) (h7 p (ht h))⟩

/-- Splitting the remaining primes into two colors preserves their product exactly. -/
private theorem bulk_le (r D : ℕ) :
    (∑ s ∈ family r D, ∏ p ∈ s, bulk p) ≤ convolution D := by
  rw [bulk_eq, convolution]
  simp_rw [prod_add (fun p : ℕ => (1 : ℝ) / p) (fun p : ℕ => (1 : ℝ) / p)]
  rw [sum_sigma']
  let e : (Σ _ : Finset ℕ, Finset ℕ) → ℕ × ℕ :=
    fun x => (modulus x.2, modulus (x.1 \ x.2))
  apply sum_le_sum_of_injOn e
  · rintro ⟨s,t⟩ hx ⟨u,v⟩ hy h
    obtain ⟨hs, ht⟩ := mem_sigma.mp hx
    obtain ⟨hu, hv⟩ := mem_sigma.mp hy
    have hts : t ⊆ s := mem_powerset.mp ht
    have hvu : v ⊆ u := mem_powerset.mp hv
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
    refine recover hts hvu ?_ ?_
    · exact (part_spec hs hts).1.symm.trans
        ((congrArg Nat.primeFactors h₁).trans (part_spec hu hvu).1)
    · exact (part_spec hs (t := s \ t) sdiff_subset).1.symm.trans
        ((congrArg Nat.primeFactors h₂).trans (part_spec hu (t := u \ v) sdiff_subset).1)
  · intro x hx
    obtain ⟨⟨s,t⟩, h, rfl⟩ := mem_image.mp hx
    obtain ⟨hs, ht⟩ := mem_sigma.mp h
    have hts : t ⊆ s := mem_powerset.mp ht
    obtain ⟨_, ht0, htc⟩ := part_spec hs hts
    obtain ⟨_, hu0, huc⟩ := part_spec hs (t := s \ t) sdiff_subset
    refine mem_pairs.mpr ⟨ht0, hu0, ?_, htc, huc⟩
    change modulus t * modulus (s \ t) ≤ D
    rw [mul_comm, modulus, modulus, prod_sdiff hts]
    exact (mem_family.mp (mem_filter.mp hs).1).2
  · rintro ⟨s,t⟩ _
    change (∏ p ∈ t, (1 : ℝ) / p) * (∏ p ∈ s \ t, (1 : ℝ) / p) ≤
      1 / ((modulus t : ℝ) * modulus (s \ t))
    simp only [modulus, Nat.cast_prod, prod_div_distrib, prod_const_one, div_mul_div_comm,
      one_mul, le_refl]
  · exact fun _ _ _ => by positivity

/-- A uniform convolution bound, including rows missing some exceptional primes. -/
theorem G_le (he : Even N) (r D : ℕ) :
    Selberg.G N r D ≤ (2 * 3 * 5 / 3 : ℝ) *
      (∏ p ∈ (primes r).filter (7 ≤ ·), (1 + 4 / ((p : ℝ) * (p - 2)))) * convolution D := by
  have hp : 0 ≤ ∏ p ∈ primes r, (1 + extra p) :=
    prod_nonneg fun p _ => add_nonneg zero_le_one (extra_nonneg p)
  calc
    _ ≤ ∑ s ∈ family r D, ∏ p ∈ s, (extra p + bulk p) := by
      refine sum_le_sum fun s hs => prod_le_prod₀ (fun p h => ?_) (fun p h => ?_)
      · have ha := a_mem_Ioo he (all_prime hs h)
        exact div_nonneg ha.1.le (sub_nonneg.mpr ha.2.le)
      · exact local_split he (all_prime hs h)
    _ ≤ _ := (separate r D).trans
      ((mul_le_mul_of_nonneg_left (bulk_le r D) hp).trans
        (mul_le_mul_of_nonneg_right (extra_product r) (convolution_nonneg D)))

end Article169.L06
