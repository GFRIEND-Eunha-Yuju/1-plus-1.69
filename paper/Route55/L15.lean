import Route54.U12

/-! Smooth harmonic pairs for the shared angular sieve. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 20000
open scoped Classical
namespace Article169.BL15
open Finset Real Sift Selberg Y15 Y05
open J18a (boost pairs harmonicPairs front)
variable {N D r p z : ℕ} {s t u P : Finset ℕ}

private def F (s : Finset ℕ) := ∏ p ∈ s, X02.factor p

private def kept (r D : ℕ) := (pairs D).filter fun x => (x.1*x.2).primeFactors ⊆ primes r

def mass (r D : ℕ) := ∑ x ∈ kept r D, (x.1 : ℝ)⁻¹ * (x.2 : ℝ)⁻¹

-- Adapt the fiber argument of J18a to pairs with smooth product, allowing D ≥ r.
private theorem smooth (hs : ∀ p ∈ s, p.Prime)
    (ht : ∀ n ∈ t, n ∈ Nat.factoredNumbers s) :
    ∑ n ∈ t, (n : ℝ)⁻¹ ≤ F s := by
  let f : ℕ →* ℝ :=
    { toFun := fun m => (m : ℝ)⁻¹
      map_one' := by simp
      map_mul' := by intros; simp [mul_comm] }
  have hf : ∀ {p : ℕ}, p.Prime → ‖f p‖ < 1 := by
    intro p hp
    change ‖(p : ℝ)⁻¹‖ < 1
    rw [Real.norm_of_nonneg (by positivity)]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)
  have h := (EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_geometric hf s).2
  rw [filter_true_of_mem hs] at h
  rw [← sum_subtype_of_mem (fun n : ℕ => (n : ℝ)⁻¹) ht]
  exact sum_le_hasSum _ (fun n _ => by change 0 ≤ (n.val : ℝ)⁻¹; positivity) h

private def block (D : ℕ) (s t : Finset ℕ) :=
  (Icc 1 D).filter fun n => s ⊆ n.primeFactors ∧ n.primeFactors ⊆ t

private theorem block_le (D : ℕ) (hs : ∀ p ∈ s, p.Prime) (ht : ∀ p ∈ t, p.Prime) :
    ∑ n ∈ block D s t, (n : ℝ)⁻¹ ≤ (∏ p ∈ s, (p : ℝ)⁻¹) * F t := by
  let d := modulus s
  have hd (n : ℕ) (hn : n ∈ block D s t) : d ∣ n :=
    (Q10.forall_dvd_iff_prod_dvd s n hs).mp fun _ hp =>
      Nat.dvd_of_mem_primeFactors ((mem_filter.mp hn).2.1 hp)
  have recover (n : ℕ) (hn : n ∈ block D s t) : d * (n / d) = n := Nat.mul_div_cancel' (hd n hn)
  have inj : Set.InjOn (fun n => n / d) ↑(block D s t) := by
    intro n hn m hm e
    exact (recover n hn).symm.trans ((congrArg (d * ·) e).trans (recover m hm))
  have hq : ∀ m ∈ (block D s t).image (fun n => n / d), m ∈ Nat.factoredNumbers t := by
    intro m hm
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hm
    apply Nat.mem_factoredNumbers_of_dvd _ (Nat.div_dvd_of_dvd (hd n hn))
    exact Nat.mem_factoredNumbers_of_primeFactors_subset
      (show n ≠ 0 from Nat.ne_of_gt (mem_Icc.mp (mem_filter.mp hn).1).1) (mem_filter.mp hn).2.2
  rw [prod_inv_distrib, ← Nat.cast_prod]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (smooth ht hq) (by positivity))
  rw [sum_image inj, mul_sum]
  refine sum_le_sum fun n hn => le_of_eq ?_
  rw [← mul_inv, ← Nat.cast_mul]
  change (n : ℝ)⁻¹ = (↑(d * (n / d)) : ℝ)⁻¹
  rw [recover n hn]

private def key (P A : Finset ℕ) (x : ℕ × ℕ) : Σ _ : Finset ℕ, Finset ℕ :=
  ⟨(x.1.primeFactors \ P) ∪ (x.2.primeFactors \ A), x.1.primeFactors \ P⟩

private def rest (P : Finset ℕ) (r D : ℕ) :=
  (family r D).filter fun u => Disjoint u P

private theorem key_mem {A : Finset ℕ} (hPA : P ⊆ A)
    {x : ℕ × ℕ} (hx : x ∈ kept r D) :
    key P A x ∈ (rest P r D).sigma powerset := by
  obtain ⟨hh, hle⟩ := mem_filter.mp (mem_filter.mp hx).1
  obtain ⟨hm,hn⟩ := mem_product.mp hh
  have hm0 : 0 < x.1 := (mem_Icc.mp hm).1
  have hn0 : 0 < x.2 := (mem_Icc.mp hn).1
  have h0 := Nat.mul_pos hm0 hn0
  have sub : (key P A x).1 ⊆ (x.1 * x.2).primeFactors := by
    rw [Nat.primeFactors_mul hm0.ne' hn0.ne']
    exact union_subset_union (sdiff_subset) (sdiff_subset)
  have hdiv := dvd_trans (prod_dvd_prod_of_subset _ _ (fun p => p) sub)
    (Nat.prod_primeFactors_dvd _)
  refine mem_sigma.mpr ⟨mem_filter.mpr ⟨Y15.mem_family.mpr
    ⟨?_, (Nat.le_of_dvd h0 hdiv).trans hle⟩, ?_⟩, mem_powerset.mpr subset_union_left⟩
  · exact sub.trans (mem_filter.mp hx).2
  · refine disjoint_left.mpr fun p hp hp' => ?_
    exact (mem_union.mp hp).elim (fun h => (mem_sdiff.mp h).2 hp')
      (fun h => (mem_sdiff.mp h).2 (hPA hp'))

private def left (A : Finset ℕ) (p : ℕ) :=
  (p : ℝ)⁻¹ * X02.factor p * (if p ∈ A then 1 else X02.factor p)

private def right (A : Finset ℕ) (p : ℕ) :=
  (p : ℝ)⁻¹ * (if p ∈ A then 0 else X02.factor p)

private theorem fiber {A : Finset ℕ} (hp : ∀ p ∈ P, p.Prime) (ha : ∀ p ∈ A, p.Prime)
    (hu : u ∈ rest P r D) (hs : s ⊆ u) :
    (∑ x ∈ kept r D with key P A x = ⟨u,s⟩, (x.1 : ℝ)⁻¹ * (x.2 : ℝ)⁻¹) ≤
      F P * F A * ((∏ p ∈ s, left A p) * ∏ p ∈ u \ s, right A p) := by
  have hu' : ∀ p ∈ u, p.Prime := fun _ h => all_prime (mem_filter.mp hu).1 h
  have hs' : ∀ p ∈ s, p.Prime := fun _ h => hu' _ (hs h)
  have hd : Disjoint s P := (mem_filter.mp hu).2.mono_left hs
  have hm := block_le D hs' (t := s ∪ P) (fun p h => (mem_union.mp h).elim (hs' p) (hp p))
  have hn := block_le D (s := u \ s) (t := (u \ A) ∪ A)
    (fun _ h => hu' _ (mem_sdiff.mp h).1)
    (fun p h => (mem_union.mp h).elim (fun h' => hu' _ (mem_sdiff.mp h').1) (ha p))
  have hsub : (kept r D).filter (fun x => key P A x = ⟨u,s⟩) ⊆
      block D s (s ∪ P) ×ˢ block D (u \ s) ((u \ A) ∪ A) := by
    intro x hx
    obtain ⟨hx, e⟩ := mem_filter.mp hx
    obtain ⟨hm', hn'⟩ := mem_product.mp (mem_filter.mp (mem_filter.mp hx).1).1
    have he : (x.1.primeFactors \ P) ∪ (x.2.primeFactors \ A) = u := congrArg Sigma.fst e
    have ht : x.1.primeFactors \ P = s := congrArg (fun y : Σ _ : Finset ℕ, Finset ℕ => y.2) e
    rw [← he, ← ht]
    refine mem_product.mpr ⟨mem_filter.mpr ⟨hm', sdiff_subset, ?_⟩,mem_filter.mpr ⟨hn',?_,?_⟩⟩
    all_goals intro p h; simp only [mem_union, mem_sdiff] at h ⊢; tauto
  have hbase := mul_le_mul hm hn (sum_nonneg fun _ _ => by positivity)
    ((sum_nonneg fun _ _ => by positivity).trans hm)
  rw [sum_mul_sum, ← sum_product'] at hbase
  by_cases h : Disjoint (u \ s) A
  · refine (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans
      (hbase.trans_eq ?_)
    have hF : F (u \ A) = ∏ p ∈ u, if p ∈ A then (1 : ℝ) else X02.factor p := by
      rw [F, show u \ A = u.filter (fun p => p ∉ A) by ext; simp, prod_filter]
      simp only [ite_not]
    have h₂ : (∏ p ∈ u \ s, right A p) =
        (∏ p ∈ u \ s, (p : ℝ)⁻¹) * ∏ p ∈ u \ s, if p ∈ A then (1 : ℝ) else X02.factor p := by
      rw [← prod_mul_distrib]
      exact prod_congr rfl fun p hh => by simp [right, disjoint_left.mp h hh]
    rw [show F (s ∪ P) = F s * F P from prod_union hd,
      show F ((u \ A) ∪ A) = F (u \ A) * F A from prod_union (disjoint_left.mpr fun _ h' => (mem_sdiff.mp h').2),
      hF, ← prod_sdiff (f := fun p => if p ∈ A then (1 : ℝ) else X02.factor p) hs, h₂]
    simp only [left, prod_mul_distrib, F]
    ring
  · obtain ⟨p,hp',ha'⟩ := not_disjoint_iff.mp h
    have hz : (kept r D).filter (fun x => key P A x = ⟨u,s⟩) = ∅ := by
      refine eq_empty_of_forall_notMem fun x hx => ?_
      have e := (mem_filter.mp hx).2
      have he : (x.1.primeFactors \ P) ∪ (x.2.primeFactors \ A) = u := congrArg Sigma.fst e
      have ht : x.1.primeFactors \ P = s := congrArg (fun y : Σ _ : Finset ℕ, Finset ℕ => y.2) e
      rw [ht] at he
      rw [← he, mem_sdiff, mem_union, mem_sdiff] at hp'
      tauto
    rw [hz, sum_empty, prod_eq_zero hp' (by simp [right, ha']), mul_zero, mul_zero]

private theorem local_le (hN : N ≠ 0) (he : Even N) (hp : p.Prime) (ho : p ∉ P) :
    left (P ∪ N.primeFactors) p + right (P ∪ N.primeFactors) p ≤
      a N p / (1 - a N p) := by
  have h1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have h0 : (0 : ℝ) < p := by linarith
  have h' : 0 < (p : ℝ) - 1 := by linarith
  simp only [left, right, mem_union, ho, false_or, Nat.mem_primeFactors, hp, ne_eq, hN, not_false_eq_true,
    true_and, and_true, a, X02.factor]
  by_cases hd : p ∣ N
  · simp only [hd, ite_true]
    rw [show 1 - (p : ℝ)⁻¹ = (p - 1) / p by field_simp,
      show 1 - 1 / (p : ℝ) = (p - 1) / p by field_simp]
    exact le_of_eq (by field_simp; ring)
  · have h2 : (2 : ℝ) < p := by
      exact_mod_cast hp.two_le.lt_of_ne fun e => hd (e ▸ even_iff_two_dvd.mp he)
    have hd' : 0 < (p : ℝ) - 2 := by linarith
    simp only [hd, ite_false]
    rw [show 1 - (p : ℝ)⁻¹ = (p - 1) / p by field_simp,
      show 1 - 2 / (p : ℝ) = (p - 2) / p by field_simp]
    field_simp
    linarith only [h0]

private theorem pairs_upper (hN : N ≠ 0) (he : Even N)
    (hp : ∀ p ∈ P, p.Prime) :
    mass r D ≤ F P * F (P ∪ N.primeFactors) * ∑ u ∈ rest P r D, g (a N) u := by
  let A := P ∪ N.primeFactors
  have ha : ∀ p ∈ A, p.Prime :=
    fun p h => (mem_union.mp h).elim (hp p) Nat.prime_of_mem_primeFactors
  rw [mass, ← sum_fiberwise_of_maps_to (g := key P A)
    (fun _ h => key_mem (P := P) (A := A) subset_union_left h), sum_sigma, mul_sum]
  refine sum_le_sum fun u hu => ?_
  have hu' : ∀ p ∈ u, p.Prime := fun _ h => all_prime (mem_filter.mp hu).1 h
  refine (sum_le_sum fun s hs => fiber hp ha hu (mem_powerset.mp hs)).trans ?_
  rw [← mul_sum, ← prod_add]
  refine mul_le_mul_of_nonneg_left (prod_le_prod₀ ?_ ?_)
    (mul_nonneg (X02.factor_prod_nonneg hp) (X02.factor_prod_nonneg ha))
  · intro p h
    have hf := zero_le_one.trans (X02.factor_ge (hu' p h))
    unfold left right
    split <;> positivity
  · intro p h
    exact local_le hN he (hu' p h) (disjoint_left.mp (mem_filter.mp hu).2 h)
private theorem restore (he : Even N) (hp : P ⊆ primes r) {d : ℕ}
    (hd : modulus P * d ≤ D) :
    boost N P * (∑ u ∈ rest P r d, g (a N) u) ≤ Selberg.G N r D := by
  rw [boost, prod_one_add, sum_mul_sum, ← sum_product']
  let f (x : Finset ℕ × Finset ℕ) := x.1 ∪ x.2
  have hdj {x : Finset ℕ × Finset ℕ} (hx : x ∈ P.powerset ×ˢ rest P r d) :
      Disjoint x.1 x.2 :=
    (mem_filter.mp (mem_product.mp hx).2).2.symm.mono_left
      (mem_powerset.mp (mem_product.mp hx).1)
  have recov {x : Finset ℕ × Finset ℕ} (hx : x ∈ P.powerset ×ˢ rest P r d) :
      (f x ∩ P, f x \ P) = x := by
    have h₁ := mem_powerset.mp (mem_product.mp hx).1
    have h₂ := disjoint_left.mp (mem_filter.mp (mem_product.mp hx).2).2
    apply Prod.ext <;> ext p <;> simp only [f, mem_union, mem_inter, mem_sdiff] <;>
      grind
  have hi : Set.InjOn f ↑(P.powerset ×ˢ rest P r d) := by
    intro x hx y hy h
    rw [← recov hx, h, recov hy]
  have hsub : (P.powerset ×ˢ rest P r d).image f ⊆ family r D := by
    intro s hs
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hs
    have h₁ := mem_powerset.mp (mem_product.mp hx).1
    have h₂ := (mem_filter.mp (mem_product.mp hx).2).1
    have h₃ : modulus x.1 ≤ modulus P := Nat.le_of_dvd
      (Moment.mp fun _ h => (mem_filter.mp (hp h)).2) (prod_dvd_prod_of_subset _ _ (fun p => p) h₁)
    exact mem_family.mpr ⟨union_subset (h₁.trans hp) (allowed h₂),
      (show modulus (f x) = modulus x.1 * modulus x.2 from prod_union (hdj hx)).le.trans
        ((Nat.mul_le_mul h₃ (mem_family.mp h₂).2).trans hd)⟩
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f := g (a N)) hsub
    (fun u hu _ => (g_pos (a_bounds he r D u hu)).le))
  rw [sum_image hi]
  exact sum_le_sum fun x hx => le_of_eq (prod_union (hdj hx)).symm
private def corr (p : ℕ) := ((p : ℝ) - 1) / (p - 2)

private theorem local_factor (hN : N ≠ 0) (hp : p.Prime) (h : 2 < p) :
    X02.factor p ^ 2 = cFactor p * (1 + a N p / (1 - a N p)) *
      (if p ∈ X02.divisors N then corr p else 1) := by
  have h₂ : (2 : ℝ) < p := by exact_mod_cast h
  have h₀ : (0 : ℝ) < p := by linarith
  have h₁ : 0 < (p : ℝ) - 1 := by linarith
  have h₂' : 0 < (p : ℝ) - 2 := by linarith
  have hx : p ∈ X02.divisors N ↔ p ∣ N := by
    simp [X02.divisors, Nat.mem_primeFactors, hp, hN, h]
  simp only [hx]
  rw [X02.factor, cFactor, a, corr, show 1 - (p : ℝ)⁻¹ = (p - 1) / p by field_simp]
  by_cases hd : p ∣ N
  · rw [ite_eq_left hd, ite_eq_left hd, show 1 - 1 / (p : ℝ) = (p - 1) / p by field_simp]
    field_simp
    ring
  · rw [ite_eq_right hd, ite_eq_right hd, show 1 - 2 / (p : ℝ) = (p - 2) / p by field_simp]
    field_simp
    ring

private theorem factor_bound (hN : N ≠ 0) (he : Even N)
    (hp : ∀ p ∈ P, p.Prime ∧ 2 < p) :
    F P * F (P ∪ N.primeFactors) ≤
      2 * ((∏ p ∈ P, cFactor p) * boost N P) * ∏ p ∈ X02.divisors N, corr p := by
  let S := X02.divisors N
  have htwo : 2 ∉ P := fun h => (by have := (hp 2 h).2; omega)
  have hpart : P ∪ N.primeFactors = insert 2 (P ∪ (S \ P)) := by
    ext p
    have hh : 2 ∈ N.primeFactors := Nat.mem_primeFactors.mpr
      ⟨Nat.prime_two, even_iff_two_dvd.mp he, hN⟩
    have hq : p ∈ N.primeFactors → 2 ≤ p := fun h => (Nat.prime_of_mem_primeFactors h).two_le
    simp only [S, X02.divisors, mem_union, mem_insert, mem_sdiff, mem_filter]
    grind
  have h2 : 2 ∉ P ∪ (S \ P) := by
    simp [htwo, S, X02.divisors]
  have heq : F (P ∪ N.primeFactors) = 2 * (F P * F (S \ P)) := by
    rw [hpart, F, prod_insert h2, prod_union (disjoint_left.mpr fun _ h h' =>
      (mem_sdiff.mp h').2 h), show X02.factor 2 = 2 by norm_num [X02.factor]]
    rfl
  have hprod : F P ^ 2 = (∏ p ∈ P, cFactor p) * boost N P * ∏ p ∈ S ∩ P, corr p := by
    rw [F, ← prod_pow, prod_congr rfl (fun p h => local_factor hN (hp p h).1 (hp p h).2),
      prod_mul_distrib, prod_mul_distrib, ← prod_filter]
    rw [show P.filter (· ∈ X02.divisors N) = S ∩ P by ext; simp [S, and_comm]]
    rfl
  have hu : F (S \ P) ≤ ∏ p ∈ S \ P, corr p := by
    refine prod_le_prod₀ (fun p h => zero_le_one.trans
      (X02.factor_ge (X02.divisor_prime (mem_sdiff.mp h).1))) ?_
    intro p h
    have hh : (2 : ℝ) < p := by exact_mod_cast (mem_filter.mp (mem_sdiff.mp h).1).2
    have h0 : (0 : ℝ) < p := by linarith
    have h1 : 0 < (p : ℝ)-1 := by linarith
    have h2' : 0 < (p : ℝ)-2 := by linarith
    rw [corr, X02.factor, show 1 - (p : ℝ)⁻¹ = (p - 1) / p by field_simp]
    field_simp
    linarith
  rw [heq, show F P * (2 * (F P * F (S \ P))) = 2 * F P ^ 2 * F (S \ P) by ring]
  refine (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 2 * F P ^ 2)).trans_eq ?_
  have hsplit : (∏ p ∈ S \ P, corr p) * (∏ p ∈ S ∩ P, corr p) = ∏ p ∈ S, corr p := by
    have hh : S \ (S ∩ P) = S \ P := by ext; simp
    rw [← hh, prod_sdiff inter_subset_left]
  rw [hprod, ← hsplit]
  ring
private theorem front_primes : ∀ p ∈ front, p.Prime ∧ 2 < p := by decide +kernel

private theorem front_product : (∏ p ∈ front, cFactor p) ≤ 0.662 := by
  norm_num [front, cFactor]

private theorem front_factor (hN : N ≠ 0) (he : Even N) :
    F front * F (front ∪ N.primeFactors) ≤ 2.006 * boost N front * CN N := by
  have hb : 0 ≤ boost N front := prod_nonneg fun p h => add_nonneg zero_le_one
    (div_nonneg (a_mem_Ioo he (front_primes p h).1).1.le
      (sub_nonneg.mpr (a_mem_Ioo he (front_primes p h).1).2.le))
  have hd : 0 ≤ ∏ p ∈ X02.divisors N, corr p := by
    refine prod_nonneg fun p h => ?_
    have ht : (2 : ℝ) < p := by exact_mod_cast (mem_filter.mp h).2
    exact div_nonneg (by linarith) (by linarith)
  refine (factor_bound hN he front_primes).trans ?_
  change _ ≤ 2.006 * boost N front * (C2 * ∏ p ∈ X02.divisors N, corr p)
  rw [← mul_assoc (2.006 * boost N front)]
  exact mul_le_mul_of_nonneg_right (by
    linarith only [mul_le_mul_of_nonneg_right front_product hb,
      mul_le_mul_of_nonneg_right G13.c2_lower hb, hb]) hd

theorem kept_le (hN : N ≠ 0) (he : Even N) (hf : front ⊆ primes r) {d : ℕ}
    (hd : modulus front * d ≤ D) : mass r d ≤ 2.006 * CN N * G N r D := by
  have ht := (pairs_upper (D:=d) (r:=r) hN he (fun p hp => (front_primes p hp).1)).trans
    (mul_le_mul_of_nonneg_right (front_factor hN he) (sum_nonneg fun _ hu =>
      (g_pos (a_bounds he r d _ (mem_filter.mp hu).1)).le))
  have hc : 0 ≤ CN N := by linarith only [Sector.cn N]
  linarith only [ht, mul_le_mul_of_nonneg_left (restore he hf hd) hc]

private theorem harm (d : ℕ) : (∑ n ∈ Icc 1 d, 1/(n:ℝ)) ≤ 1 + log d := by
  simpa only [one_div] using Y09.harmonic_bound d

private theorem log_weight_le (D : ℕ) :
    (∑ m ∈ Icc 1 D, (log D - log m) * (1 / (m : ℝ))) ≤
      1 / 2 * (log D)^2 + log D := by
  induction D with
  | zero => simp
  | succ d ih =>
    have hd : 0 ≤ log (d+1 : ℕ) - log d := by
      by_cases hz : d = 0
      · simp [hz]
      exact sub_nonneg.mpr (log_le_log (by positivity) (Nat.cast_le.mpr (Nat.le_succ d)))
    have step :
        (∑ m ∈ Icc 1 (d+1), (log (d+1 : ℕ) - log m) * (1 / (m : ℝ))) =
        (∑ m ∈ Icc 1 d, (log d - log m) * (1 / (m : ℝ))) +
        (log (d+1 : ℕ) - log d) * ∑ m ∈ Icc 1 d, 1 / (m : ℝ) := by
      rw [sum_Icc_succ_top (by omega : 1 ≤ d + 1), sub_self, zero_mul,
        add_zero, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun m _ => ?_
      ring
    rw [step]
    linarith only [ih, mul_le_mul_of_nonneg_left (harm d) hd,
      sq_nonneg (log (d+1 : ℕ) - log d)]

theorem harmonic_upper (D : ℕ) : 2 * harmonicPairs D ≤ (log D + 2)^2 := by
  let f (m : ℕ) := (m : ℝ)⁻¹ * ∑ n ∈ Icc 1 (D/m), (n : ℝ)⁻¹
  have he : harmonicPairs D = ∑ m ∈ Icc 1 D, f m := by
    rw [harmonicPairs, pairs, sum_filter, sum_product]
    refine sum_congr rfl fun m hm => ?_
    have hm0 : 0 < m := (mem_Icc.mp hm).1
    unfold f
    rw [← sum_filter, mul_sum]
    refine sum_congr ?_ (fun _ _ => rfl)
    ext n
    simp only [mem_filter, mem_Icc, Nat.le_div_iff_mul_le hm0, Nat.mul_comm n m]
    exact ⟨fun h => ⟨h.1.1,h.2⟩, fun h => ⟨⟨h.1,(Nat.le_mul_of_pos_left n hm0).trans h.2⟩,h.2⟩⟩
  rw [he]
  refine le_trans (b := 2 * ∑ m ∈ Icc 1 D,
    ((log D-log m)*(1/(m:ℝ)) + 1/(m:ℝ))) (mul_le_mul_of_nonneg_left (sum_le_sum fun m hm => ?_) (by norm_num : (0:ℝ) ≤ 2)) ?_
  · obtain ⟨hm1,hmD⟩ := mem_Icc.mp hm
    have hm' : 0 < (m : ℝ) := by exact_mod_cast hm1
    have hD : 0 < (D : ℝ) := by exact_mod_cast hm1.trans hmD
    have hl : log (D / m : ℕ) ≤ log D - log m := by
      rw [← log_div hD.ne' hm'.ne']
      exact log_le_log (by exact_mod_cast Nat.div_pos hmD hm1) Nat.cast_div_le
    unfold f
    refine (mul_le_mul_of_nonneg_left ((Y09.harmonic_bound (D/m)).trans
      (add_le_add le_rfl hl)) (by positivity : 0 ≤ (m:ℝ)⁻¹)).trans_eq (by ring)
  · rw [sum_add_distrib]
    linarith only [log_weight_le D, harm D]


private def wt (x : ℕ × ℕ) := (x.1 : ℝ)⁻¹ * (x.2 : ℝ)⁻¹

private theorem hit (hp : p.Prime) (D : ℕ) :
    (∑ x ∈ pairs D with p ∣ x.1, wt x) ≤ harmonicPairs (D/p) / p := by
  rw [harmonicPairs, sum_div]
  apply sum_le_sum_of_injOn (fun x : ℕ × ℕ => (x.1/p,x.2))
  · intro x hx y hy h
    exact Prod.ext ((Nat.mul_div_cancel' (mem_filter.mp hx).2).symm.trans
      ((congrArg (fun z : ℕ × ℕ => p*z.1) h).trans (Nat.mul_div_cancel' (mem_filter.mp hy).2)))
      (Prod.mk.inj h).2
  · intro y hy
    obtain ⟨⟨a,b⟩,hx,rfl⟩ := mem_image.mp hy
    obtain ⟨h,hd⟩ := mem_filter.mp hx
    obtain ⟨hm,hle⟩ := mem_filter.mp h
    have hb : 0 < b := (mem_Icc.mp (mem_product.mp hm).2).1
    have ha : 0 < a/p := Nat.div_pos
      (Nat.le_of_dvd (mem_Icc.mp (mem_product.mp hm).1).1 hd) hp.pos
    have he : (a/p)*b ≤ D/p := by
      rw [Nat.le_div_iff_mul_le hp.pos, mul_right_comm, Nat.div_mul_cancel hd]
      exact hle
    exact mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_Icc.mpr ⟨ha,(Nat.le_mul_of_pos_right _ hb).trans he⟩,
        mem_Icc.mpr ⟨hb,(Nat.le_mul_of_pos_left _ ha).trans he⟩⟩,he⟩
  · intro x hx
    have hp' : (0:ℝ) < p := by exact_mod_cast hp.pos
    change wt x ≤ (↑(x.1 / p) : ℝ)⁻¹ * (x.2:ℝ)⁻¹ / p
    rw [wt, Nat.cast_div (mem_filter.mp hx).2, inv_div]
    field_simp
    exact le_rfl
    exact hp'.ne'
  · intros
    positivity

private theorem both (hp : p.Prime) (D : ℕ) :
    (∑ x ∈ pairs D, ((if p ∣ x.1 then wt x else 0) +
      (if p ∣ x.2 then wt x else 0))) ≤ 2 * harmonicPairs (D/p) / p := by
  rw [sum_add_distrib, ← sum_filter, ← sum_filter, two_mul, add_div]
  refine add_le_add (hit hp D) (le_trans ?_ (hit hp D))
  apply sum_le_sum_of_injOn Prod.swap
  · exact Prod.swap_injective.injOn
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    obtain ⟨h,k⟩ := mem_filter.mp hx
    obtain ⟨a,b⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr
      ⟨(mem_product.mp a).2,(mem_product.mp a).1⟩, (mul_comm x.1 x.2 ▸ b : x.2*x.1 ≤ D)⟩,k⟩
  · exact fun x _ => (mul_comm (x.1:ℝ)⁻¹ (x.2:ℝ)⁻¹).le
  · intros
    unfold wt
    positivity

/-- Removing a large prime in either coordinate leaves a smaller product triangle. -/
theorem loss (S : Finset ℕ) (hs : ∀ p ∈ S, p.Prime)
    (hc : ∀ p : ℕ, p.Prime → r ≤ p → p ≤ D → p ∈ S) :
    harmonicPairs D ≤ mass r D + ∑ p ∈ S, 2 * harmonicPairs (D/p) / p := by
  refine le_trans ?_ (add_le_add le_rfl (sum_le_sum fun p h => both (hs p h) D))
  rw [mass,kept,sum_filter,sum_comm (s := S),← sum_add_distrib]
  apply sum_le_sum
  intro x hx
  have hw : 0 ≤ wt x := by unfold wt; positivity
  split
  · exact le_add_of_nonneg_right (sum_nonneg fun _ _ => add_nonneg
      (ite_nonneg hw le_rfl) (ite_nonneg hw le_rfl))
  next h =>
    obtain ⟨p,hp,ho⟩ := not_subset.mp h
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hr : r ≤ p := le_of_not_gt fun h => ho (mem_filter.mpr ⟨mem_range.mpr h,hpr⟩)
    have hd := Nat.dvd_of_mem_primeFactors hp
    have hm := mem_product.mp (mem_filter.mp hx).1
    have ht := Nat.mul_pos (show 0 < x.1 from (mem_Icc.mp hm.1).1)
      (show 0 < x.2 from (mem_Icc.mp hm.2).1)
    have hS := hc p hpr hr ((Nat.le_of_dvd ht hd).trans (mem_filter.mp hx).2)
    rw [zero_add]
    refine le_trans ?_ (single_le_sum (fun q _ => add_nonneg
      (ite_nonneg hw le_rfl) (ite_nonneg hw le_rfl)) hS)
    rcases hpr.dvd_mul.mp hd with h1 | h2
    · rw [ite_eq_left h1]
      exact le_add_of_nonneg_right (ite_nonneg hw le_rfl)
    · rw [ite_eq_left h2]
      exact le_add_of_nonneg_left (ite_nonneg hw le_rfl)

private def cut (N : ℕ) (a : ℝ) := (⌊exp (a * log N)⌋₊).primesLE
private theorem cut_mem {p : ℕ} {a : ℝ} (hp : p.Prime) :
    p ∈ cut N a ↔ log p ≤ a * log N := by
  rw [cut,Nat.mem_primesLE, and_iff_left hp, Nat.le_floor_iff (exp_pos _).le,
    log_le_iff_le_exp (show (0:ℝ) < p by exact_mod_cast hp.pos)]

private abbrev d0 (N : ℕ) := Cut.z N 0.48999

private def tail (N : ℕ) (x : ℝ) :=
  ∑ p ∈ cut N 0.49 \ cut N x, 2 * harmonicPairs (d0 N / p) / p

private theorem band (hn : threshold ≤ N) (x y : ℝ) (hx : 0 < x)
    (hxy : x ≤ y) (hy : y ≤ 0.49) :
    tail N x ≤ ((0.49-x)^2 / x * (y-x+0.000000001)) * (log N)^2 + tail N y := by
  have ht := K15.huge hn
  have hl : 0 < log N := by linarith only [ht]
  have mono : Monotone (cut N) := fun _ _ h => Nat.primesLE_mono
    (Nat.floor_mono (exp_le_exp.mpr (mul_le_mul_of_nonneg_right h hl.le)))
  have hΔ : 0 ≤ 0.49-x := sub_nonneg.mpr (hxy.trans hy)
  rw [← sub_le_iff_le_add,tail,tail,sum_sdiff_eq_sub (mono (hxy.trans hy)),
    sum_sdiff_eq_sub (mono hy),sub_sub_sub_cancel_left,← sum_sdiff_eq_sub (mono hxy)]
  have hs : (∑ p ∈ cut N y \ cut N x, log p / (p:ℝ)) ≤ (y-x+0.000000001)*log N := by
    rw [sum_sdiff_eq_sub (mono hxy)]
    change M50.F (y*log N) - M50.F (x*log N) ≤ _
    have hy' := hx.trans_le hxy
    linarith only [ht, (M59.F_bounds_five (mul_pos hy' hl).le).2,
      (M59.F_bounds_five (mul_pos hx hl).le).1]
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left hs
    (by positivity : 0 ≤ (0.49-x)^2 / x * log N)).trans_eq (by ring))
  rw [mul_sum]
  refine sum_le_sum fun p hp => ?_
  obtain ⟨hm,ho⟩ := mem_sdiff.mp hp
  have hpr := Nat.prime_of_mem_primesLE hm
  have hp' : (0:ℝ) < p := by exact_mod_cast hpr.pos
  have hlp : x * log N < log p := lt_of_not_ge (mt (cut_mem hpr).mpr ho)
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ hp'.le
  by_cases h : p ≤ d0 N
  · have hd : 0 < (d0 N:ℝ) := by exact_mod_cast hpr.pos.trans_le h
    have hh : 0 < (↑(d0 N / p) : ℝ) := by exact_mod_cast Nat.div_pos h hpr.pos
    have hq := log_le_log hh (Nat.cast_div_le (m := d0 N) (n := p) (α := ℝ))
    rw [log_div hd.ne' hp'.ne'] at hq
    have htop : log (d0 N / p : ℕ) + 2 ≤ (0.49-x)*log N := by
      have hD : log (d0 N) ≤ 0.48999 * log N + 1 :=
        (R51.log_z hn (by norm_num : (0.01:ℝ) ≤ 0.48999)).2
      linarith only [hq,ht,hD,hlp]
    have h0 : 0 ≤ log (d0 N / p : ℕ) := log_nonneg (by exact_mod_cast Nat.div_pos h hpr.pos)
    refine (harmonic_upper _).trans ((pow_le_pow_left₀ (by positivity) htop 2).trans ?_)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hlp.le (by positivity))
    apply le_of_eq
    field_simp
  · rw [Nat.div_eq_of_lt (lt_of_not_ge h), show harmonicPairs 0 = 0 by simp [harmonicPairs,pairs],
      mul_zero]
    have hlog := (mul_pos hx hl).trans hlp
    positivity

/-- A logarithmic large-prime partition with upper endpoints for the remaining mass. -/
private theorem total_loss (hn : threshold ≤ N) :
    tail N 0.15999 ≤ 0.056169 * (log N)^2 := by
  have h0 : tail N 0.49 = 0 := by simp [tail]
  linarith only [h0,sq_nonneg (log N),
    band hn 0.15999 0.1703028125 (by norm_num) (by norm_num) (by norm_num),
    band hn 0.1703028125 0.180615625 (by norm_num) (by norm_num) (by norm_num),
    band hn 0.180615625 0.1909284375 (by norm_num) (by norm_num) (by norm_num),
    band hn 0.1909284375 0.20124125 (by norm_num) (by norm_num) (by norm_num),
    band hn 0.20124125 0.2115540625 (by norm_num) (by norm_num) (by norm_num),
    band hn 0.2115540625 0.221866875 (by norm_num) (by norm_num) (by norm_num),
    band hn 0.221866875 0.2321796875 (by norm_num) (by norm_num) (by norm_num),
    band hn 0.2321796875 0.2424925 (by norm_num) (by norm_num) (by norm_num),
    band hn 0.2424925 0.2528053125 (by norm_num) (by norm_num) (by norm_num),
    band hn 0.2528053125 0.263118125 (by norm_num) (by norm_num) (by norm_num),
    band hn 0.263118125 0.2734309375 (by norm_num) (by norm_num) (by norm_num),
    band hn 0.2734309375 0.28374375 (by norm_num) (by norm_num) (by norm_num),
    band hn 0.28374375 0.2940565625 (by norm_num) (by norm_num) (by norm_num),
    band hn 0.2940565625 0.304369375 (by norm_num) (by norm_num) (by norm_num),
    band hn 0.304369375 0.3146821875 (by norm_num) (by norm_num) (by norm_num),
    band hn 0.3146821875 0.324995 (by norm_num) (by norm_num) (by norm_num),
    band hn 0.324995 0.3353078125 (by norm_num) (by norm_num) (by norm_num),
    band hn 0.3353078125 0.345620625 (by norm_num) (by norm_num) (by norm_num),
    band hn 0.345620625 0.3559334375 (by norm_num) (by norm_num) (by norm_num),
    band hn 0.3559334375 0.36624625 (by norm_num) (by norm_num) (by norm_num),
    band hn 0.36624625 0.3765590625 (by norm_num) (by norm_num) (by norm_num),
    band hn 0.3765590625 0.386871875 (by norm_num) (by norm_num) (by norm_num),
    band hn 0.386871875 0.3971846875 (by norm_num) (by norm_num) (by norm_num),
    band hn 0.3971846875 0.4074975 (by norm_num) (by norm_num) (by norm_num),
    band hn 0.4074975 0.4178103125 (by norm_num) (by norm_num) (by norm_num),
    band hn 0.4178103125 0.428123125 (by norm_num) (by norm_num) (by norm_num),
    band hn 0.428123125 0.4384359375 (by norm_num) (by norm_num) (by norm_num),
    band hn 0.4384359375 0.44874875 (by norm_num) (by norm_num) (by norm_num),
    band hn 0.44874875 0.4590615625 (by norm_num) (by norm_num) (by norm_num),
    band hn 0.4590615625 0.469374375 (by norm_num) (by norm_num) (by norm_num),
    band hn 0.469374375 0.4796871875 (by norm_num) (by norm_num) (by norm_num),
    band hn 0.4796871875 0.49000 (by norm_num) (by norm_num) (by norm_num)]

/-- Harmonic lower bound at a level exceeding the smoothness cutoff. -/
theorem mass_lower (hn : threshold ≤ N) (he : Even N) :
    (log N)^2 ≤ 31.409 * CN N * G N (Cut.high N) (M68.limit N) := by
  let d := d0 N
  let r := Cut.high N
  have hN : 0 < N := lt_trans (by decide) (above hn)
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hd : 3 ≤ d := R51.three_le_z hn (by norm_num)
  have hd' : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hlog : 0.48999 * log N ≤ log d ∧ log d ≤ 0.48999 * log N + 1 :=
    R51.log_z hn (by norm_num)
  have hl := K15.huge hn
  have hz : 0.16 * log N ≤ log r :=
    (R51.log_z hn (by norm_num : (0.01:ℝ) ≤ 0.16)).1
  have hr : 3 ≤ r := R51.three_le_z hn (by norm_num : (0.01:ℝ) ≤ 0.16)
  have hr' : 0 < (r:ℝ) := by exact_mod_cast (show 0 < r by omega)
  have hfront : front ⊆ primes r := by
    have h : 97 < r := by
      have hh : log (97 : ℝ) < log r := by
        linarith only [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 97), hz, hl]
      exact_mod_cast (log_lt_log_iff (by norm_num) hr').mp hh
    have hu : ∀ p ∈ front, p ≤ 97 := by decide +kernel
    exact fun p hp => mem_filter.mpr
      ⟨mem_range.mpr ((hu p hp).trans_lt h), (front_primes p hp).1⟩
  have hprod : modulus front * d ≤ M68.limit N := by
    have hm : 1 ≤ modulus front ∧ modulus front ≤ 10^40 := by decide +kernel
    have hm' : (0 : ℝ) < modulus front := by exact_mod_cast hm.1
    have hmu := log_le_sub_one_of_pos hm'
    have hmax : (modulus front : ℝ) ≤ 10^40 := by exact_mod_cast hm.2
    apply Nat.le_floor
    rw [Nat.cast_mul, ← log_le_log_iff (mul_pos hm' hd') (rpow_pos_of_pos hN' _),
      log_mul hm'.ne' hd'.ne', log_rpow hN']
    linarith only [hl, hlog.2, hmu, hmax]
  have hpair : harmonicPairs d ≤ mass r d + tail N 0.15999 := by
    refine loss _ (fun _ h => Nat.prime_of_mem_primesLE (mem_sdiff.mp h).1) ?_
    intro p hp h1 h2
    have hp' : (0:ℝ) < p := by exact_mod_cast hp.pos
    refine mem_sdiff.mpr ⟨(cut_mem hp).mpr ?_, fun h => ?_⟩
    · linarith only [log_le_log hp' (Nat.cast_le.mpr h2), hlog.2, hl]
    · linarith only [log_le_log hr' (Nat.cast_le.mpr h1), hz, hl, (cut_mem hp).mp h]
  have hx : 0 ≤ 0.48999 * log N := by linarith only [hl]
  linarith only [hpair, total_loss hn, J18a.harmonic_lower (by omega : 1 ≤ d),
    kept_le hN.ne' he hfront hprod, pow_le_pow_left₀ hx hlog.1 2, sq_nonneg (log N)]

theorem wide (hn : threshold ≤ N) (he : Even N) :
    ((K05.base N (Cut.high N)).card : ℝ) ≤ 31.41 * H N := by
  have hd : 1 ≤ M68.limit N := le_trans (by decide) (M68.limit_bounds hn).1
  exact (R54.base_upper hn he hd (R51.z_le hn (by norm_num : (0.01:ℝ) ≤ 0.16)
    (by norm_num)) (mass_lower hn he) (M68.endpoint hn he (Cut.high N))).trans
      (mul_le_mul_of_nonneg_right (by norm_num) (P13.hpos (above hn)).le)

open Thin Tables Angle Pricing

/-- Only the residual ranks three and four enter the angular charge. -/
theorem angular (hn : threshold ≤ N) (he : Even N) :
    term N 3 0 + term N 3 1 + term N 4 1 + 18 * (OffDiagonal.count N : ℝ) +
      3.0566037 * (piece N 4 1).card + 3.1698113 * (G17.inside N).card ≤ 1030.4 * H N := by
  rw [F07.term_3_0, ← G17.cost_partition hn]
  have h : (OffDiagonal.count N:ℝ) ≤ Sector.highB N := Nat.cast_le.mpr (OffDiagonal.sandwich hn).1
  have hu : ((Angle.live N).card:ℝ) + (Cut.dead N).card ≤ (V20.survivors N).card :=
    by exact_mod_cast Shared.union_le hn
  have hs : ((angles N).card:ℝ) ≤ (Angle.live N).card := Nat.cast_le.mpr
    (card_le_card (filter_subset _ _))
  linarith only [h,hu,hs,G17.cost_le_effective hn,wide hn he,Concentration.survivors hn he,
    R56.highB_le hn,P13.hpos (above hn)]

/-- Count the off-diagonal sector once, inside the same upper sieve. -/
theorem active24 (hn : threshold ≤ N) (he : Even N) :
    Top.total N + 18 * (OffDiagonal.count N : ℝ) ≤ 1617.7 * H N := by
  have hc : (∑ r ∈ latePrimes N, S14.count N r) ≤ 128.297 * H N := by
    refine (sum_le_sum fun _ hr => S14.row_upper hn he hr).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (T12.price_mass hn) (P13.hpos (above hn)).le)
    rw [sum_mul]
    exact sum_le_sum fun _ _ => (div_mul_eq_mul_div _ _ _).ge
  have hb : (OffDiagonal.count N : ℝ) ≤ Sector.highB N :=
    Nat.cast_le.mpr (OffDiagonal.sandwich hn).1
  linarith only [T12.aggregate hn,hc,hb,R56.highB_le hn,wide hn he,P13.hpos (above hn)]

theorem active24_sum (hn : threshold ≤ N) (he : Even N) :
    (∑ i ∈ Ico 3 8, reduced N (charge N) i) +
      (∑ i ∈ range 19, ∑ q ∈ live N, charge N i (N-q)) +
      18 * (OffDiagonal.count N : ℝ) ≤ 1617.7 * H N := by
  rw [V19.payment_eq_three]
  have h := Five.total_eq N
  unfold Five.total Five.fees at h
  rw [sub_left_inj] at h
  rw [h]
  exact active24 hn he
end Article169.BL15
