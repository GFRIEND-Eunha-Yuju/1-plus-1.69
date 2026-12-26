import Article169

/-! Exact two-form inclusion-exclusion and a harmonic comparison for the strict rows. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
open scoped Classical

namespace Article169.J18a
open Finset Real OffDiagonal Quadratic U13 Y15 Y05 Sift

variable {N D r p z : ℕ} {s t u P : Finset ℕ}

/-- The signed correction removes all test mass struck by at least one small prime. -/
def removed (N r : ℕ) (S : Finset ℕ) (v : Plan r) :=
  ∑ t ∈ S.powerset, -((-1 : ℝ)^t.card) *
    ∑ q ∈ Ioc r (N/r), if t ≠ ∅ ∧ hit N r q t then (test N r q v.family v.weight)^2 else 0

theorem removed_eq (N r : ℕ) (S : Finset ℕ) (v : Plan r) :
    removed N r S v = ∑ q ∈ Ioc r (N/r),
      if ∃ p ∈ S, p ∣ q ∨ r*q ≡ N [MOD p] then (test N r q v.family v.weight)^2 else 0 := by
  simp only [removed, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun q _ => ?_
  let T := S.filter fun p => p ∣ q ∨ r*q ≡ N [MOD p]
  have he : ∀ t ∈ S.powerset, hit N r q t ↔ t ∈ T.powerset := by
    intro t ht
    rw [mem_powerset]
    exact ⟨fun h _ hp => mem_filter.mpr ⟨mem_powerset.mp ht hp, h _ hp⟩,
      fun h _ hp => (mem_filter.mp (h hp)).2⟩
  rw [← sum_subset (show T.powerset ⊆ S.powerset from powerset_mono.mpr (filter_subset _ _))
    (by intro t ht h; simp [(he t ht).not.mpr h])]
  have hh : ∀ t ∈ T.powerset, hit N r q t :=
    fun t ht _ hp => (mem_filter.mp (mem_powerset.mp ht hp)).2
  have hm : ∅ ∈ T.powerset := mem_powerset.mpr (empty_subset _)
  have hn : T.Nonempty ↔ ∃ p ∈ S, p ∣ q ∨ r*q ≡ N [MOD p] := filter_nonempty_iff
  by_cases h : T.Nonempty
  · have hz : (∑ t ∈ T.powerset, (-1 : ℝ)^t.card) = 0 := by
      exact_mod_cast sum_powerset_neg_one_pow_card_of_nonempty h
    rw [← add_sum_erase _ _ hm] at hz ⊢
    simp only [card_empty, pow_zero, ne_eq, not_true_eq_false, false_and, ite_false, mul_zero,
      zero_add, ite_eq_left (hn.mp h)] at hz ⊢
    rw [sum_congr rfl (g := fun t => -((-1 : ℝ)^t.card) * (test N r q v.family v.weight)^2)
      (fun t ht => by rw [ite_eq_left ⟨ne_of_mem_erase ht, hh t (mem_of_mem_erase ht)⟩]),
      ← sum_mul, sum_neg_distrib, show -(∑ t ∈ T.powerset.erase ∅, (-1 : ℝ)^t.card) = 1 by
        linarith only [hz], one_mul]
  · rw [ite_eq_right (mt hn.mpr h), not_nonempty_iff_eq_empty.mp h]
    simp

theorem removed_nonneg (N r : ℕ) (S : Finset ℕ) (v : Plan r) : 0 ≤ removed N r S v := by
  rw [removed_eq]
  exact sum_nonneg fun _ _ => ite_nonneg (sq_nonneg _) le_rfl

theorem removed_mono (N r : ℕ) (v : Plan r) (h : s ⊆ t) :
    removed N r s v ≤ removed N r t v := by
  rw [removed_eq, removed_eq]
  refine sum_le_sum fun q _ => ?_
  split
  · rename_i hs
    obtain ⟨p,hp,hh⟩ := hs
    rw [ite_eq_left ⟨p,h hp,hh⟩]
  · exact ite_nonneg (sq_nonneg _) le_rfl

/-- The only exceptional prime remainder below r is the endpoint N mod r. -/
theorem row_bound (hr : r ∈ outer N) (hs : s ⊆ primes r) (v : Plan r) :
    ((Q16.Q N r).card : ℝ) + removed N r s v ≤
      form N r v.family v.weight + (if (N % r).Prime then 1 else 0) := by
  have hc := Nat.cast_le (α := ℝ) |>.mpr (card_Q_le hr (Subset.refl _))
  have hp := (mem_filter.mp (mem_filter.mp hr).1).2.pos
  simp only [primes, mem_filter, mem_range, Nat.mod_lt N hp, true_and, Nat.cast_add,
    Nat.cast_ite, Nat.cast_one, Nat.cast_zero] at hc
  suffices h : ((sifted N r (primes r)).card : ℝ) + removed N r s v ≤
      form N r v.family v.weight by
    change ((Q16.Q N r).card : ℝ) ≤ ((sifted N r (primes r)).card : ℝ) +
      (if (N % r).Prime then 1 else 0) at hc
    linarith only [h, hc]
  rw [gram, removed_eq, sifted, ← sum_boole, ← sum_add_distrib]
  refine sum_le_sum fun q _ => ?_
  split
  · rename_i h
    have hn : ¬ ∃ p ∈ s, p ∣ q ∨ r*q ≡ N [MOD p] := by
      rintro ⟨p,hp',hd⟩
      exact hd.elim (fun e => (h p (hs hp')).1 (Nat.modEq_zero_iff_dvd.mpr e)) (h p (hs hp')).2
    rw [ite_eq_right hn, add_zero, test, sum_eq_single_of_mem ∅ v.empty]
    · simp [hit, v.unit]
    intro t ht hne
    obtain ⟨p,hp'⟩ := nonempty_iff_ne_empty.mpr hne
    have hh := h p (v.allowed t ht hp')
    exact ite_eq_right fun e => (e p hp').elim
      (fun hd => hh.1 (Nat.modEq_zero_iff_dvd.mpr hd)) hh.2
  · rw [zero_add]
    split
    · exact le_rfl
    · exact sq_nonneg _

/-- The correction grows with z. All primes are taken strictly below their row. -/
def correction (N z : ℕ) :=
  ∑ r ∈ U15.rows N, ∑ q ∈ Ioc r (N/r),
    if ∃ p ∈ sievingPrimes r z, p ∣ q ∨ r*q ≡ N [MOD p] then
      (test N r q (family r (Level.cap N)) (Selberg.weight N r (Level.cap N)))^2 else 0

theorem correction_nonneg (N z : ℕ) : 0 ≤ correction N z :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => ite_nonneg (sq_nonneg _) le_rfl

theorem corrected_price (hn : threshold ≤ N) (he : Even N) (z : ℕ) :
    (count N : ℝ) + correction N z ≤ Selberg.price N (Level.cap N) + 2 * (H N / 10^100) := by
  let v := Selberg.plan he (Level.pos hn)
  have h : (count N : ℝ) + correction N z ≤ total N v + H N / 10^100 := by
    rw [U15.count_eq, Nat.cast_sum, correction, ← sum_add_distrib]
    refine le_trans ?_ (add_le_add le_rfl (Quadratic.rows_card hn))
    rw [total, show ((U15.rows N).card : ℝ) = ∑ _ ∈ U15.rows N, (1 : ℝ) by simp,
      ← sum_add_distrib]
    refine sum_le_sum fun r hr => ?_
    have hh := row_bound (mem_filter.mp hr).1 (s := sievingPrimes r z) (filter_subset _ _) (v r)
    rw [removed_eq] at hh
    exact hh.trans (add_le_add le_rfl (by split <;> norm_num))
  have ht := X05.total_le N v
  unfold v at ht
  simp_rw [Selberg.exact_main he (Level.pos hn)] at ht
  rw [sum_add_distrib] at ht
  have hs := J05.sum_sq hn (w := Selberg.norm N (Level.cap N))
    (fun r _ => J05.norm_bound hn he (Level.pos hn) (Level.cap_le N) r)
  change total N v ≤ Selberg.price N (Level.cap N) +
    ∑ r ∈ U15.rows N, Selberg.norm N (Level.cap N) r ^ 2 at ht
  linarith only [hs, ht, h]

/-- Harmonic mass of ordered pairs up to the product cutoff. -/
def pairs (D : ℕ) := (Icc 1 D ×ˢ Icc 1 D).filter fun x => x.1 * x.2 ≤ D

def harmonicPairs (D : ℕ) :=
  ∑ x ∈ pairs D, (x.1 : ℝ)⁻¹ * (x.2 : ℝ)⁻¹

private theorem inner (hD : 1 ≤ D) {m : ℕ} (hm : 1 ≤ m) :
    log D - log m ≤ ∑ n ∈ Icc 1 (D/m), (n : ℝ)⁻¹ := by
  have h1 : (0 : ℝ) < m := by exact_mod_cast hm
  have h2 : (0 : ℝ) < D := by exact_mod_cast hD
  rw [← log_div h2.ne' h1.ne']
  have h : (D : ℝ) / m ≤ ↑(D / m : ℕ) + 1 := by
    rw [div_le_iff₀ h1]
    have hu : D < (D / m + 1) * m := (Nat.div_lt_iff_lt_mul (show 0 < m from hm)).mp (by omega)
    exact_mod_cast hu.le
  refine (log_le_log (div_pos h2 h1) h).trans ?_
  simpa only [Nat.cast_add, Nat.cast_one, harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] using
    log_add_one_le_harmonic (D/m)

/-- Telescoping squared logarithms keeps the leading coefficient one half. -/
theorem harmonic_lower (hD : 1 ≤ D) : (log D)^2 ≤ 2 * harmonicPairs D := by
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
  have ht (k : ℕ) (hk : k ≤ D) :
      (log D)^2 - (log D - log (↑(k+1) : ℝ))^2 ≤ 2 * ∑ m ∈ Icc 1 k, f m := by
    induction k with
    | zero => simp
    | succ k ih =>
      have ha : (0 : ℝ) < ↑(k+1 : ℕ) := by positivity
      have hb : log (↑(k+1 : ℕ) : ℝ) ≤ log D := log_le_log ha (by exact_mod_cast hk)
      have hc := log_le_sub_one_of_pos (show (0 : ℝ) < (↑(k+2 : ℕ) : ℝ) / ↑(k+1 : ℕ) by positivity)
      rw [log_div (by positivity) ha.ne', show (↑(k+2 : ℕ) : ℝ) / ↑(k+1 : ℕ) - 1 =
        (↑(k+1 : ℕ) : ℝ)⁻¹ by rw [show (↑(k+2 : ℕ) : ℝ) = ↑(k+1 : ℕ) + (1 : ℝ) by push_cast; ring]
                              field_simp
                              ring] at hc
      rw [sum_Icc_succ_top (by omega : 1 ≤ k+1)]
      have h1 : (↑(k+1 : ℕ) : ℝ)⁻¹ * (log D - log (↑(k+1 : ℕ) : ℝ)) ≤ f (k+1) :=
        mul_le_mul_of_nonneg_left (inner hD (by omega : 1 ≤ k+1)) (by positivity)
      linarith only [ih (by omega), h1, mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr hb),
        sq_nonneg (log (↑(k+2 : ℕ) : ℝ) - log (↑(k+1 : ℕ) : ℝ))]
  have h := ht (D-1) (by omega)
  rw [Nat.sub_add_cancel hD, sub_self, zero_pow (by decide : 2 ≠ 0), sub_zero] at h
  rw [he]
  exact h.trans (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg
    (Icc_subset_Icc le_rfl (Nat.sub_le _ _)) (fun i _ _ => by unfold f; positivity)) (by norm_num))

/-- Euler factor for the primes allowed to divide a cofactor freely. -/
def F (s : Finset ℕ) := ∏ p ∈ s, X02.factor p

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

private theorem key_mem {A : Finset ℕ} (hPA : P ⊆ A) (hr : D < r)
    {x : ℕ × ℕ} (hx : x ∈ pairs D) :
    key P A x ∈ (rest P r D).sigma powerset := by
  obtain ⟨hh, hle⟩ := mem_filter.mp hx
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
  · intro p hp
    exact mem_filter.mpr ⟨mem_range.mpr ((Nat.le_of_dvd h0 (Nat.dvd_of_mem_primeFactors
      (sub hp))).trans_lt (hle.trans_lt hr)), Nat.prime_of_mem_primeFactors (sub hp)⟩
  · refine disjoint_left.mpr fun p hp hp' => ?_
    exact (mem_union.mp hp).elim (fun h => (mem_sdiff.mp h).2 hp')
      (fun h => (mem_sdiff.mp h).2 (hPA hp'))

private def left (A : Finset ℕ) (p : ℕ) :=
  (p : ℝ)⁻¹ * X02.factor p * (if p ∈ A then 1 else X02.factor p)

private def right (A : Finset ℕ) (p : ℕ) :=
  (p : ℝ)⁻¹ * (if p ∈ A then 0 else X02.factor p)

private theorem fiber {A : Finset ℕ} (hp : ∀ p ∈ P, p.Prime) (ha : ∀ p ∈ A, p.Prime)
    (hu : u ∈ rest P r D) (hs : s ⊆ u) :
    (∑ x ∈ pairs D with key P A x = ⟨u,s⟩, (x.1 : ℝ)⁻¹ * (x.2 : ℝ)⁻¹) ≤
      F P * F A * ((∏ p ∈ s, left A p) * ∏ p ∈ u \ s, right A p) := by
  have hu' : ∀ p ∈ u, p.Prime := fun _ h => all_prime (mem_filter.mp hu).1 h
  have hs' : ∀ p ∈ s, p.Prime := fun _ h => hu' _ (hs h)
  have hd : Disjoint s P := (mem_filter.mp hu).2.mono_left hs
  have hm := block_le D hs' (t := s ∪ P) (fun p h => (mem_union.mp h).elim (hs' p) (hp p))
  have hn := block_le D (s := u \ s) (t := (u \ A) ∪ A)
    (fun _ h => hu' _ (mem_sdiff.mp h).1)
    (fun p h => (mem_union.mp h).elim (fun h' => hu' _ (mem_sdiff.mp h').1) (ha p))
  have hsub : (pairs D).filter (fun x => key P A x = ⟨u,s⟩) ⊆
      block D s (s ∪ P) ×ˢ block D (u \ s) ((u \ A) ∪ A) := by
    intro x hx
    obtain ⟨hx, e⟩ := mem_filter.mp hx
    obtain ⟨hm', hn'⟩ := mem_product.mp (mem_filter.mp hx).1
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
    have hz : (pairs D).filter (fun x => key P A x = ⟨u,s⟩) = ∅ := by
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

private theorem pairs_upper (hN : N ≠ 0) (he : Even N) (hr : D < r)
    (hp : ∀ p ∈ P, p.Prime) :
    harmonicPairs D ≤ F P * F (P ∪ N.primeFactors) * ∑ u ∈ rest P r D, g (a N) u := by
  let A := P ∪ N.primeFactors
  have ha : ∀ p ∈ A, p.Prime :=
    fun p h => (mem_union.mp h).elim (hp p) Nat.prime_of_mem_primeFactors
  rw [harmonicPairs, ← sum_fiberwise_of_maps_to (g := key P A)
    (fun _ h => key_mem (P := P) (A := A) subset_union_left hr h), sum_sigma, mul_sum]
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

/-- Total Selberg mass of all subsets of the small primes. -/
def boost (N : ℕ) (P : Finset ℕ) :=
  ∏ p ∈ P, (1 + a N p / (1 - a N p))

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

/-- Any finite initial set may be fully sieved before attaching the two
harmonic factors. Their product, rather than each factor, is truncated. -/
theorem mass_comparison (hN : N ≠ 0) (he : Even N) (hp : P ⊆ primes r) {d : ℕ}
    (h1 : 1 ≤ d) (hr : d < r) (hd : modulus P * d ≤ D) :
    boost N P * (log d)^2 ≤ 2 * (F P * F (P ∪ N.primeFactors)) * Selberg.G N r D := by
  have hp' : ∀ p ∈ P, p.Prime := fun _ h => (mem_filter.mp (hp h)).2
  have ha : ∀ p ∈ P ∪ N.primeFactors, p.Prime :=
    fun p h => (mem_union.mp h).elim (hp' p) Nat.prime_of_mem_primeFactors
  have hb : 0 ≤ boost N P := prod_nonneg fun p h => add_nonneg zero_le_one
    (div_nonneg (a_mem_Ioo he (hp' p h)).1.le (sub_nonneg.mpr (a_mem_Ioo he (hp' p h)).2.le))
  have ht := (harmonic_lower h1).trans (mul_le_mul_of_nonneg_left
    (pairs_upper hN he hr hp') (by norm_num))
  refine (mul_le_mul_of_nonneg_left ht hb).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (restore he hp hd)
    (mul_nonneg (by norm_num) (mul_nonneg (X02.factor_prod_nonneg hp') (X02.factor_prod_nonneg ha))))
  exact le_of_eq (by ring)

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

/-- The odd primes through 97 are restored with all their subsets. -/
def front : Finset ℕ := {3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97}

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

/-- Undo the cost of all small-prime subsets inside the integer level. -/
theorem mass_lower (hn : threshold ≤ N) (he : Even N) (hr : r ∈ U15.rows N) :
    (log N)^2 ≤ 64.73 * CN N * Selberg.G N r (Level.cap N) := by
  let d := Cut.z N 0.24899
  have hN : 0 < N := lt_trans (by decide) (above hn)
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hd : 3 ≤ d := R51.three_le_z hn (by norm_num)
  have hd' : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hlog : 0.24899 * log N ≤ log d ∧ log d ≤ 0.24899 * log N + 1 :=
    R51.log_z hn (by norm_num)
  have hl := K15.huge hn
  have hrd : d < r := by
    have hh : log d < log r := by
      linarith only [hlog.2, hl, (mem_filter.mp (mem_filter.mp hr).1).2]
    exact_mod_cast (log_lt_log_iff hd' (show (0 : ℝ) < r by exact_mod_cast
      (U15.row_prime hr).pos)).mp hh
  have hfront : front ⊆ primes r := by
    have h : 97 < d := by
      have hh : log (97 : ℝ) < log d := by
        linarith only [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 97), hlog.1, hl]
      exact_mod_cast (log_lt_log_iff (by norm_num) hd').mp hh
    have hu : ∀ p ∈ front, p ≤ 97 := by decide +kernel
    exact fun p hp => mem_filter.mpr
      ⟨mem_range.mpr ((hu p hp).trans_lt (h.trans hrd)), (front_primes p hp).1⟩
  have hprod : modulus front * d ≤ Level.cap N := by
    have hm : 1 ≤ modulus front ∧ modulus front ≤ 10^40 := by decide +kernel
    have hm' : (0 : ℝ) < modulus front := by exact_mod_cast hm.1
    have hmu := log_le_sub_one_of_pos hm'
    have hmax : (modulus front : ℝ) ≤ 10^40 := by exact_mod_cast hm.2
    apply Nat.le_floor
    rw [Nat.cast_mul, ← log_le_log_iff (mul_pos hm' hd') (rpow_pos_of_pos hN' _),
      log_mul hm'.ne' hd'.ne', log_rpow hN']
    linarith only [hl, hlog.2, hmu, hmax]
  have hb : 0 < boost N front := prod_pos fun p h => add_pos_of_pos_of_nonneg one_pos
    (div_nonneg (a_mem_Ioo he (front_primes p h).1).1.le
      (sub_nonneg.mpr (a_mem_Ioo he (front_primes p h).1).2.le))
  have hg := Selberg.G_pos he (Level.pos hn) r
  have h := (mass_comparison hN.ne' he hfront (by omega : 1 ≤ d) hrd hprod).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (front_factor hN.ne' he)
      (by norm_num : (0 : ℝ) ≤ 2)) hg.le)
  have hx : 0 ≤ 0.24899 * log N := by linarith only [hl]
  apply le_of_mul_le_mul_left _ hb
  linarith only [h, mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hlog.1 2) hb.le,
    mul_nonneg hb.le (sq_nonneg (log N))]

/-- Bound the reciprocal sum by the logarithm of the finite sieve product. -/
theorem row_mass (hn : threshold ≤ N) :
    (∑ r ∈ U15.rows N, 1 / (r : ℝ)) ≤ 0.19421 := by
  let b := Z15.bot N
  let t := Nat.sqrt N
  have hN : (0 : ℝ) < N := by exact_mod_cast (show 0 < N from lt_trans (by decide) (above hn))
  have hb : 2 ≤ b := Z15.two_le_bot hn
  have hb0 : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have hbot : 0.41175 * log N - 1 ≤ log b := by
    have h : (N : ℝ) ^ (1647/4000 : ℝ) ≤ 2 * b := by
      have h1 : (2 : ℝ) ≤ b := by exact_mod_cast hb
      have h2 : (N : ℝ) ^ (1647/4000 : ℝ) < b + 1 := Nat.lt_floor_add_one _
      linarith only [h1,h2]
    have hh := log_le_log (rpow_pos_of_pos hN _) h
    rw [log_rpow hN, log_mul (by norm_num) hb0.ne'] at hh
    linarith only [hh,log_two_lt_d9]
  let T := t.primesLE \ b.primesLE
  have sub : U15.rows N ⊆ T := by
    intro p hp
    have hpt : p ≤ t := Nat.le_sqrt.mpr (by simpa only [sq] using (mem_filter.mp hp).2.le)
    refine mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨hpt,U15.row_prime hp⟩,fun h => ?_⟩
    have hh := log_le_log (show (0 : ℝ) < p by exact_mod_cast (U15.row_prime hp).pos)
      (show (p : ℝ) ≤ Z15.bot N by exact_mod_cast Nat.le_of_mem_primesLE h)
    linarith only [hh, (mem_filter.mp (mem_filter.mp hp).1).2, Z15.log_bot_upper hn]
  refine (sum_le_sum_of_subset_of_nonneg (f := fun p : ℕ => 1 / (p : ℝ))
    sub (fun _ _ _ => by positivity)).trans ?_
  by_cases hbt : b ≤ t
  · have ht0 : (0 : ℝ) < t := by exact_mod_cast (show 0 < t by omega)
    have ht := log_le_log (by positivity) (show (t : ℝ) * t ≤ N by exact_mod_cast Nat.sqrt_le N)
    rw [log_mul ht0.ne' ht0.ne'] at ht
    have hv : 0.82349 ≤ Window.V b t := by
      by_contra! h
      have hl : 0 ≤ log t := log_natCast_nonneg t
      linarith only [mul_le_mul_of_nonneg_right h.le hl, ht, (Window.comparison hb hbt).1,
        hbot, Sector.at_tower hn]
    have h1 (p : ℕ) (hp : p ∈ T) : (2 : ℝ) < p := by
      have hh := mem_sdiff.mp hp
      have hpr := Nat.prime_of_mem_primesLE hh.1
      exact_mod_cast (show 2 < p from hb.trans_lt (lt_of_not_ge fun h =>
        hh.2 (Nat.mem_primesLE.mpr ⟨h,hpr⟩)))
    have h2 (p : ℕ) (hp : p ∈ T) : 0 < 1 - 1 / ((p : ℝ)-1) :=
      sub_pos.mpr ((div_lt_one (by linarith only [h1 p hp])).mpr (by linarith only [h1 p hp]))
    have hs : (∑ p ∈ T, 1 / (p : ℝ)) ≤ -log (Window.V b t) := by
      rw [Window.V, Q11.density, log_prod (fun p hp => (h2 p hp).ne'), ← sum_neg_distrib]
      refine sum_le_sum fun p hp => ?_
      have hp2 := h1 p hp
      refine (one_div_le_one_div_of_le (by linarith : 0 < (p : ℝ)-1)
        (sub_le_self _ zero_le_one)).trans ?_
      linarith only [log_le_sub_one_of_pos (h2 p hp)]
    refine hs.trans ((neg_le_neg (log_le_log (by norm_num) hv)).trans ?_)
    rw [← log_inv]
    apply (log_le_iff_le_exp (by norm_num)).mpr
    refine le_trans ?_ (sum_le_exp_of_nonneg (by norm_num) 7)
    norm_num [sum_range_succ, Nat.factorial]
  · have ht : T = ∅ := sdiff_eq_empty_iff_subset.mpr (Nat.primesLE_mono (le_of_not_ge hbt))
    rw [ht, sum_empty]
    norm_num

/-- The finite inclusion-exclusion formula for the full correction. -/
theorem correction_eq (hn : threshold ≤ N) (he : Even N) (z : ℕ) :
    correction N z = ∑ r ∈ U15.rows N,
      removed N r (sievingPrimes r z) (Selberg.plan he (Level.pos hn) r) := by
  refine sum_congr rfl fun r _ => ?_
  rw [removed_eq]
  rfl

/-- Adding small primes can only increase the amount removed. -/
theorem correction_mono (hn : threshold ≤ N) (he : Even N) {y z : ℕ} (hy : y ≤ z) :
    correction N y ≤ correction N z := by
  refine sum_le_sum fun r _ => ?_
  have h : sievingPrimes r y ⊆ sievingPrimes r z := by
    intro p hp
    exact mem_filter.mpr ⟨(mem_filter.mp hp).1, (mem_filter.mp hp).2.trans hy⟩
  have hs := removed_mono N r (Selberg.plan he (Level.pos hn) r) h
  rw [removed_eq, removed_eq] at hs
  exact hs

/-- The logarithmic cutoff grows with N and is not used in the endpoint allowance. -/
def cutoff (N : ℕ) := ⌊log N⌋₊

theorem front_subset (hn : threshold ≤ N) (hr : r ∈ U15.rows N) :
    front ⊆ sievingPrimes r (cutoff N) := by
  have hl : 97 ≤ cutoff N := Nat.le_floor (by
    rw [Nat.cast_ofNat]
    linarith only [Sector.at_tower hn])
  have hh : log (97 : ℝ) < log r := by
    linarith only [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 97),
      Sector.at_tower hn, (mem_filter.mp (mem_filter.mp hr).1).2]
  have hr' : 97 < r := by
    exact_mod_cast (log_lt_log_iff (by norm_num) (show (0 : ℝ) < r by exact_mod_cast
      (U15.row_prime hr).pos)).mp hh
  have hu : ∀ p ∈ front, p ≤ 97 := by decide +kernel
  exact fun p hp => mem_filter.mpr ⟨mem_filter.mpr
    ⟨mem_range.mpr ((hu p hp).trans_lt hr'), (front_primes p hp).1⟩, (hu p hp).trans hl⟩

theorem price_upper (hn : threshold ≤ N) (he : Even N) :
    Selberg.price N (Level.cap N) ≤ 12.5712133 * H N := by
  have hh := P13.hpos (above hn)
  have hN : (0 : ℝ) < N := by exact_mod_cast (show 0 < N from lt_trans (by decide) (above hn))
  have hl : 0 < log N := by linarith only [Sector.at_tower hn]
  calc
    _ ≤ 64.73 * H N * ∑ r ∈ U15.rows N, 1 / (r : ℝ) := by
      rw [mul_sum]
      refine sum_le_sum fun r hr => ?_
      have hg := Selberg.G_pos he (Level.pos hn) r
      have hp : (0 : ℝ) < r := by exact_mod_cast (U15.row_prime hr).pos
      have hlen : ((N / r - r : ℕ) : ℝ) ≤ (N : ℝ) / r :=
        (Nat.cast_le.mpr (Nat.sub_le _ _)).trans Nat.cast_div_le
      refine (div_le_div_of_nonneg_right hlen hg.le).trans ?_
      unfold H
      field_simp
      linarith only [mass_lower hn he hr]
    _ ≤ 64.73 * H N * 0.19421 := mul_le_mul_of_nonneg_left (row_mass hn) (by positivity)
    _ = _ := by ring

/-- The signed inclusion-exclusion correction is retained at every cutoff. -/
theorem count_corrected (hn : threshold ≤ N) (he : Even N) (z : ℕ) :
    (count N : ℝ) + correction N z ≤ (12.5712133 + 2/10^100) * H N := by
  linarith only [corrected_price hn he z, price_upper hn he]

theorem count_upper (hn : threshold ≤ N) (he : Even N) :
    (count N : ℝ) ≤ 12.571214 * H N := by
  linarith only [count_corrected hn he (cutoff N), correction_nonneg N (cutoff N),
    P13.hpos (above hn)]

private theorem baseline : 2.36612 ≤ Pricing.adjusted * log (500000 / 349999) := by
  have ht := sum_range_le_log_div (by norm_num : (0 : ℝ) ≤ 150001 / 849999)
    (by norm_num) 4
  rw [show (1 + 150001 / 849999) / (1 - 150001 / 849999 : ℝ) = 500000 / 349999 by norm_num] at ht
  have hl : 0.3566777 ≤ log (500000 / 349999) := by
    norm_num [sum_range_succ] at ht
    linarith only [ht]
  exact le_trans (by norm_num : (2.36612 : ℝ) ≤ 6633776680678 / 10^12 * 0.3566777)
    (mul_le_mul Pricing.rounding.2.1.le hl (by norm_num)
      (le_trans (by norm_num) Pricing.rounding.2.1.le))

/-- A finite explicit fee, with the exact signed improvement from sieving both forms. -/
theorem upper_sieved (hn : threshold ≤ N) (he : Even N) (z : ℕ) :
    Pricing.Upper N (12.5712133 + 2/10^100 - Pricing.adjusted * log (500000/349999) -
      correction N z / H N) := by
  unfold Pricing.Upper
  rw [← add_sub_assoc, add_sub_cancel, sub_mul, div_mul_cancel₀ _ (P13.hpos (above hn)).ne']
  exact le_sub_iff_add_le.mpr (count_corrected hn he z)

/-- At the growing cutoff retain the full finite correction after rounding. -/
theorem upper_growing (hn : threshold ≤ N) (he : Even N) :
    Pricing.Upper N (10.205094 - correction N (cutoff N) / H N) := by
  unfold Pricing.Upper
  rw [← add_sub_assoc, sub_mul, div_mul_cancel₀ _ (P13.hpos (above hn)).ne']
  refine le_sub_iff_add_le.mpr ((count_corrected hn he _).trans ?_)
  exact mul_le_mul_of_nonneg_right (by linarith only [baseline]) (P13.hpos (above hn)).le

/-- Uniform fee with no remaining estimate on a finite sum. -/
theorem upper (hn : threshold ≤ N) (he : Even N) : Pricing.Upper N 10.205094 := by
  unfold Pricing.Upper
  exact (count_upper hn he).trans (mul_le_mul_of_nonneg_right
    (by linarith only [baseline]) (P13.hpos (above hn)).le)

end Article169.J18a
