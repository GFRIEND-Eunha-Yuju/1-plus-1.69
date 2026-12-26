import Article169.Band
import Article169.F19
import Article169.F11

/-! The one-residue Selberg main term for the two cutoffs in Band.form. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
open scoped Classical
namespace Article169.G19
open Finset Sift Thin F11 Y05 Z13

variable {N D q : ℕ} {s t : Finset ℕ}

def early (N : ℕ) := eligible N (primes (Cut.low N))
def late (N : ℕ) := eligible N (latePrimes N)

/-- Remove primes dividing N before forming the one-residue Selberg denominator. -/
def support (N D : ℕ) :=
  (Y15.family (Cut.low N) D).filter fun s => s ⊆ early N

def weights (N D : ℕ) (s : Finset ℕ) : ℝ :=
  if s ∈ support N D then lambda (support N D) s else 0

private theorem down (N D : ℕ) :
    ∀ s ∈ support N D, ∀ t ⊆ s, t ∈ support N D := by
  intro s hs t ht
  obtain ⟨h,h'⟩ := mem_filter.mp hs
  exact mem_filter.mpr ⟨Y15.downward _ _ s h t ht, ht.trans h'⟩

private theorem empty_mem (N : ℕ) (hd : 1 ≤ D) : ∅ ∈ support N D :=
  mem_filter.mpr ⟨Y15.empty_mem _ hd, empty_subset _⟩

private theorem early_rate (he : Even N) (hq : q ∈ early N) : 0 < a q ∧ a q < 1 := by
  obtain ⟨hp,hnd⟩ := mem_filter.mp hq
  have h : (2 : ℝ) < q := by
    exact_mod_cast (mem_filter.mp hp).2.two_le.lt_of_ne
      (fun e => hnd (e ▸ even_iff_two_dvd.mp he))
  unfold a
  exact ⟨div_pos zero_lt_one (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩

private theorem bounds (he : Even N) :
    ∀ s ∈ support N D, ∀ q ∈ s, 0 < a q ∧ a q < 1 :=
  fun _ hs _ hq => early_rate he ((mem_filter.mp hs).2 hq)

theorem weights_empty (he : Even N) (hd : 1 ≤ D) : weights N D ∅ = 1 := by
  rw [weights, ite_eq_left (empty_mem N hd)]
  exact coeff_empty (empty_mem N hd) (bounds he)

theorem weights_le (he : Even N) (D : ℕ) (s : Finset ℕ) : |weights N D s| ≤ 1 := by
  unfold weights
  split
  · exact coeff_le (down N D) (bounds he) (by assumption)
  · norm_num

/-- Apply the quadratic coefficients to a function of the union support. -/
def quad (N D : ℕ) (f : Finset ℕ → ℝ) :=
  ∑ s ∈ support N D, ∑ t ∈ support N D,
    lambda (support N D) s * lambda (support N D) t * f (s ∪ t)

def energy (N D q : ℕ) :=
  a q * (∑ u ∈ F19.edge (support N D) q, g a u) / G (support N D) ^ 2

theorem base (he : Even N) (hd : 1 ≤ D) :
    quad N D (rho a) = 1 / G (support N D) :=
  exact_main (empty_mem N hd) (down N D) (bounds he)

/-- The missing extensions are exactly the divisors crossing the level. -/
theorem edge_iff (hq : q ∈ early N) :
    s ∈ F19.edge (support N D) q ↔ s ∈ support N D ∧ q ∉ s ∧ D < q * modulus s := by
  rw [F19.edge, mem_filter]
  refine and_congr_right fun hs => ?_
  by_cases h : q ∈ s
  · simp [h,hs]
  have e : modulus (insert q s) = q * modulus s := prod_insert h
  have ht : insert q s ⊆ early N := insert_subset_iff.mpr ⟨hq, (mem_filter.mp hs).2⟩
  have hp : insert q s ⊆ primes (Cut.low N) := ht.trans (filter_subset _ _)
  refine ⟨fun ho => ⟨h, lt_of_not_ge fun hv => ho (mem_filter.mpr
    ⟨Y15.mem_family.mpr ⟨hp,e.trans_le hv⟩,ht⟩)⟩, ?_⟩
  exact fun hh hm => hh.2.not_ge (e.symm.trans_le (Y15.mem_family.mp (mem_filter.mp hm).1).2)

theorem early_mark (he : Even N) (hq : q ∈ early N) (D : ℕ) :
    quad N D (fun u => rho a (insert q u)) = energy N D q :=
  F19.marked_diagonal (down N D) (bounds he) (early_rate he hq)

theorem late_mark (he : Even N) (hd : 1 ≤ D) (hq : q ∈ late N) :
    quad N D (fun u => rho a (insert q u)) = a q * (1 / G (support N D)) := by
  have hn := (mem_sdiff.mp (mem_filter.mp hq).1).2
  rw [← base he hd, quad, quad, mul_sum]
  refine sum_congr rfl fun s hs => ?_
  rw [mul_sum]
  refine sum_congr rfl fun t ht => ?_
  have hu : q ∉ s ∪ t := fun h => hn (union_subset
    (Y15.allowed (mem_filter.mp hs).1) (Y15.allowed (mem_filter.mp ht).1) h)
  rw [rho, prod_insert hu, mul_left_comm]
  rfl

/-- The late tariff b is arbitrary. Each early hit costs exactly 18. -/
def priced (N : ℕ) (b : ℕ → ℝ) (f : Finset ℕ → ℝ) (u : Finset ℕ) :=
  18 * f u - ∑ q ∈ early N, 18 * f (insert q u) -
    ∑ q ∈ late N, b q * f (insert q u)

private theorem quad_marks (N D : ℕ) (L : Finset ℕ) (b : ℕ → ℝ) (f : Finset ℕ → ℝ) :
    quad N D (fun u => ∑ q ∈ L, b q * f (insert q u)) =
      ∑ q ∈ L, b q * quad N D (fun u => f (insert q u)) := by
  unfold quad
  simp only [mul_sum]
  conv_lhs => arg 2; ext; rw [sum_comm]
  rw [sum_comm]
  exact sum_congr rfl fun q _ => sum_congr rfl fun s _ => sum_congr rfl fun t _ =>
    mul_left_comm _ _ _

def coefficient (N : ℕ) (b : ℕ → ℝ) := 18 - ∑ q ∈ late N, b q * a q

theorem expected (he : Even N) (hd : 1 ≤ D) (b : ℕ → ℝ) :
    quad N D (priced N b (rho a)) =
      coefficient N b / G (support N D) - 18 * ∑ q ∈ early N, energy N D q := by
  have h : quad N D (priced N b (rho a)) = 18 * quad N D (rho a) -
      quad N D (fun u => ∑ q ∈ early N, 18 * rho a (insert q u)) -
      quad N D (fun u => ∑ q ∈ late N, b q * rho a (insert q u)) := by
    simp only [quad, priced, mul_sub, sum_sub_distrib, mul_sum]
    simp only [mul_left_comm (18 : ℝ)]
  rw [h, base he hd, quad_marks, quad_marks]
  have h₁ := sum_congr (s₁ := early N) rfl (fun q hq =>
    congrArg ((18 : ℝ) * ·) (early_mark he hq D))
  have h₂ := sum_congr (s₁ := late N) rfl (fun q hq =>
    congrArg (b q * ·) (late_mark he hd hq))
  rw [h₁, h₂, ← mul_sum, coefficient]
  simp_rw [← mul_assoc, ← sum_mul]
  ring

def observed (N : ℕ) (u : Finset ℕ) := M70.count N (modulus u)

def error (N : ℕ) (M : ℝ) (u : Finset ℕ) := observed N u - M * rho a u

theorem error_eq (N : ℕ) (M : ℝ) (hs : ∀ p ∈ s, Nat.Prime p) :
    error N M s = M70.remainderAP N (modulus s) M := by
  rw [error, rho_eq hs, mul_one_div]
  rfl

private theorem marks_eq {L : Finset ℕ} (hp : ∀ p ∈ L, Nat.Prime p)
    (hs : ∀ p ∈ s, Nat.Prime p) (N : ℕ) :
    (∑ q ∈ L, Band.tariff N q * ap N (fun _ => 1) (Nat.lcm q (modulus s))) =
      ∑ q ∈ eligible N L, Band.tariff N q * observed N (insert q s) := by
  have hsub : eligible N L ⊆ L := filter_subset _ _
  rw [← sum_subset hsub (by
    intro q hq ho
    have hzero : ap N (fun _ => 1) (Nat.lcm q (modulus s)) = 0 := by
      rw [V07.ap_eq_sum_dvd]
      refine sum_eq_zero fun p h => ite_eq_right fun hd => ?_
      exact ho (mem_filter.mpr ⟨hq,not_dvd_of_hit h (hp q hq) (Nat.lcm_dvd_iff.mp hd).1⟩)
    rw [hzero, mul_zero])]
  refine sum_congr rfl fun q hq => ?_
  have hq' : ∀ p ∈ ({q} : Finset ℕ), Nat.Prime p := by simpa using hp q (hsub hq)
  have e : Nat.lcm q (modulus s) = modulus (insert q s) := by
    simpa only [modulus, prod_singleton, singleton_union] using V07.lcm_modulus_union hq' hs
  rw [e]
  rfl

theorem entry_eq (hn : 0 < N) (hs : ∀ p ∈ s, Nat.Prime p) :
    Band.entry N (modulus s) = priced N (Band.tariff N) (observed N) s := by
  have hdis : Disjoint (primes (Cut.low N)) (latePrimes N) :=
    disjoint_left.mpr fun _ h k => (mem_sdiff.mp k).2 h
  have hp : ∀ p ∈ primes (Cut.low N), Nat.Prime p := fun _ h => (mem_filter.mp h).2
  have hl : ∀ p ∈ latePrimes N, Nat.Prime p := fun _ h => (mem_filter.mp (mem_sdiff.mp h).1).2
  have he : (∑ q ∈ early N, Band.tariff N q * observed N (insert q s)) =
      ∑ q ∈ early N, 18 * observed N (insert q s) := by
    refine sum_congr rfl fun q hq => ?_
    rw [Band.tariff, ite_eq_left (mem_range.mp (mem_filter.mp (mem_filter.mp hq).1).1)]
  rw [Band.entry, ← prime_split hn, sum_union hdis, marks_eq hp hs, marks_eq hl hs,
    ← sub_sub, priced, ← he]
  rfl

/-- Extension by zero embeds the restricted Selberg family in the full Band form. -/
theorem form_eq (hn : 0 < N) (D : ℕ) :
    Band.form N D (weights N D) = quad N D (priced N (Band.tariff N) (observed N)) := by
  have hsub : support N D ⊆ Y15.family (Cut.low N) D := filter_subset _ _
  rw [Band.form, ← sum_subset hsub (by intro s _ hs; simp [weights, hs])]
  refine sum_congr rfl fun s hs => ?_
  rw [← sum_subset hsub (by intro t _ ht; simp [weights, ht])]
  refine sum_congr rfl fun t ht => ?_
  have hp : ∀ p ∈ s, Nat.Prime p := fun _ h => Y15.all_prime (hsub hs) h
  have hq : ∀ p ∈ t, Nat.Prime p := fun _ h => Y15.all_prime (hsub ht) h
  rw [weights, weights, ite_eq_left hs, ite_eq_left ht, V07.lcm_modulus_union hp hq,
    entry_eq hn (fun p h => (mem_union.mp h).elim (hp p) (hq p))]

/-- Signed AP remainders have the same tariff and divisor coefficients as the data. -/
def remainder (N D : ℕ) (M : ℝ) := quad N D (priced N (Band.tariff N) (error N M))

theorem form_split (hn : 0 < N) (he : Even N) (hd : 1 ≤ D) (M : ℝ) :
    Band.form N D (weights N D) =
      M * (coefficient N (Band.tariff N) / G (support N D) -
        18 * ∑ q ∈ early N, energy N D q) + remainder N D M := by
  rw [form_eq hn, ← expected he hd, remainder]
  have e (u : Finset ℕ) : priced N (Band.tariff N) (error N M) u =
      priced N (Band.tariff N) (observed N) u -
        M * priced N (Band.tariff N) (rho a) u := by
    simp only [priced, error, mul_sub, sum_sub_distrib, mul_sum, mul_left_comm M]
    ring
  simp only [quad, e, mul_sub, sum_sub_distrib, mul_sum, mul_left_comm M]
  ring

/-- Pair each interior support lacking q with its extension by q. -/
theorem energy_eq (he : Even N) (hq : q ∈ early N) (D : ℕ) :
    energy N D q = (a q * G (support N D) -
      ∑ u ∈ support N D with q ∈ u, g a u) / G (support N D) ^ 2 := by
  let T := support N D
  let I := T.filter fun u => q ∉ u ∧ insert q u ∈ T
  let J := T.filter fun u => q ∈ u
  have pair : a q * (∑ u ∈ I, g a u) = (1 - a q) * ∑ v ∈ J, g a v := by
    rw [mul_sum, mul_sum]
    refine sum_bij (fun u _ => insert q u) ?_ ?_ ?_ ?_
    · exact fun u hu => mem_filter.mpr ⟨(mem_filter.mp hu).2.2, mem_insert_self _ _⟩
    · intro u hu v hv e
      simpa only [erase_insert (mem_filter.mp hu).2.1, erase_insert (mem_filter.mp hv).2.1]
        using congrArg (fun t : Finset ℕ => t.erase q) e
    · intro v hv
      obtain ⟨ht,hv⟩ := mem_filter.mp hv
      exact ⟨v.erase q, mem_filter.mpr ⟨down N D v ht _ (erase_subset _ _),
        notMem_erase _ _, by rwa [insert_erase hv]⟩, insert_erase hv⟩
    · intro u hu
      have h := sub_pos.mpr (early_rate he hq).2
      rw [g, g, prod_insert (mem_filter.mp hu).2.1, ← mul_assoc, mul_div_cancel₀ _ h.ne']
  have part : (∑ u ∈ F19.edge T q, g a u) + (∑ u ∈ I, g a u) + (∑ u ∈ J, g a u) =
      G T := by
    simp only [F19.edge, I, J, G, mass, sum_filter, ← sum_add_distrib]
    refine sum_congr rfl fun u hu => ?_
    by_cases h : q ∈ u
    · simp [h, hu]
    simp only [h, not_false_eq_true, true_and, ite_false, add_zero]
    split_ifs <;> simp only [zero_add, add_zero]
  unfold energy
  refine congrArg (· / G (support N D) ^ 2) ?_
  change a q * (∑ u ∈ F19.edge T q, g a u) = a q * G T - ∑ u ∈ J, g a u
  rw [← part]
  linarith only [pair]

/-- All early marks reduce to a first moment of support cardinality. -/
theorem energy_sum (he : Even N) (D : ℕ) :
    (∑ q ∈ early N, energy N D q) =
      ((∑ q ∈ early N, a q) * G (support N D) -
        ∑ u ∈ support N D, (u.card : ℝ) * g a u) / G (support N D) ^ 2 := by
  rw [sum_congr rfl (fun q hq => energy_eq he hq D), ← sum_div, sum_sub_distrib, ← sum_mul]
  simp only [sum_filter]
  rw [sum_comm (s := early N) (t := support N D)]
  congr 2
  refine sum_congr rfl fun u hu => ?_
  have hf : (early N).filter (· ∈ u) = u := by
    ext q
    exact mem_filter.trans (and_iff_right_of_imp (fun h => (mem_filter.mp hu).2 h))
  rw [← sum_filter, hf, sum_const, nsmul_eq_mul]

theorem energy_nonneg (he : Even N) (hq : q ∈ early N) (D : ℕ) :
    0 ≤ energy N D q :=
  div_nonneg (mul_nonneg (early_rate he hq).1.le
    (sum_nonneg fun u hu => (g_pos (bounds he u (mem_filter.mp hu).1)).le)) (sq_nonneg _)

/-- The normalized correction is a deficit in the mean number of prime factors. -/
theorem form_moment (hn : 0 < N) (he : Even N) (hd : 1 ≤ D) (M : ℝ) :
    Band.form N D (weights N D) =
      M / G (support N D) * (coefficient N (Band.tariff N) -
        18 * ((∑ q ∈ early N, a q) -
          (∑ u ∈ support N D, (u.card : ℝ) * g a u) / G (support N D))) +
        remainder N D M := by
  have hg : 0 < G (support N D) := mass_pos (empty_mem N hd) (bounds he)
  rw [form_split hn he hd, energy_sum he]
  congr 1
  field_simp

end Article169.G19
