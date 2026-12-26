import Article169.Separated

/-! The exact late density contribution with a separate level for each prime. -/
noncomputable section
set_option autoImplicit false
namespace Article169.I09
open Separated Finset Sift Thin

variable {N D q : ℕ} {s t : Finset ℕ} {d : ℕ → ℕ}

/-- A late mark is coprime to both early supports, including at the lower endpoint. -/
theorem late_lcm (hq : q ∈ latePrimes N) (hs : s ∈ Y15.family (Cut.low N) D)
    (ht : t ∈ Y15.family (Cut.low N) D) :
    Nat.lcm q (Nat.lcm (modulus s) (modulus t)) = modulus (insert q (s ∪ t)) := by
  obtain ⟨hm, hout⟩ := mem_sdiff.mp hq
  have hpr := (mem_filter.mp hm).2
  have hlow : Cut.low N ≤ q :=
    le_of_not_gt fun h => hout (mem_filter.mpr ⟨mem_range.mpr h, hpr⟩)
  have he : (primes (Cut.low N)).filter (· < q) = primes (Cut.low N) :=
    filter_true_of_mem fun _ h => (mem_range.mp (mem_filter.mp h).1).trans_le hlow
  have hc := M70.coprime_index (s := primes (Cut.low N)) (D := D) (t := s) (u := t)
    hpr (fun _ h => (mem_filter.mp h).2) (by rw [he]; exact hs) (by rw [he]; exact ht)
  have hnot : q ∉ s ∪ t := fun h => hout (union_subset (Y15.allowed hs) (Y15.allowed ht) h)
  rw [hc.lcm_eq_mul, V07.lcm_modulus_union (fun _ h => Y15.all_prime hs h)
    (fun _ h => Y15.all_prime ht h)]
  rw [modulus, modulus, prod_insert hnot]

/-- On eligible supports the density is the marked reciprocal totient times the endpoint. -/
theorem density_mark (hq : q ∈ G19.late N) (hs : s ∈ G19.support N D)
    (ht : t ∈ G19.support N D) :
    density N (Nat.lcm q (Nat.lcm (modulus s) (modulus t))) =
      Weighted.x N * Y05.rho Z13.a (insert q (s ∪ t)) := by
  obtain ⟨hl, hnd⟩ := mem_filter.mp hq
  have hall : ∀ r ∈ insert q (s ∪ t), Nat.Prime r ∧ ¬r ∣ N := by
    intro r hr
    rcases mem_insert.mp hr with rfl | h
    · exact ⟨(mem_filter.mp (mem_sdiff.mp hl).1).2, hnd⟩
    have he := union_subset (mem_filter.mp hs).2 (mem_filter.mp ht).2 h
    exact ⟨(mem_filter.mp (mem_filter.mp he).1).2, (mem_filter.mp he).2⟩
  have hc : (modulus (insert q (s ∪ t))).Coprime N := by
    apply Nat.Coprime.symm
    exact Nat.coprime_prod_right_iff.mpr fun r h =>
      ((hall r h).1.coprime_iff_not_dvd.mpr (hall r h).2).symm
  rw [late_lcm hl (mem_filter.mp hs).1 (mem_filter.mp ht).1, density, ite_eq_left hc,
    Z13.rho_eq (fun r h => (hall r h).1), mul_one_div]

/-- Extension by zero restricts the quadratic sum to the eligible Selberg supports. -/
theorem late_term (he : Even N) (hd : 1 ≤ D) (hq : q ∈ G19.late N) :
    (∑ s ∈ Y15.family (Cut.low N) D, ∑ t ∈ Y15.family (Cut.low N) D,
      G19.weights N D s * G19.weights N D t *
        density N (Nat.lcm q (Nat.lcm (modulus s) (modulus t)))) =
      Z13.a q * Weighted.x N / Z13.G (G19.support N D) := by
  have sub : G19.support N D ⊆ Y15.family (Cut.low N) D := filter_subset _ _
  calc
    _ = Weighted.x N * G19.quad N D (fun u => Y05.rho Z13.a (insert q u)) := by
      rw [← sum_subset sub (by intro s _ hs; simp [G19.weights, hs]), G19.quad, mul_sum]
      refine sum_congr rfl fun s hs => ?_
      rw [← sum_subset sub (by intro t _ ht; simp [G19.weights, ht]), mul_sum]
      refine sum_congr rfl fun t ht => ?_
      rw [G19.weights, G19.weights, ite_eq_left hs, ite_eq_left ht,
        density_mark hq hs ht, mul_left_comm]
    _ = _ := by rw [G19.late_mark he hd hq]; ring

/-- A prime dividing the residue contributes zero for every choice of level. -/
theorem density_zero (hq : Nat.Prime q) (hd : q ∣ N) (b : ℕ) :
    density N (Nat.lcm q b) = 0 := by
  refine ite_eq_right fun h => hq.coprime_iff_not_dvd.mp ?_ hd
  exact (Nat.Coprime.of_dvd_right (Nat.dvd_lcm_left q b) h.symm).symm

/-- Only the levels of eligible late primes must contain the empty support. -/
theorem lateForm_of_eligible (he : Even N) (hd : ∀ q ∈ G19.late N, 1 ≤ d q) :
    lateForm N d (fun q => G19.weights N (d q)) (density N) =
      ∑ q ∈ G19.late N, Band.tariff N q * Z13.a q * Weighted.x N /
        Z13.G (G19.support N (d q)) := by
  have sub : G19.late N ⊆ latePrimes N := filter_subset _ _
  unfold lateForm
  rw [← sum_subset sub (by
    intro q hq ho
    have hpr := (mem_filter.mp (mem_sdiff.mp hq).1).2
    have hdv : q ∣ N := by_contra fun h => ho (mem_filter.mpr ⟨hq, h⟩)
    simp only [density_zero hpr hdv, mul_zero, sum_const_zero])]
  refine sum_congr rfl fun q hq => ?_
  rw [late_term he (hd q hq) hq]
  ring

/-- The late form has one independent Selberg denominator per eligible prime. -/
theorem lateForm_eq (he : Even N) (hd : ∀ q ∈ latePrimes N, 1 ≤ d q) :
    lateForm N d (fun q => G19.weights N (d q)) (density N) =
      ∑ q ∈ G19.late N, Band.tariff N q * Z13.a q * Weighted.x N /
        Z13.G (G19.support N (d q)) :=
  lateForm_of_eligible he fun q hq => hd q (mem_filter.mp hq).1

end Article169.I09
