import Article169.U07

/-! Divisibility marks on pooled progressions and the finite Buchstab identity. -/

noncomputable section
set_option autoImplicit false
open scoped Classical

namespace Article169.V07
open Sift

theorem ap_eq_sum_dvd (N : ℕ) (w : ℕ → ℝ) (d : ℕ) :
    ap N w d = ∑ p ∈ pool N, if d ∣ N - p then w p else 0 := by
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have h := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
  simp only [Q10.dvd_sub_iff_modEq h.le]

/-- A mark and a progression impose simultaneous divisibility, even for shared factors. -/
theorem ap_mark_lcm (N : ℕ) (w : ℕ → ℝ) (a d : ℕ) :
    ap N (fun p ↦ if a ∣ N - p then w p else 0) d = ap N w (Nat.lcm a d) := by
  rw [ap_eq_sum_dvd, ap_eq_sum_dvd]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  by_cases h : d ∣ N - p <;> simp [Nat.lcm_dvd_iff, h]

theorem ap_mark (N : ℕ) (w : ℕ → ℝ) {q : ℕ} {t : Finset ℕ}
    (hq : q.Prime) (ht : ∀ r ∈ t, r.Prime) (hne : q ∉ t) :
    ap N (fun p ↦ if q ∣ N - p then w p else 0) (modulus t) =
      ap N w (q * modulus t) := by
  have hc : q.Coprime (modulus t) := by
    refine Nat.coprime_prod_right_iff.mpr fun r hr ↦ ?_
    exact (Nat.coprime_primes hq (ht r hr)).mpr (fun e ↦ hne (e.symm ▸ hr))
  rw [ap_mark_lcm, hc.lcm_eq_mul]

/-- Each prime in the intersection occurs only once in the combined modulus. -/
theorem lcm_modulus_union {m t : Finset ℕ} (hm : ∀ q ∈ m, q.Prime)
    (ht : ∀ q ∈ t, q.Prime) :
    Nat.lcm (modulus m) (modulus t) = modulus (m ∪ t) := by
  have hu : ∀ q ∈ m ∪ t, q.Prime := fun q h ↦
    (Finset.mem_union.mp h).elim (hm q) (ht q)
  have eq (d : ℕ) : Nat.lcm (modulus m) (modulus t) ∣ d ↔ modulus (m ∪ t) ∣ d := by
    unfold modulus
    rw [Nat.lcm_dvd_iff, ← Q10.forall_dvd_iff_prod_dvd _ _ hm,
      ← Q10.forall_dvd_iff_prod_dvd _ _ ht, ← Q10.forall_dvd_iff_prod_dvd _ _ hu]
    simp only [Finset.mem_union, or_imp, forall_and]
  exact Nat.dvd_antisymm ((eq _).mpr (dvd_refl _)) ((eq _).mp (dvd_refl _))

/-- Testing every marked prime is equivalent to one test at their product. -/
theorem ap_marks_lcm (N : ℕ) (w : ℕ → ℝ) {m : Finset ℕ} (hm : ∀ q ∈ m, q.Prime)
    (d : ℕ) :
    ap N (fun p ↦ if ∀ q ∈ m, q ∣ N - p then w p else 0) d =
      ap N w (Nat.lcm (modulus m) d) := by
  simp only [Q10.forall_dvd_iff_prod_dvd m _ hm]
  exact ap_mark_lcm N w (modulus m) d

theorem ap_prod_marks (N : ℕ) (w : ℕ → ℝ) {m : Finset ℕ} (hm : ∀ q ∈ m, q.Prime)
    (d : ℕ) :
    ap N (fun p ↦ (∏ q ∈ m, if q ∣ N - p then (1 : ℝ) else 0) * w p) d =
      ap N w (Nat.lcm (modulus m) d) := by
  simp only [Finset.prod_boole, ite_mul, one_mul, zero_mul]
  exact ap_marks_lcm N w hm d

theorem ap_marks_union (N : ℕ) (w : ℕ → ℝ) {m t : Finset ℕ}
    (hm : ∀ q ∈ m, q.Prime) (ht : ∀ q ∈ t, q.Prime) :
    ap N (fun p ↦ if modulus m ∣ N - p then w p else 0) (modulus t) =
      ap N w (modulus (m ∪ t)) := by
  rw [ap_mark_lcm, lcm_modulus_union hm ht]

theorem ap_marks_mul (N : ℕ) (w : ℕ → ℝ) {m t : Finset ℕ}
    (hm : ∀ q ∈ m, q.Prime) (ht : ∀ q ∈ t, q.Prime) (h : Disjoint m t) :
    ap N (fun p ↦ if modulus m ∣ N - p then w p else 0) (modulus t) =
      ap N w (modulus m * modulus t) := by
  rw [ap_marks_union N w hm ht, modulus, Finset.prod_union h]
  rfl

theorem sumAP_mark_lcm (N : ℕ) (s : Finset ℕ) (w : ℕ → ℝ) (a : ℕ) :
    sumAP N s (fun p ↦ if a ∣ N - p then w p else 0) =
      ∑ t ∈ s.powerset, (-1 : ℝ) ^ t.card * ap N w (Nat.lcm a (modulus t)) := by
  simp only [sumAP, ap_mark_lcm]

/-- The old mark may contain the first excluded prime or any earlier prime. -/
theorem firstLoss_ap (N : ℕ) (s : Finset ℕ) (w : ℕ → ℝ) (hs : ∀ q ∈ s, q.Prime)
    (a : ℕ) {q : ℕ} (hq : q ∈ s) :
    U07.firstLoss N s (fun p ↦ if a ∣ N - p then w p else 0) q =
      ∑ t ∈ (s.filter (· < q)).powerset,
        (-1 : ℝ) ^ t.card * ap N w (Nat.lcm a (q * modulus t)) := by
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  have sub := Finset.mem_powerset.mp ht
  have hp : ∀ r ∈ t, r.Prime := fun r hr ↦ hs r (Finset.mem_filter.mp (sub hr)).1
  have hn : q ∉ t := fun h ↦ (lt_irrefl q) (Finset.mem_filter.mp (sub h)).2
  rw [ap_mark N _ (hs q hq) hp hn, ap_mark_lcm]

/-- Buchstab's identity with an arbitrary initial divisibility mark. -/
theorem buchstab_ap (N : ℕ) (s : Finset ℕ) (w : ℕ → ℝ) (hs : ∀ q ∈ s, q.Prime)
    (a : ℕ) :
    sumAP N s (fun p ↦ if a ∣ N - p then w p else 0) =
      ap N w a - ∑ q ∈ s, ∑ t ∈ (s.filter (· < q)).powerset,
        (-1 : ℝ) ^ t.card * ap N w (Nat.lcm a (q * modulus t)) := by
  rw [U07.buchstab N s _ hs, ap_eq_sum_dvd N w a]
  exact congrArg (_ - ·) (Finset.sum_congr rfl fun _ hq ↦ firstLoss_ap N s w hs a hq)

/-- Group the alternating AP sum by the largest prime in each nonempty sieve subset. -/
theorem buchstab_lcm (N : ℕ) (s : Finset ℕ) (w : ℕ → ℝ) (hs : ∀ q ∈ s, q.Prime)
    (a : ℕ) :
    (∑ t ∈ s.powerset, (-1 : ℝ) ^ t.card * ap N w (Nat.lcm a (modulus t))) =
      ap N w a - ∑ q ∈ s, ∑ t ∈ (s.filter (· < q)).powerset,
        (-1 : ℝ) ^ t.card * ap N w (Nat.lcm a (q * modulus t)) := by
  rw [← sumAP_mark_lcm, buchstab_ap N s w hs]

/-- Give each prime divisor in the marking set its own factor `1 + z q`. -/
def multivariate (N : ℕ) (u : Finset ℕ) (w z : ℕ → ℝ) (p : ℕ) : ℝ :=
  (∏ q ∈ u, (1 + z q * (if q ∣ N - p then 1 else 0))) * w p

/-- Squarefree monomials select progressions, with no coprimality condition on `d`. -/
theorem multivariate_ap (N : ℕ) (u : Finset ℕ) (w z : ℕ → ℝ)
    (hu : ∀ q ∈ u, q.Prime) (d : ℕ) :
    ap N (multivariate N u w z) d =
      ∑ m ∈ u.powerset, (∏ q ∈ m, z q) * ap N w (Nat.lcm (modulus m) d) := by
  calc
    _ = ∑ m ∈ u.powerset, (∏ q ∈ m, z q) *
          ap N (fun p ↦ if ∀ q ∈ m, q ∣ N - p then w p else 0) d := by
      simp only [ap, multivariate, Finset.prod_one_add, Finset.prod_mul_distrib,
        Finset.prod_boole, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      by_cases h : p ≡ N [MOD d] <;> simp [h, mul_ite, ite_mul]
    _ = _ := by
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [ap_marks_lcm N w (fun q hq ↦ hu q (Finset.mem_powerset.mp hm hq))]

/-- The marking set and the sieve may overlap arbitrarily. -/
theorem multivariate_sumAP (N : ℕ) (s u : Finset ℕ) (w z : ℕ → ℝ)
    (hu : ∀ q ∈ u, q.Prime) :
    sumAP N s (multivariate N u w z) =
      ∑ m ∈ u.powerset, (∏ q ∈ m, z q) *
        sumAP N s (fun p ↦ if modulus m ∣ N - p then w p else 0) := by
  simp only [sumAP, multivariate_ap N u w z hu, ap_mark_lcm, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _

/-- Separate the least sieving prime in each coefficient of the marked sum. -/
theorem multivariate_buchstab (N : ℕ) (s u : Finset ℕ) (w z : ℕ → ℝ)
    (hs : ∀ q ∈ s, q.Prime) (hu : ∀ q ∈ u, q.Prime) :
    sumAP N s (multivariate N u w z) =
      ∑ m ∈ u.powerset, (∏ r ∈ m, z r) *
        (ap N w (modulus m) - ∑ q ∈ s, ∑ t ∈ (s.filter (· < q)).powerset,
          (-1 : ℝ) ^ t.card * ap N w (Nat.lcm (modulus m) (q * modulus t))) := by
  simp only [multivariate_sumAP N s u w z hu, buchstab_ap N s w hs]

/-- The pooled target in terms of unmarked progression sums alone. -/
theorem pooled_iff (N : ℕ) (er : ℝ) :
    Joint.Pooled N er ↔
      (∑ q ∈ small N ordinary, ∑ t ∈ ((small N ordinary).filter (· < q)).powerset,
        (-1 : ℝ) ^ t.card * ap N (Joint.combined N) (q * modulus t)) ≤
      (∑ p ∈ pool N, Joint.combined N p) - (R - 18 * er) * H N := by
  rw [U07.pooled_iff]
  have h (q : ℕ) (hq : q ∈ small N ordinary) := firstLoss_ap N _ (Joint.combined N)
    (is_prime N ordinary) 1 hq
  simp only [one_dvd, ↓reduceIte, Nat.lcm_one_left] at h
  rw [Finset.sum_congr rfl h]

end Article169.V07
