import Article169.Thin
import Article169.M70
import Article169.Z13
import Article169.V07

/-! A marked Selberg form for the initial sieve. Conditioning on an earlier
hit removes every interior diagonal coefficient of the optimal weights. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
open scoped Classical
namespace Article169.F19
open Finset Sift Y05 Z13 M70

variable {T : Finset (Finset ℕ)} {u : Finset ℕ} {r q N D : ℕ}

/-- Set the local probability at the marked prime to one. -/
private def force (r p : ℕ) := if p = r then (1 : ℝ) else a p

private theorem rho_off (hu : r ∉ u) : rho (force r) u = rho a u :=
  prod_congr rfl fun p hp => ite_eq_right (show p ≠ r from fun e => hu (e ▸ hp))

private theorem rho_mark (r : ℕ) (s : Finset ℕ) :
    rho a (insert r s) = a r * rho (force r) s := by
  by_cases hr : r ∈ s
  · rw [insert_eq_of_mem hr, ← insert_erase hr]
    rw [rho, rho, prod_insert (notMem_erase _ _), prod_insert (notMem_erase _ _)]
    simp only [force, ite_true, one_mul]
    exact congrArg (a r * ·) (rho_off (notMem_erase r s)).symm
  rw [rho_off hr, rho, rho, prod_insert hr]

/-- At probability one the reciprocal diagonal factor vanishes. -/
private theorem diagonal_one (b : ℕ → ℝ) (f : Finset ℕ → ℝ)
    (hd : ∀ s ∈ T, ∀ t ⊆ s, t ∈ T) (hb : ∀ s ∈ T, ∀ p ∈ s, 0 < b p) :
    (∑ s ∈ T, ∑ t ∈ T, f s * f t * rho b (s ∪ t)) =
      ∑ u ∈ T, transform b T f u ^ 2 / g b u := by
  symm
  simp only [transform, sq, div_eq_mul_inv, sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun s hs => ?_
  rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  have e : T.filter (fun u => u ⊆ s ∧ u ⊆ t) = (s ∩ t).powerset := by
    ext u
    rw [mem_filter, mem_powerset, subset_inter_iff]
    exact and_iff_right_of_imp fun h => hd s hs u h.1
  have hp : ∀ p ∈ s ∩ t, 0 < b p := fun p h => hb s hs p (mem_inter.mp h).1
  rw [rho_union hp, ← e, ← mul_assoc, mul_sum, sum_filter]
  refine sum_congr rfl fun u _ => ?_
  by_cases h : u ⊆ s <;> by_cases k : u ⊆ t <;>
    simp only [h, k, ite_true, ite_false, true_and, false_and, mul_zero, zero_mul]
  ring

private theorem shift (hr : 0 < a r) (T : Finset (Finset ℕ)) (f : Finset ℕ → ℝ)
    (u : Finset ℕ) :
    transform (force r) T f u =
      transform a T f u + (1 - a r) / a r * transform a T f (insert r u) := by
  unfold transform
  rw [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun s _ => ?_
  simp only [insert_subset_iff]
  by_cases h : u ⊆ s
  · by_cases k : r ∈ s
    · have e := rho_mark r s
      rw [insert_eq_of_mem k] at e
      simp only [h, k, true_and, ite_true, e]
      field_simp
      ring
    simp [h, k, rho_off k]
  simp [h]

/-- The unpaired supports, where insertion of the marked prime crosses the level. -/
def edge (T : Finset (Finset ℕ)) (r : ℕ) :=
  T.filter fun u => insert r u ∉ T

theorem marked_diagonal (hd : ∀ s ∈ T, ∀ t ⊆ s, t ∈ T)
    (hb : ∀ s ∈ T, ∀ p ∈ s, 0 < a p ∧ a p < 1) (hr : 0 < a r ∧ a r < 1) :
    (∑ s ∈ T, ∑ t ∈ T, lambda T s * lambda T t * rho a (insert r (s ∪ t))) =
      a r * (∑ u ∈ edge T r, g a u) / G T ^ 2 := by
  have hp : ∀ s ∈ T, ∀ p ∈ s, 0 < force r p := by
    intro s hs p h
    unfold force
    split
    · exact zero_lt_one
    · exact (hb s hs p h).1
  have eq (s t : Finset ℕ) : lambda T s * lambda T t * rho a (insert r (s ∪ t)) =
      a r * (lambda T s * lambda T t * rho (force r) (s ∪ t)) := by
    rw [rho_mark, mul_left_comm]
  simp_rw [eq, ← mul_sum]
  rw [diagonal_one _ _ hd hp, mul_div_assoc, edge, sum_filter, sum_div]
  refine congrArg (a r * ·) (sum_congr rfl fun u hu => ?_)
  by_cases hm : r ∈ u
  · have hz : g (force r) u = 0 := prod_eq_zero hm (by simp [force])
    simp [hz, insert_eq_of_mem hm, hu]
  have hg : g (force r) u = g a u := by
    refine prod_congr rfl fun p h => ?_
    simp only [force, ite_eq_right (show p ≠ r from fun e => hm (e ▸ h))]
  rw [hg, shift hr.1, transform_coeff hd hb hu]
  by_cases hi : insert r u ∈ T
  · have hgi : g a (insert r u) = a r / (1 - a r) * g a u := prod_insert hm
    rw [transform_coeff hd hb hi, hgi, card_insert_of_notMem hm, pow_succ,
      ite_eq_right (not_not.mpr hi), zero_div]
    have hc : (1 - a r) / a r * (a r / (1 - a r)) = 1 := by
      have ha := hr.1
      have he := sub_pos.mpr hr.2
      field_simp
    rw [mul_div_assoc', mul_left_comm ((1 - a r) / a r), ← mul_assoc ((1 - a r) / a r),
      hc, one_mul]
    ring
  · have hz : transform a T (lambda T) (insert r u) = 0 :=
      sum_eq_zero fun t ht => ite_eq_right (fun h => hi (hd t ht _ h))
    rw [hz, mul_zero, add_zero, ite_eq_left hi, div_pow, mul_pow, ← pow_mul,
      Nat.mul_comm, pow_mul]
    have hp' := g_pos (hb u hu)
    norm_num
    unfold G
    field_simp

def past (N q : ℕ) := (initial N).filter (· < q)
def support (N D q : ℕ) := family (past N q) D
def weights (N D q : ℕ) := lambda (support N D q)

private theorem small_mem (s : Finset ℕ) (hs : s ∈ support N D q) : s ⊆ small N ordinary :=
  fun _ h => (mem_filter.mp (mem_filter.mp (mem_powerset.mp (mem_filter.mp hs).1 h)).1).1

private theorem bounds (he : Even N) :
    ∀ s ∈ support N D q, ∀ p ∈ s, 0 < a p ∧ a p < 1 :=
  a_bounds small_mem (two_notMem he small_mem)

private theorem down (N D q : ℕ) :
    ∀ s ∈ support N D q, ∀ t ⊆ s, t ∈ support N D q := by
  intro s hs t ht
  have hp := Moment.mp (fun p h => is_prime N ordinary p (small_mem s hs h))
  have hd : modulus t ∣ modulus s := prod_dvd_prod_of_subset t s (fun p => p) ht
  exact mem_filter.mpr ⟨mem_powerset.mpr (ht.trans (mem_powerset.mp (mem_filter.mp hs).1)),
    (Nat.le_of_dvd hp hd).trans (mem_filter.mp hs).2⟩

private theorem empty_mem (hD : 1 ≤ D) (N q : ℕ) : ∅ ∈ support N D q :=
  mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), by simpa [modulus] using hD⟩

theorem weights_empty (he : Even N) (hD : 1 ≤ D) (q : ℕ) : weights N D q ∅ = 1 :=
  coeff_empty (empty_mem hD N q) (bounds he)

theorem weights_le (he : Even N) (hu : u ∈ support N D q) : |weights N D q u| ≤ 1 :=
  coeff_le (down N D q) (bounds he) hu

private theorem prime_init (p : ℕ) (hp : p ∈ initial N) : p.Prime :=
  is_prime N ordinary p (mem_filter.mp hp).1

private theorem rate_pos (he : Even N) (hr : r ∈ initial N) : 0 < a r ∧ a r < 1 := by
  have hs : ∀ s ∈ ({initial N} : Finset (Finset ℕ)), s ⊆ small N ordinary := by
    intro s h
    rw [mem_singleton.mp h]
    exact filter_subset _ _
  exact a_bounds hs (two_notMem he hs) _ (mem_singleton_self _) r hr

/-- Only divisors strictly above D/r and coprime to the mark can remain. -/
theorem mem_edge (hr : r ∈ past N q) :
    u ∈ edge (support N D q) r ↔
      u ∈ support N D q ∧ r ∉ u ∧ D < r * modulus u := by
  rw [edge, mem_filter]
  refine and_congr_right fun hu => ?_
  by_cases h : r ∈ u
  · simp [h, hu]
  have hs : insert r u ⊆ past N q :=
    insert_subset_iff.mpr ⟨hr, mem_powerset.mp (mem_filter.mp hu).1⟩
  have he : modulus (insert r u) = r * modulus u := prod_insert h
  refine ⟨fun ho => ⟨h,lt_of_not_ge fun hv => ho (mem_filter.mpr
    ⟨mem_powerset.mpr hs, he.trans_le hv⟩)⟩, ?_⟩
  exact fun hh hm => hh.2.not_ge (he.symm.trans_le (mem_filter.mp hm).2)

def boundary (N D q r : ℕ) : ℝ :=
  ∑ u ∈ edge (support N D q) r, g a u

/-- The interior Selberg mass is subtracted before summation over earlier primes. -/
theorem boundary_le (he : Even N) (hr : r ∈ past N q) (D : ℕ) :
    boundary N D q r ≤ G (support N D q) - G (support N (D/r) q) := by
  have hs : support N (D/r) q ⊆ support N D q := fun u hu =>
    mem_filter.mpr ⟨(mem_filter.mp hu).1, (mem_filter.mp hu).2.trans (Nat.div_le_self D r)⟩
  unfold G mass
  rw [← sum_sdiff_eq_sub hs]
  apply sum_le_sum_of_subset_of_nonneg
  · intro u hu
    obtain ⟨hm,_,hlt⟩ := (mem_edge hr).mp hu
    exact mem_sdiff.mpr ⟨hm, fun hy => hlt.not_ge ((Nat.mul_le_mul_left r
      (mem_filter.mp hy).2).trans (Nat.mul_div_le D r))⟩
  · exact fun u hu _ => (g_pos (bounds he u (mem_sdiff.mp hu).1)).le

theorem marked_main (he : Even N) (hr : r ∈ past N q) (D : ℕ) (M : ℝ) :
    (∑ s ∈ support N D q, ∑ t ∈ support N D q, weights N D q s * weights N D q t *
      (M / (Nat.totient (Nat.lcm r (Nat.lcm (modulus s) (modulus t))) : ℝ))) =
      M * (rate r * boundary N D q r / G (support N D q) ^ 2) := by
  have hr' := (mem_filter.mp hr).1
  have h := marked_diagonal (down N D q) (bounds he) (rate_pos he hr')
  unfold boundary
  change _ = M * (a r * _ / _)
  rw [← h, mul_sum]
  refine sum_congr rfl fun s hs => ?_
  rw [mul_sum]
  refine sum_congr rfl fun t ht => ?_
  have hp := union_prime small_mem hs ht
  have h1 : ∀ p ∈ ({r} : Finset ℕ), Nat.Prime p := by
    simpa using prime_init r hr'
  have h2 : ∀ p ∈ insert r (s ∪ t), Nat.Prime p := by
    simpa using And.intro (prime_init r hr') hp
  have hx : Nat.lcm r (modulus (s ∪ t)) = modulus (insert r (s ∪ t)) := by
    simpa only [modulus, prod_singleton, singleton_union] using V07.lcm_modulus_union h1 hp
  rw [V07.lcm_modulus_union (fun p h => is_prime N ordinary p (small_mem _ hs h))
    (fun p h => is_prime N ordinary p (small_mem _ ht h)), hx, rho_eq h2,
    mul_left_comm M, mul_one_div]
  rfl

/-- All discrepancies use one reference mass, including the simultaneous hits. -/
def discrepancy (N q d : ℕ) (M : ℝ) : ℝ :=
  remainderAP N (q*d) M - rate q * remainderAP N d M +
    rate q * ∑ r ∈ past N q, (remainderAP N (Nat.lcm r d) M -
      remainderAP N (q * Nat.lcm r d) M)

def errorForm (N D q : ℕ) (M : ℝ) : ℝ :=
  ∑ s ∈ support N D q, ∑ t ∈ support N D q, weights N D q s * weights N D q t *
    discrepancy N q (Nat.lcm (modulus s) (modulus t)) M

def mainForm (N D q : ℕ) (M : ℝ) : ℝ :=
  rate q * (1 - rate q) * ∑ r ∈ past N q,
    M * (rate r * boundary N D q r / G (support N D q) ^ 2)

theorem form_split (he : Even N) (hq : q ∈ initial N) (D : ℕ) (M : ℝ) :
    form N (past N q) q D (weights N D q) = mainForm N D q M + errorForm N D q M := by
  have hp : ∀ r ∈ past N q, r.Prime ∧ r < q := fun r hr =>
    ⟨prime_init r (mem_filter.mp hr).1, (mem_filter.mp hr).2⟩
  let z (s t : Finset ℕ) := Nat.lcm (modulus s) (modulus t)
  have hm : mainForm N D q M = rate q * (1 - rate q) *
      ∑ r ∈ past N q, ∑ s ∈ support N D q, ∑ t ∈ support N D q,
        weights N D q s * weights N D q t * (M / (Nat.totient (Nat.lcm r (z s t)) : ℝ)) :=
    congrArg (rate q * (1 - rate q) * ·) (sum_congr rfl fun r hr => (marked_main he hr D M).symm)
  rw [hm, sum_comm, mul_sum, errorForm, ← sum_add_distrib]
  refine sum_congr rfl fun s hs => ?_
  rw [sum_comm, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun t ht => ?_
  have hc := coprime_index (prime_init q hq) (prime_init (N := N)) hs ht
  rw [entry_split (prime_init q hq) hc hp N M, ← mul_sum]
  unfold discrepancy z
  ring

def mainCost (N D : ℕ) (M : ℝ) :=
  ∑ q ∈ initial N, mainForm N D q M * Q11.density ((initial N).filter (q < ·))

def signedError (N D : ℕ) (M : ℝ) :=
  ∑ q ∈ initial N, errorForm N D q M * Q11.density ((initial N).filter (q < ·))

/-- Exact cancellation at any finite level, with no discrepancy estimates. -/
theorem adverse_split (he : Even N) (D : ℕ) (M : ℝ) :
    adverse N D (weights N D) = mainCost N D M + signedError N D M := by
  rw [adverse, mainCost, signedError, ← sum_add_distrib]
  refine sum_congr rfl fun q hq => ?_
  rw [← add_mul, ← form_split he hq]
  rfl

theorem early_lower (he : Even N) (hD : 1 ≤ D) (M : ℝ) :
    (pool N).card * Q11.density (initial N) - mainCost N D M - signedError N D M ≤
      Early.total N := by
  rw [sub_sub, ← adverse_split he]
  exact M70.early_lower N hD fun q _ => weights_empty he hD q

/-- The main term pays only for the loss of Selberg mass between levels D/r and D. -/
theorem mainCost_bounds (he : Even N) (D : ℕ) {M : ℝ} (hM : 0 ≤ M) :
    0 ≤ mainCost N D M ∧
    mainCost N D M ≤ ∑ q ∈ initial N, (rate q * (1 - rate q) *
      ∑ r ∈ past N q, M * (rate r * (G (support N D q) - G (support N (D/r) q)) /
        G (support N D q) ^ 2)) * Q11.density ((initial N).filter (q < ·)) := by
  have ht (q : ℕ) : 0 ≤ Q11.density ((initial N).filter (q < ·)) :=
    Q11.density_nonneg _ fun p hp => prime_init p (mem_filter.mp hp).1
  have hq (q : ℕ) (h : q ∈ initial N) : 0 ≤ rate q * (1 - rate q) :=
    mul_nonneg (rate_pos he h).1.le (sub_nonneg.mpr (rate_pos he h).2.le)
  have hr (q r : ℕ) (h : r ∈ past N q) : 0 ≤ rate r :=
    (rate_pos he (mem_filter.mp h).1).1.le
  constructor
  · refine sum_nonneg fun q h => mul_nonneg (mul_nonneg (hq q h)
      (sum_nonneg fun r k => mul_nonneg hM (div_nonneg (mul_nonneg (hr q r k) ?_)
        (sq_nonneg _)))) (ht q)
    exact sum_nonneg fun u hu => (g_pos (bounds he u (mem_filter.mp hu).1)).le
  · refine sum_le_sum fun q h => mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (sum_le_sum fun r k => ?_) (hq q h)) (ht q)
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (boundary_le he k D) (hr q r k)) (sq_nonneg _)) hM

end Article169.F19
