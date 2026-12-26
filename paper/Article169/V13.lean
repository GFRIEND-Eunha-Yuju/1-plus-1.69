import Article169.Quadratic

/-! Singleton Selberg weights on the exact row interval. The hit columns may be
dependent. Projection gives a minimum even in that case. -/

noncomputable section
set_option autoImplicit false
open scoped Classical
namespace Article169.V13
open Finset Quadratic OffDiagonal U13

/-- The two forbidden classes merge at a divisor of N. -/
theorem residue_count {N r z p : ℕ} (hr : r ∈ outer N) (hp : p ∈ sievingPrimes r z) :
    ((range p).filter fun q => hit N r q {p}).card = if p ∣ N then 1 else 2 := by
  have hm := (mem_filter.mp hp).1
  obtain ⟨hl, hpr⟩ := mem_filter.mp hm
  have hrp := (mem_filter.mp (mem_filter.mp hr).1).2
  have hd : ¬ p ∣ r := fun h => (mem_range.mp hl).ne
    ((Nat.prime_dvd_prime_iff_eq hpr hrp).mp h)
  split
  · rename_i hn
    refine card_eq_one.mpr ⟨0, ?_⟩
    ext q
    simp only [mem_filter, mem_range, hit, mem_singleton, forall_eq]
    constructor
    · rintro ⟨hq, h⟩
      have hq' : p ∣ q := h.elim id fun e =>
        (hpr.dvd_mul.mp ((e.dvd_iff (dvd_refl p)).mpr hn)).resolve_left hd
      exact Nat.eq_zero_of_dvd_of_lt hq' hq
    · rintro rfl
      exact ⟨hpr.pos, Or.inl (dvd_zero _)⟩
  · rename_i hn
    exact local_size hpr (fun h => (hpr.dvd_mul.mp h).elim hn hd)

def bit (N r p q : ℕ) : ℝ := if hit N r q {p} then 1 else 0

def score (N r : ℕ) (S : Finset ℕ) (c : ℕ → ℝ) (q : ℕ) : ℝ :=
  ∑ p ∈ S, c p * bit N r p q

def energy (N r : ℕ) (S : Finset ℕ) (c : ℕ → ℝ) : ℝ :=
  ∑ q ∈ Ioc r (N/r), (1 - score N r S c q)^2

/-- The support is the empty set and every singleton up to the cutoff. -/
def plan (r z : ℕ) (c : ℕ → ℝ) : Plan r where
  family := insert ∅ ((sievingPrimes r z).image fun p => {p})
  weight t := if t = ∅ then 1 else -(∑ p ∈ t, c p)
  empty := mem_insert_self _ _
  unit := ite_eq_left rfl
  allowed := by
    intro t ht
    rcases mem_insert.mp ht with rfl | h
    · exact empty_subset _
    obtain ⟨p, hp, rfl⟩ := mem_image.mp h
    exact singleton_subset_iff.mpr (mem_filter.mp hp).1

theorem test_plan (N r z q : ℕ) (c : ℕ → ℝ) :
    test N r q (plan r z c).family (plan r z c).weight =
      1 - score N r (sievingPrimes r z) c q := by
  unfold test plan
  dsimp only
  rw [sum_insert (by simp), sum_image (by intro a _ b _ h; simpa using h)]
  have h0 : hit N r q ∅ := by simp [hit]
  simp only [h0, ite_true, singleton_ne_empty, ite_false, sum_singleton, score,
    bit, mul_ite, mul_one, mul_zero, sub_eq_add_neg, ← sum_neg_distrib]
  congr 1
  exact sum_congr rfl fun p _ => by split <;> simp

theorem form_plan (N r z : ℕ) (c : ℕ → ℝ) :
    form N r (plan r z c).family (plan r z c).weight =
      energy N r (sievingPrimes r z) c := by
  simp only [gram, test_plan, energy]

def size (N r : ℕ) : ℝ := (Ioc r (N/r)).card
def hits (N r p : ℕ) : ℝ := overlap N r {p}
def joint (N r p l : ℕ) : ℝ := overlap N r ({p} ∪ {l})

theorem sum_bit (N r p : ℕ) :
    ∑ q ∈ Ioc r (N/r), bit N r p q = hits N r p := by
  simp only [bit, sum_boole, hits, overlap]

theorem sum_bit_mul (N r p l : ℕ) :
    ∑ q ∈ Ioc r (N/r), bit N r p q * bit N r l q = joint N r p l := by
  unfold joint overlap
  rw [← sum_boole]
  refine sum_congr rfl fun q _ => ?_
  have h : hit N r q ({p} ∪ {l}) ↔ hit N r q {p} ∧ hit N r q {l} := by
    simp only [hit, mem_union]
    grind
  simp only [h]
  by_cases hp : hit N r q {p} <;> by_cases hl : hit N r q {l} <;>
    simp [bit, hp, hl]

/-- The single-prime minimum is attained at coefficient one, even for no hits. -/
theorem single_prime (N r p : ℕ) (c : ℝ) :
    energy N r {p} (fun _ => c) =
      size N r - hits N r p + hits N r p * (1-c)^2 := by
  have h (q : ℕ) : (1 - score N r {p} (fun _ => c) q)^2 =
      1 - bit N r p q + bit N r p q * (1-c)^2 := by
    simp only [score, sum_singleton, bit]
    split <;> ring
  simp only [energy, h, sum_add_distrib, sum_sub_distrib, ← sum_mul,
    sum_bit, sum_const, nsmul_eq_mul, mul_one, size]

theorem single_min (N r p : ℕ) (c : ℝ) :
    energy N r {p} (fun _ => 1) ≤ energy N r {p} (fun _ => c) := by
  rw [single_prime, single_prime, sub_self, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero]
  exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))


/-- The normal equations, tested against arbitrary linear combinations. -/
def Normal (N r : ℕ) (S : Finset ℕ) (c : ℕ → ℝ) : Prop :=
  ∀ d : ℕ → ℝ, ∑ q ∈ Ioc r (N/r), (1 - score N r S c q) * score N r S d q = 0

private def design (N r : ℕ) (S : Finset ℕ) :
    (ℕ → ℝ) →ₗ[ℝ] EuclideanSpace ℝ ↥(Ioc r (N/r)) where
  toFun c := WithLp.toLp 2 fun q => score N r S c q
  map_add' a b := by
    ext q
    simp [score, add_mul, sum_add_distrib]
  map_smul' t a := by
    ext q
    simp [score, mul_sum, mul_assoc]

theorem exists_normal (N r : ℕ) (S : Finset ℕ) : ∃ c, Normal N r S c := by
  let A := design N r S
  let K := LinearMap.range A
  let u : EuclideanSpace ℝ ↥(Ioc r (N/r)) := WithLp.toLp 2 fun _ => 1
  have hm : K.starProjection u ∈ K := (K.orthogonalProjectionOnto u).property
  obtain ⟨c, hc⟩ := (show ∃ c, A c = K.starProjection u from hm)
  refine ⟨c, fun d => ?_⟩
  have h := (K.mem_orthogonal _).mp (Submodule.sub_starProjection_mem_orthogonal u)
    (A d) ⟨d, rfl⟩
  rw [← hc, PiLp.inner_apply] at h
  rw [← sum_attach]
  simpa [A, design, u, RCLike.inner_apply] using h

/-- A choice of exact minimizer. Its score is unique even for singular Gram matrices. -/
def optimal (N r : ℕ) (S : Finset ℕ) : ℕ → ℝ := (exists_normal N r S).choose

theorem normal_optimal (N r : ℕ) (S : Finset ℕ) :
    Normal N r S (optimal N r S) := (exists_normal N r S).choose_spec

theorem energy_gap {N r : ℕ} {S : Finset ℕ} {c : ℕ → ℝ} (hc : Normal N r S c)
    (d : ℕ → ℝ) :
    energy N r S d = energy N r S c +
      ∑ q ∈ Ioc r (N/r), (score N r S d q - score N r S c q)^2 := by
  have h (q : ℕ) : (1 - score N r S d q)^2 = (1 - score N r S c q)^2 +
      (score N r S d q - score N r S c q)^2 +
      2 * ((1 - score N r S c q) * score N r S c q) -
      2 * ((1 - score N r S c q) * score N r S d q) := by ring
  unfold energy
  simp only [h, sum_sub_distrib, sum_add_distrib, ← mul_sum, hc c, hc d, mul_zero,
    add_zero, sub_zero]

theorem optimal_le (N r : ℕ) (S : Finset ℕ) (d : ℕ → ℝ) :
    energy N r S (optimal N r S) ≤ energy N r S d := by
  rw [energy_gap (normal_optimal N r S) d]
  exact le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _)


def mass (N r : ℕ) (S : Finset ℕ) (c : ℕ → ℝ) : ℝ :=
  ∑ p ∈ S, c p * hits N r p

theorem sum_score (N r : ℕ) (S : Finset ℕ) (c : ℕ → ℝ) :
    ∑ q ∈ Ioc r (N/r), score N r S c q = mass N r S c := by
  unfold score
  rw [sum_comm]
  simp only [← mul_sum, sum_bit, mass]

theorem score_pair (N r : ℕ) (S : Finset ℕ) (c d : ℕ → ℝ) :
    (∑ q ∈ Ioc r (N/r), score N r S c q * score N r S d q) =
      ∑ p ∈ S, ∑ l ∈ S, c p * d l * joint N r p l := by
  simp only [score, sum_mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun p _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun l _ => ?_
  rw [← sum_bit_mul, mul_sum]
  exact sum_congr rfl fun q _ => by ring

theorem normal_equations (N r : ℕ) (S : Finset ℕ) {p : ℕ} (hp : p ∈ S) :
    ∑ l ∈ S, optimal N r S l * joint N r p l = hits N r p := by
  let d : ℕ → ℝ := fun l => if p = l then 1 else 0
  have h := normal_optimal N r S d
  simp only [sub_mul, one_mul, sum_sub_distrib, sum_score] at h
  rw [sub_eq_zero, show (∑ q ∈ Ioc r (N/r), score N r S (optimal N r S) q *
    score N r S d q) = _ from (sum_congr rfl fun q _ => mul_comm _ _).trans
      (score_pair N r S d (optimal N r S))] at h
  simpa [mass, d, ite_mul, hp] using h.symm

/-- Exact value at the minimum, using only the first moments and the solution. -/
theorem minimum_eq (N r : ℕ) (S : Finset ℕ) :
    energy N r S (optimal N r S) = size N r - mass N r S (optimal N r S) := by
  let c := optimal N r S
  have h (q : ℕ) : (1 - score N r S c q)^2 =
      (1 - score N r S c q) - (1 - score N r S c q) * score N r S c q := by ring
  change energy N r S c = _
  unfold energy
  simp only [h, sum_sub_distrib, normal_optimal N r S c, sum_score, sum_const,
    nsmul_eq_mul, mul_one, size, sub_zero, c]

/-- Unnormalized empirical covariance, on the half-open row interval. -/
def cov (N r p l : ℕ) : ℝ :=
  joint N r p l - hits N r p * hits N r l / size N r

theorem cov_diag (N r p : ℕ) :
    cov N r p p = hits N r p * (1 - hits N r p / size N r) := by
  simp only [cov, joint, union_idempotent, hits]
  ring

theorem energy_expand (N r : ℕ) (S : Finset ℕ) (c : ℕ → ℝ) :
    energy N r S c = size N r - 2 * mass N r S c +
      ∑ p ∈ S, ∑ l ∈ S, c p * c l * joint N r p l := by
  rw [← score_pair, ← sum_score]
  simp only [energy, sub_sq, one_pow, mul_one, sum_add_distrib, sum_sub_distrib,
    ← mul_sum, sum_const, nsmul_eq_mul, size]
  simp only [sq]


/-- Diagonal Bernoulli variances and ordered, signed off-diagonal covariances. -/
def variance (N r : ℕ) (S : Finset ℕ) (c : ℕ → ℝ) : ℝ :=
  ∑ p ∈ S, (c p ^ 2 * hits N r p * (1 - hits N r p / size N r) +
    ∑ l ∈ S.erase p, c p * c l * cov N r p l)

theorem variance_eq (N r : ℕ) (S : Finset ℕ) (c : ℕ → ℝ) :
    variance N r S c = (∑ p ∈ S, ∑ l ∈ S, c p * c l * joint N r p l) -
      mass N r S c ^ 2 / size N r := by
  have h : variance N r S c = ∑ p ∈ S, ∑ l ∈ S, c p * c l * cov N r p l := by
    refine sum_congr rfl fun p hp => ?_
    rw [← add_sum_erase S (fun l => c p * c l * cov N r p l) hp, cov_diag]
    ring
  rw [h, mass, sq, sum_mul_sum]
  simp only [sum_div, ← sum_sub_distrib]
  refine sum_congr rfl fun p _ => sum_congr rfl fun l _ => ?_
  unfold cov
  ring

theorem energy_covariance (N r : ℕ) (S : Finset ℕ) (c : ℕ → ℝ) :
    energy N r S c = size N r * (1 - mass N r S c / size N r)^2 +
      variance N r S c := by
  rw [energy_expand, variance_eq]
  by_cases h : size N r = 0
  · have he : Ioc r (N/r) = ∅ := card_eq_zero.mp (Nat.cast_eq_zero.mp h)
    rw [← sum_score, he, sum_empty, h]
    simp
  field_simp
  ring

/-- The optimized finite price, retaining all correlations. -/
def price (N r z : ℕ) : ℝ :=
  let S := sievingPrimes r z
  let c := optimal N r S
  size N r * (1 - mass N r S c / size N r)^2 + variance N r S c

def bestPlan (N r z : ℕ) : Plan r := plan r z (optimal N r (sievingPrimes r z))

theorem form_bestPlan (N r z : ℕ) :
    form N r (bestPlan N r z).family (bestPlan N r z).weight = price N r z := by
  unfold bestPlan
  rw [form_plan, energy_covariance]
  rfl

theorem sharp (N r z : ℕ) (d : ℕ → ℝ) :
    price N r z ≤ form N r (plan r z d).family (plan r z d).weight := by
  rw [← form_bestPlan, bestPlan, form_plan, form_plan]
  exact optimal_le _ _ _ _

theorem upper {N : ℕ} (hn : threshold ≤ N) (z : ℕ → ℕ) :
    (count N : ℝ) ≤ (∑ r ∈ U15.rows N, price N r (z r)) + H N / 10^100 := by
  simpa only [total, form_bestPlan] using
    Quadratic.upper hn (fun r => bestPlan N r (z r))

theorem upper_of_price {N : ℕ} (hn : threshold ≤ N) (z : ℕ → ℕ) {e : ℝ}
    (h : (∑ r ∈ U15.rows N, price N r (z r)) + H N / 10^100 ≤
      (Pricing.adjusted * Real.log (500000/349999) + e) * H N) : Pricing.Upper N e :=
  (upper hn z).trans h


/-! Explicit coefficients for the product model. Its signed discrepancy is
kept separate from the exact least-squares minimum above. -/

def density (N p : ℕ) : ℝ := (if p ∣ N then 1 else 2) / (p : ℝ)

theorem density_lt_one {N r z p : ℕ} (he : Even N) (hp : p ∈ sievingPrimes r z) :
    density N p < 1 := by
  have hp2 := (mem_filter.mp (mem_filter.mp hp).1).2.two_le
  rw [density, div_lt_one (by positivity)]
  split
  · exact_mod_cast (show 1 < p by omega)
  · rename_i hd
    have hne : p ≠ 2 := fun h => hd (h.symm ▸ even_iff_two_dvd.mp he)
    exact_mod_cast (show 2 < p by omega)

def factor (S : Finset ℕ) (a : ℕ → ℝ) : ℝ := 1 + ∑ p ∈ S, a p / (1 - a p)

def coeff (S : Finset ℕ) (a : ℕ → ℝ) (p : ℕ) : ℝ :=
  1 / (factor S a * (1 - a p))

def model (S : Finset ℕ) (a d : ℕ → ℝ) : ℝ :=
  (1 - ∑ p ∈ S, d p * a p)^2 + ∑ p ∈ S, d p ^ 2 * a p * (1 - a p)

theorem factor_pos {S : Finset ℕ} {a : ℕ → ℝ} (ha : ∀ p ∈ S, a p ∈ Set.Ico (0:ℝ) 1) :
    0 < factor S a :=
  add_pos_of_pos_of_nonneg zero_lt_one (sum_nonneg fun p hp =>
    div_nonneg (ha p hp).1 (sub_nonneg.mpr (ha p hp).2.le))

theorem model_gap {S : Finset ℕ} {a : ℕ → ℝ} (ha : ∀ p ∈ S, a p ∈ Set.Ico (0:ℝ) 1)
    (d : ℕ → ℝ) :
    model S a d = 1 / factor S a + (1 - (∑ p ∈ S, d p * a p) - 1 / factor S a)^2 +
      ∑ p ∈ S, (d p - coeff S a p)^2 * a p * (1 - a p) := by
  have hf := factor_pos ha
  have h (p : ℕ) (hp : p ∈ S) :
      (d p - coeff S a p)^2 * a p * (1 - a p) =
      d p ^ 2 * a p * (1 - a p) - 2 * (d p * a p) / factor S a +
        a p / (1 - a p) / (factor S a)^2 := by
    have hpos := sub_pos.mpr (ha p hp).2
    unfold coeff
    field_simp
    ring
  rw [sum_congr rfl h, sum_add_distrib, sum_sub_distrib, ← sum_div, ← sum_div, ← mul_sum,
    show (∑ p ∈ S, a p / (1 - a p)) = factor S a - 1 by simp [factor]]
  unfold model
  field_simp
  ring

theorem model_min {S : Finset ℕ} {a : ℕ → ℝ} (ha : ∀ p ∈ S, a p ∈ Set.Ico (0:ℝ) 1)
    (d : ℕ → ℝ) :
    model S a (coeff S a) = 1 / factor S a ∧ 1 / factor S a ≤ model S a d := by
  constructor
  · have hf := factor_pos ha
    have hm : (∑ p ∈ S, coeff S a p * a p) = (factor S a - 1) / factor S a := by
      rw [show factor S a - 1 = ∑ p ∈ S, a p / (1 - a p) by simp [factor], sum_div]
      refine sum_congr rfl fun p hp => ?_
      unfold coeff
      have hpos := sub_pos.mpr (ha p hp).2
      field_simp
    rw [model_gap ha, hm, show 1 - (factor S a - 1) / factor S a - 1 / factor S a = 0 by
      field_simp; ring]
    simp
  · rw [model_gap ha]
    exact (le_add_of_nonneg_right (sq_nonneg _)).trans (le_add_of_nonneg_right
      (sum_nonneg fun p hp => mul_nonneg (mul_nonneg (sq_nonneg _) (ha p hp).1)
        (sub_nonneg.mpr (ha p hp).2.le)))


/-- Product second moment, with the Bernoulli correction on the diagonal. -/
def pairMoment (a : ℕ → ℝ) (p l : ℕ) : ℝ :=
  a p * a l + if p = l then a p * (1 - a p) else 0

theorem model_expand (S : Finset ℕ) (a d : ℕ → ℝ) :
    model S a d = 1 - 2 * (∑ p ∈ S, d p * a p) +
      ∑ p ∈ S, ∑ l ∈ S, d p * d l * pairMoment a p l := by
  have h (p : ℕ) (hp : p ∈ S) :
      (∑ l ∈ S, d p * d l * pairMoment a p l) =
        (∑ l ∈ S, d p * a p * (d l * a l)) + d p ^ 2 * a p * (1 - a p) := by
    simp only [pairMoment, mul_add, sum_add_distrib, mul_ite, mul_zero, sum_ite_eq, hp,
      ite_true]
    rw [← mul_sum]
    congr 1
    · rw [mul_sum]
      exact sum_congr rfl fun l _ => by ring
    · ring
  rw [sum_congr rfl h, sum_add_distrib, model, sub_sq, one_pow, mul_one, sq, sum_mul_sum]
  ring

def discrepancy (N r : ℕ) (S : Finset ℕ) (a d : ℕ → ℝ) : ℝ :=
  2 * (∑ p ∈ S, d p * (size N r * a p - hits N r p)) +
    ∑ p ∈ S, ∑ l ∈ S, d p * d l * (joint N r p l - size N r * pairMoment a p l)

theorem finite_formula (N r : ℕ) (S : Finset ℕ) (a d : ℕ → ℝ) :
    energy N r S d = size N r * model S a d + discrepancy N r S a d := by
  have h₁ (p : ℕ) : d p * (size N r * a p - hits N r p) =
      size N r * (d p * a p) - d p * hits N r p := by ring
  have h₂ (p l : ℕ) : d p * d l * (joint N r p l - size N r * pairMoment a p l) =
      d p * d l * joint N r p l - size N r * (d p * d l * pairMoment a p l) := by ring
  rw [energy_expand, model_expand, discrepancy, mass]
  simp only [h₁, h₂, sum_sub_distrib, ← mul_sum]
  ring

/-- Explicit local weights for even N, with no independence assumption on the row. -/
theorem selberg_formula {N : ℕ} (he : Even N) (r z : ℕ) :
    let S := sievingPrimes r z
    let a := density N
    let d := coeff S a
    form N r (plan r z d).family (plan r z d).weight =
      size N r / factor S a + discrepancy N r S a d := by
  intro S a d
  have ha : ∀ p ∈ S, a p ∈ Set.Ico (0:ℝ) 1 := by
    intro p hp
    refine ⟨?_, density_lt_one he hp⟩
    unfold a density
    split <;> positivity
  rw [form_plan, finite_formula N r S a d, (model_min ha d).1, mul_one_div]

end Article169.V13
