import Route59.Base59
import Route57.M04

/-! Separate the minimum weight on ordered first-band pairs. The product-level
count pays for the constant part. Only the two nonnegative logarithmic excesses
need the fixed-level kernel and the first Mertens moment. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3200000
open scoped Classical

namespace Article169.BP05
open Finset Sift Anchor57
open private Article169.BM04.price_pair from Route57.M04

variable {N p : ℕ}

private def gap (N p : ℕ) : ℝ := V04.size N p - ordinary
private def excess (N : ℕ) (x : ℕ × ℕ) := gap N x.1 + gap N x.2
private def main (N : ℕ) (x : ℕ × ℕ) := excess N x * Z13.a x.1 * Z13.a x.2

private theorem gap_bounds (hp : p ∈ J12a.band N 0) :
    0 ≤ gap N p ∧ gap N p ≤ 0.018 := by
  obtain ⟨hl,hu⟩ := BM19.band_size hp
  exact ⟨sub_nonneg.mpr hl, (sub_le_sub hu.le (le_refl ordinary)).trans (by norm_num [ordinary])⟩

private theorem pos (hn : threshold ≤ N) (hp : p ∈ J12a.band N 0) : 0 ≤ Z13.a p := by
  have h := (Prime55.facts hn (mem_filter.mp hp).1).1
  exact div_nonneg zero_le_one (sub_nonneg.mpr (by exact_mod_cast h.one_le))

/-- Use the lower reciprocal mass for the subtracted endpoint. -/
private theorem moment (hn : threshold ≤ N) :
    (∑ p ∈ J12a.band N 0, gap N p * Z13.a p) ≤ 0.00163340626732 := by
  have hm := BE15.moment hn (by decide : 0 < 16)
  rw [show Range52.edge 0 = 100/1149 by norm_num [Range52.edge, Tables.edges, List.getD],
    show Range52.edge (0+1) = 0.105 by norm_num [Range52.edge, Tables.edges, List.getD]] at hm
  have hl : 0.187682162 ≤ ∑ p ∈ J12a.band N 0, Z13.a p := BD11.band0 hn
  have hu : (∑ p ∈ J12a.band N 0, V04.size N p * Z13.a p) ≤ 0.105 - 100/1149 + 1/10^12 := by
    simpa only [V04.size, Z13.a, mul_one_div] using hm
  simp only [gap, ordinary, sub_mul, sum_sub_distrib, ← mul_sum]
  linarith only [hl, hu]

private theorem rectangle (N : ℕ) (s : Finset ℕ) :
    (∑ x ∈ s ×ˢ s, main N x) =
      2 * (∑ p ∈ s, gap N p * Z13.a p) * (∑ p ∈ s, Z13.a p) := by
  have h (p q : ℕ) : main N (p,q) =
      (gap N p * Z13.a p) * Z13.a q + Z13.a p * (gap N q * Z13.a q) := by
    unfold main excess
    ring
  simp only [sum_product, h, sum_add_distrib, ← mul_sum, ← sum_mul]
  ring

/-- Only the nonnegative main term is extended across the diagonal. -/
private theorem main_bound (hn : threshold ≤ N) :
    (∑ x ∈ pairs N 0, main N x) ≤ 0.00061312244589 := by
  refine le_trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) ?_) ?_
  · intro x hx _
    obtain ⟨hp,hq⟩ := mem_product.mp hx
    exact mul_nonneg (mul_nonneg (add_nonneg (gap_bounds hp).1 (gap_bounds hq).1)
      (pos hn hp)) (pos hn hq)
  rw [rectangle]
  have hu : (∑ p ∈ J12a.band N 0, Z13.a p) ≤ 0.187682164 := by
    refine (BL09.band_numeric hn (by decide : 0 < 16)).trans ?_
    norm_num [BL09.width, List.getD]
  exact (mul_le_mul (mul_le_mul_of_nonneg_left (moment hn) (by norm_num : (0:ℝ) ≤ 2))
    hu (sum_nonneg fun _ hp ↦ pos hn hp) (by norm_num)).trans (by norm_num)

private theorem cap_bound : (BM10.cap 0 : ℝ) ≤ 1.187530333334 := by
  have h : BM10.cap 0 ≤ (1.187530333334 : ℚ) := by decide +kernel
  simpa only [Rat.cast_ofScientific] using (Rat.cast_le (K := ℝ)).mpr h

private theorem point (hn : threshold ≤ N) (he : Even N) {x : ℕ × ℕ} (hx : x ∈ pairs N 0) :
    excess N x * actual N x ≤
      12.902353 * H N * 1.187530333334 * main N x + err N 0 {x.1,x.2} := by
  obtain ⟨hm,hne⟩ := mem_filter.mp hx
  obtain ⟨hp,hq⟩ := mem_product.mp hm
  have pp := (Prime55.facts hn (mem_filter.mp hp).1).1
  have pq := (Prime55.facts hn (mem_filter.mp hq).1).1
  have h0 : 0 ≤ excess N x := add_nonneg (gap_bounds hp).1 (gap_bounds hq).1
  have h1 : excess N x ≤ 1 :=
    (add_le_add (gap_bounds hp).2 (gap_bounds hq).2).trans (by norm_num)
  have hf := (BM10.factor hn (by decide : 0 < 16)).trans cap_bound
  have hi := Article169.BM04.price_pair hn he pp pq hne hf (by norm_num)
  have ht := (Test53.tests hn he (by norm_num [ordinary] : 0 < ordinary)
    (modulus {x.1,x.2}) (levelD N 0)).2
  have ha : actual N x ≤
      Ideal53.price true N (modulus {x.1,x.2}) ordinary (levelD N 0) (T09.X N) +
        err N 0 {x.1,x.2} := by
    refine ht.trans ?_
    rw [add_comm, ← sub_le_iff_le_add]
    exact le_abs_self _
  refine (mul_le_mul_of_nonneg_left ha h0).trans ?_
  rw [mul_add]
  refine add_le_add ?_ (mul_le_of_le_one_left (abs_nonneg _) h1)
  exact (mul_le_mul_of_nonneg_left hi h0).trans_eq (by unfold main Z13.a; ring)

private theorem residual (hn : threshold ≤ N) (he : Even N) :
    (∑ x ∈ pairs N 0, excess N x * actual N x) ≤
      0.0093942226057 * H N + 6 * Charge55.totalErr N := by
  have hi : 0 < 16 := by decide
  have hh := P13.hpos (above hn)
  refine (sum_le_sum fun _ hx ↦ point hn he hx).trans ?_
  rw [sum_add_distrib, ← mul_sum]
  refine add_le_add ?_ (BM08.error hn he hi (BM06.eligible hn hi) (fun _ ht ↦ BM07.size hn hi ht))
  refine (mul_le_mul_of_nonneg_left (main_bound hn) (by positivity)).trans ?_
  linarith only [hh]

/-- The two sieve levels contribute separate absolute discrepancy bounds. -/
theorem weighted_strong (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    (∑ x ∈ pairs N 0, (V04.size N x.1 + V04.size N x.2 - 0.1165) * actual N x) ≤
      0.037260742201 * H N := by
  have hsplit :
      (∑ x ∈ pairs N 0, (V04.size N x.1 + V04.size N x.2 - 0.1165) * actual N x) =
      (2 * ordinary - 0.1165) * block N 0 + ∑ x ∈ pairs N 0, excess N x * actual N x := by
    rw [block, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun x _ ↦ ?_
    unfold excess gap
    ring
  rw [hsplit, ordinary]
  have hu : BE11.base N ≤ 12.902353 * H N := Integrated56.product hn he
  linarith only [BN07.block_upper hn he, hu, residual hn he, Band55.small_error hn hb,
    P13.hpos (above hn)]

/-- Ordered first-band pairs with their actual logarithmic weight. -/
theorem weighted (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    (∑ x ∈ pairs N 0, (V04.size N x.1 + V04.size N x.2 - 0.1165) * actual N x) ≤
      0.038 * H N :=
  (weighted_strong hn he hb).trans (mul_le_mul_of_nonneg_right (by norm_num)
    (P13.hpos (above hn)).le)

end Article169.BP05
