import Route56.Integrated56
import Route56.E09
import Route56.E10
import Route56.E11
import Route56.F19

/-! Use one debit for the switch to the shifted root and six pair charges. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 7000000
open scoped Classical
namespace Article169.Common56
open Finset Real Sift Duo55 Charge55 BE07
open private Article169.BE07.cap_nonneg Article169.BE07.local_nonneg
  Article169.BE07.weight Article169.BE07.point Article169.BE07.weight_nonneg
  Article169.BE07.main Article169.BE07.err Article169.BE07.error from Route56.E07

variable {N p q i j : ℕ} {t : Finset ℕ}

def tariff := BE10.debitPair true
def rate (N : ℕ) (t : Finset ℕ) : ℝ :=
  (tariff (Core53.labels (Tables.level N) t) : ℝ) / 10^7
def weighted (N : ℕ) : ℝ :=
  ∑ t ∈ duo N, rate N t * V04.restricted N ordinary (fun _ => 1) (modulus t)

theorem bounds (x : List ℕ) : 0 ≤ tariff x ∧ tariff x ≤ 110000000 := by
  unfold tariff BE10.debitPair
  split <;> norm_num

theorem rate_bounds (N : ℕ) (t : Finset ℕ) : 0 ≤ rate N t ∧ rate N t ≤ 11 := by
  have h := bounds (Core53.labels (Tables.level N) t)
  have h0 : (0:ℝ) ≤ tariff (Core53.labels (Tables.level N) t) := by exact_mod_cast h.1
  have h1 : (tariff (Core53.labels (Tables.level N) t) : ℝ) ≤ 110000000 := by exact_mod_cast h.2
  unfold rate
  constructor <;> linarith only [h0,h1]

private theorem swap (a b : ℕ) : tariff [a,b] = tariff [b,a] := by
  rcases a with _ | (_ | (_ | a)) <;> rcases b with _ | (_ | (_ | b)) <;> rfl

private theorem off_pair {s : List ℕ} (h : s.length ≠ 2) : tariff s = 0 := by
  unfold tariff BE10.debitPair
  split <;> simp_all

/-- Permuting the labels preserves the graded tariff, including ties. -/
theorem tariff_perm {s t : List ℕ} (h : s.Perm t) :
    tariff s = tariff t := by
  suffices ∀ l : List ℕ, tariff (l ++ s) = tariff (l ++ t) from this []
  induction h with
  | nil => exact fun _ => rfl
  | cons a _ ih =>
    intro l
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using ih (l ++ [a])
  | swap a b r =>
    intro l
    by_cases hl : l = [] ∧ r = []
    · obtain ⟨rfl,rfl⟩ := hl
      exact swap _ _
    · have hn : l.length ≠ 0 ∨ r.length ≠ 0 := by
        simpa only [ne_eq, List.length_eq_zero_iff, not_and_or] using hl
      rw [off_pair (by simp only [List.length_append, List.length_cons]; omega),
        off_pair (by simp only [List.length_append, List.length_cons]; omega)]
  | trans _ _ ih ik => exact fun l => (ih l).trans (ik l)

/-- The unordered pair of distinct primes has the tariff of either ordering. -/
theorem pair {N p q : ℕ} (h : p ≠ q) :
    rate N {p,q} = (tariff [Tables.level N p,Tables.level N q] : ℝ) / 10^7 := by
  have hp : ({p,q} : Finset ℕ).toList.Perm [p,q] := by
    refine (List.perm_ext_iff_of_nodup (nodup_toList _) (by simp [h])).mpr ?_
    intro x
    simp
  have hl : (Core53.labels (Tables.level N) {p,q}).Perm [Tables.level N p, Tables.level N q] :=
    (List.perm_insertionSort (· ≤ ·) _).trans (hp.map (Tables.level N))
  rw [rate, tariff_perm hl]


private def cost (i j : ℕ) : ℝ :=
  ((tariff [i,j]:ℝ) / 10^7) * (cap i j : ℝ)
private def fee (N : ℕ) (x : ℕ × ℕ) :=
  cost (Tables.level N x.1) (Tables.level N x.2) * Z13.a x.1 * Z13.a x.2

private theorem cost_nn (hi : i < 3) (hj : j < 3) : 0 ≤ cost i j :=
  mul_nonneg (div_nonneg (by exact_mod_cast (bounds [i,j]).1) (by norm_num)) (Article169.BE07.cap_nonneg hi hj)

private theorem fee_nn {x : ℕ × ℕ} (hx : x ∈ early N ×ˢ early N) : 0 ≤ fee N x := by
  obtain ⟨hp,hq⟩ := mem_product.mp hx
  exact mul_nonneg (mul_nonneg (cost_nn (mem_filter.mp hp).2 (mem_filter.mp hq).2)
    (Article169.BE07.local_nonneg hp)) (Article169.BE07.local_nonneg hq)

private theorem price_pair (hn : threshold ≤ N) (he : Even N)
    (hp : p ∈ early N) (hq : q ∈ early N) (hne : p ≠ q) :
    rate N {p,q} * Article169.BE07.main N {p,q} ≤
      (T09.X N * Q11.density (small N ordinary)) * fee N (p,q) := by
  refine (mul_le_mul_of_nonneg_left (Article169.BE07.point hn he hp hq hne) (rate_bounds N _).1).trans_eq ?_
  rw [pair hne]
  unfold fee cost Article169.BE07.weight
  ring

private theorem numeric :
    (∑ i ∈ range 3, ∑ j ∈ range 3,
      ((tariff [i,j]:ℚ)/10^7 * cap i j) * BL09.width i * BL09.width j)
      ≤ 2 * (0.613214964 : ℚ) := by decide +kernel

/-- The two orientations of each pair occur in a single fiber. The diagonal
is discarded only after the comparison with nonnegative weights. -/
private theorem ordered (hn : threshold ≤ N) (he : Even N) :
    2 * (∑ t ∈ duo N, rate N t * Article169.BE07.main N t) ≤
      (T09.X N * Q11.density (small N ordinary)) * ∑ x ∈ early N ×ˢ early N, fee N x := by
  let S := early N ×ˢ early N
  let f := fun x : ℕ × ℕ => (T09.X N * Q11.density (small N ordinary)) * fee N x
  let g := fun x : ℕ × ℕ => ({x.1,x.2} : Finset ℕ)
  have hn0 : ∀ x ∈ S, 0 ≤ f x := fun _ h => mul_nonneg
    (mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le) (fee_nn h)
  rw [mul_sum, mul_sum]
  refine le_trans (b := ∑ t ∈ duo N, ∑ x ∈ S with g x = t, f x) (sum_le_sum ?_) ?_
  · intro t ht
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp ht
    obtain ⟨p,q,hpq,rfl⟩ := card_eq_two.mp hc
    have hp := hs (mem_insert_self _ _)
    have hq := hs (mem_insert_of_mem (mem_singleton_self _))
    have sub : {(p,q),(q,p)} ⊆ S.filter (fun x => g x = {p,q}) := by
      intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · exact mem_filter.mpr ⟨mem_product.mpr ⟨hp,hq⟩,rfl⟩
      · rw [mem_singleton.mp hx]
        exact mem_filter.mpr ⟨mem_product.mpr ⟨hq,hp⟩,pair_comm _ _⟩
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f := f) sub
      (fun x h _ => hn0 x (mem_filter.mp h).1))
    rw [sum_pair (show (p,q) ≠ (q,p) by simp [hpq]),two_mul]
    refine add_le_add (price_pair hn he hp hq hpq) ?_
    rw [pair_comm p q]
    exact price_pair hn he hq hp hpq.symm
  · rw [sum_fiberwise_eq_sum_filter]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun x h _ => hn0 x h

private theorem mass (hn : threshold ≤ N) :
    (∑ x ∈ early N ×ˢ early N, fee N x) ≤ 2 * 0.613214964 := by
  have hn' := (Rat.cast_le (K := ℝ)).mpr numeric
  push_cast at hn'
  have hm : ∀ p ∈ early N, Tables.level N p ∈ range 3 :=
    fun p hp => mem_range.mpr (mem_filter.mp hp).2
  have hb (i : ℕ) (hi : i ∈ range 3) :
      (early N).filter (fun p => Tables.level N p = i) = J12a.band N i := by
    ext p
    simp only [early, J12a.band, mem_filter]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.trans_lt (mem_range.mp hi)⟩,h.2⟩⟩
  have h0 (i : ℕ) : 0 ≤ Z10.mass (J12a.band N i) :=
    Z10.mass_nonneg _ fun _ h => (F18.mem_late.mp (mem_filter.mp (mem_filter.mp h).1).1).1
  have h1 (i : ℕ) (hi : i ∈ range 3) :
      Z10.mass (J12a.band N i) ≤ (BL09.width i:ℝ) :=
    BL09.band_numeric hn ((mem_range.mp hi).trans (by decide : 3 < 16))
  norm_num only [Rat.cast_ofScientific] at hn' ⊢
  refine le_trans ?_ hn'
  rw [sum_product, ← sum_fiberwise_of_maps_to hm]
  refine sum_le_sum fun i hi => ?_
  rw [sum_comm, ← sum_fiberwise_of_maps_to hm]
  refine sum_le_sum fun j hj => ?_
  have hc := cost_nn (mem_range.mp hi) (mem_range.mp hj)
  norm_num [cost] at hc
  refine le_trans ?_ (mul_le_mul (mul_le_mul_of_nonneg_left (h1 i hi) hc)
    (h1 j hj) (h0 j) (mul_nonneg hc ((h0 i).trans (h1 i hi))))
  rw [hb i hi, hb j hj]
  simp only [Z10.mass,mul_sum,sum_mul]
  refine sum_le_sum fun q hq => sum_le_sum fun p hp => ?_
  norm_num [fee,cost,Z13.a,(mem_filter.mp hp).2,(mem_filter.mp hq).2]

theorem main_bound (hn : threshold ≤ N) (he : Even N) :
    (∑ t ∈ duo N, rate N t * Ideal53.price true N (modulus t) ordinary (radius N t) (T09.X N)) ≤
      0.613214964 * (T09.X N * Q11.density (small N ordinary)) := by
  have h := mul_le_mul_of_nonneg_right (mass hn)
    (mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le)
  change (∑ t ∈ duo N, rate N t * Article169.BE07.main N t) ≤ _
  linarith only [ordered hn he,h]


theorem bound (hn : threshold ≤ N) (he : Even N) :
    weighted N ≤ 7.91191594 * H N + 198 * totalErr N := by
  have h₁ := (main_bound hn he).trans (mul_le_mul_of_nonneg_left (Integrated56.product hn he)
    (by norm_num : (0:ℝ) ≤ 0.613214964))
  have h₂ := mul_le_mul_of_nonneg_left (Article169.BE07.error hn he) (show (0:ℝ) ≤ 11 by norm_num)
  refine le_trans ?_ (add_le_add (h₁.trans (by linarith only [P13.hpos (above hn)]))
    (h₂.trans_eq (by ring)))
  rw [mul_sum,← sum_add_distrib]
  refine sum_le_sum fun t _ => ?_
  have h : V04.restricted N ordinary (fun _ => 1) (modulus t) ≤ Article169.BE07.main N t + Article169.BE07.err N t := by
    refine (Test53.tests hn he (by norm_num [ordinary] : 0 < ordinary)
      (modulus t) (radius N t)).2.trans ?_
    rw [add_comm, ← sub_le_iff_le_add]
    exact le_abs_self _
  refine (mul_le_mul_of_nonneg_left h (rate_bounds N t).1).trans ?_
  rw [mul_add]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (rate_bounds N t).2 (abs_nonneg _))

end Article169.Common56
