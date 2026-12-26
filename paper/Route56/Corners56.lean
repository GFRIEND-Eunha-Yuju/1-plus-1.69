import Route56.Switch56
import Route56.F15

/-! Integrate the switch-adjusted pair prices at the four corners of each band rectangle. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 7500000
set_option maxRecDepth 32768
open scoped Classical
namespace Article169.Corners56
open Finset Real Sift Duo55 Charge55 GoldbachBelowTwo.Sieve Common56
open BE07 (radius support)
open private Article169.BF15.A
  Article169.BF15.B
  Article169.BF15.C
  Article169.BF15.D
  Article169.BF15.table
  Article169.BF15.gap
  Article169.BF15.gap_bounds
  Article169.BF15.plane
  Article169.BF15.local_nonneg
  Article169.BF15.main
  Article169.BF15.factor
  Article169.BF15.limit
  Article169.BF15.first
  Article169.BF15.zero
  Article169.BF15.moments_bound
  Article169.BF15.error
  Article169.BF15.err from Route56.F15

variable {N p q i j : ℕ} {t : Finset ℕ}
private def fee (i j : ℕ) : ℚ := (tariff [i,j] : ℚ)/10^7

private def weight (N : ℕ) (x : ℕ × ℕ) : ℝ :=
  let i := Tables.level N x.1
  let j := Tables.level N x.2
  (fee i j:ℝ) * Article169.BF15.plane i j (Article169.BF15.gap N i x.1) (Article169.BF15.gap N j x.2) * Z13.a x.1 * Z13.a x.2

private theorem coeffs (hi : i < 3) (hj : j < 3) :
    0 ≤ (fee i j:ℝ) ∧ 0 ≤ (Article169.BF15.A i j:ℝ) ∧ 0 ≤ (Article169.BF15.B i j:ℝ) ∧
      0 ≤ (Article169.BF15.C i j:ℝ) ∧ 0 ≤ (Article169.BF15.D i j:ℝ) := by
  obtain ⟨_,ha,hb,hc,hd,_⟩ := Article169.BF15.table i (mem_range.mpr hi) j (mem_range.mpr hj)
  have hf : 0 ≤ fee i j := div_nonneg (by exact_mod_cast (bounds [i,j]).1) (by norm_num)
  exact ⟨by exact_mod_cast hf, by exact_mod_cast ha, by exact_mod_cast hb,
    by exact_mod_cast hc, by exact_mod_cast hd⟩

private theorem weight_nonneg (hn : threshold ≤ N) {x : ℕ × ℕ} (hx : x ∈ early N ×ˢ early N) :
    0 ≤ weight N x := by
  obtain ⟨hp,hq⟩ := mem_product.mp hx
  have hi := (mem_filter.mp hp).2
  have hj := (mem_filter.mp hq).2
  have hu := (Article169.BF15.gap_bounds hn hi (mem_filter.mpr ⟨(mem_filter.mp hp).1,rfl⟩)).1
  have hv := (Article169.BF15.gap_bounds hn hj (mem_filter.mpr ⟨(mem_filter.mp hq).1,rfl⟩)).1
  obtain ⟨hf,ha,hb,hc,hd⟩ := coeffs hi hj
  refine mul_nonneg (mul_nonneg (mul_nonneg hf ?_) (Article169.BF15.local_nonneg hp)) (Article169.BF15.local_nonneg hq)
  unfold Article169.BF15.plane
  positivity

private theorem point (hn : threshold ≤ N) (he : Even N)
    (hp : p ∈ early N) (hq : q ∈ early N) (hne : p ≠ q) :
    rate N {p,q} * Article169.BF15.main N {p,q} ≤ (T09.X N * Q11.density (small N ordinary)) * weight N (p,q) := by
  have h := Article169.BF15.factor hn (mem_filter.mp hp).2 (mem_filter.mp hq).2
    (mem_filter.mpr ⟨(mem_filter.mp hp).1,rfl⟩)
    (mem_filter.mpr ⟨(mem_filter.mp hq).1,rfl⟩) hne
  have hprice := mul_le_mul_of_nonneg_left h
    (mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le)
  rw [mul_assoc (T09.X N) _ (Kernel53.factor _ _ _ _)] at hprice
  have hv : (1:ℝ) / (modulus {p,q}).totient = Z13.a p * Z13.a q := by
    have pr : ∀ r ∈ ({p,q} : Finset ℕ), r.Prime := by
      intro r hr
      rcases mem_insert.mp hr with rfl | hr
      · exact BD05.early_prime N _ hp
      · rw [mem_singleton.mp hr]
        exact BD05.early_prime N _ hq
    rw [← Z13.rho_eq pr, Y05.rho, prod_pair hne]
  have hh : Article169.BF15.main N {p,q} = scalar N (radius N {p,q}) * (1 / ((modulus {p,q}).totient:ℝ)) := by
    unfold Article169.BF15.main Ideal53.price scalar
    ring
  rw [hh,hv]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hprice (mul_nonneg (Article169.BF15.local_nonneg hp)
    (Article169.BF15.local_nonneg hq))) (rate_bounds _ _).1).trans_eq ?_
  rw [Common56.pair hne]
  simp only [weight,fee,Rat.cast_div,Rat.cast_intCast,Rat.cast_pow,Rat.cast_ofNat]
  ring

/-- The two orientations of each pair occur in a single fiber. The diagonal
is discarded only after the comparison with nonnegative weights. -/
private theorem ordered (hn : threshold ≤ N) (he : Even N) :
    2 * (∑ t ∈ duo N, rate N t * Article169.BF15.main N t) ≤
      (T09.X N * Q11.density (small N ordinary)) * ∑ x ∈ early N ×ˢ early N, weight N x := by
  let S := early N ×ˢ early N
  let f := fun x : ℕ × ℕ => (T09.X N * Q11.density (small N ordinary)) * weight N x
  let g := fun x : ℕ × ℕ => ({x.1,x.2} : Finset ℕ)
  have hn0 : ∀ x ∈ S, 0 ≤ f x := fun _ h => mul_nonneg
    (mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le) (weight_nonneg hn h)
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
    refine add_le_add (point hn he hp hq hpq) ?_
    rw [pair_comm p q]
    exact point hn he hq hp hpq.symm
  · rw [sum_fiberwise_eq_sum_filter]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun x h _ => hn0 x h

private def budget (i j : ℕ) : ℚ :=
  fee i j * ((Article169.BF15.A i j * BL09.width i + Article169.BF15.B i j * Article169.BF15.limit i) * BL09.width j +
    (Article169.BF15.C i j * BL09.width i + Article169.BF15.D i j * Article169.BF15.limit i) * Article169.BF15.limit j)

private theorem rectangle (hn : threshold ≤ N) (hi : i < 3) (hj : j < 3) :
    (∑ q ∈ J12a.band N j, ∑ p ∈ J12a.band N i, weight N (p,q)) ≤ (budget i j:ℝ) := by
  have he :
      (∑ q ∈ J12a.band N j, ∑ p ∈ J12a.band N i, weight N (p,q)) =
      (fee i j:ℝ) * (((Article169.BF15.A i j:ℝ)*Article169.BF15.zero N i + (Article169.BF15.B i j:ℝ)*Article169.BF15.first N i)*Article169.BF15.zero N j +
        ((Article169.BF15.C i j:ℝ)*Article169.BF15.zero N i + (Article169.BF15.D i j:ℝ)*Article169.BF15.first N i)*Article169.BF15.first N j) := by
    unfold Article169.BF15.zero Article169.BF15.first
    rw [mul_sum (s := J12a.band N j),mul_sum (s := J12a.band N j),← sum_add_distrib,mul_sum]
    refine sum_congr rfl fun q hq => ?_
    simp only [mul_sum,← sum_add_distrib,sum_mul]
    refine sum_congr rfl fun p hp => ?_
    simp only [weight,Article169.BF15.plane,(mem_filter.mp hp).2,(mem_filter.mp hq).2]
    ring
  rw [he]
  obtain ⟨hf,ha,hb,hc,hd⟩ := coeffs hi hj
  obtain ⟨hi0,hiu,hi1,hiv⟩ := Article169.BF15.moments_bound hn hi
  obtain ⟨hj0,hju,hj1,hjv⟩ := Article169.BF15.moments_bound hn hj
  unfold budget
  push_cast
  exact mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul (add_le_add (mul_le_mul_of_nonneg_left hiu ha)
      (mul_le_mul_of_nonneg_left hiv hb)) hju hj0
        (add_nonneg (mul_nonneg ha (hi0.trans hiu)) (mul_nonneg hb (hi1.trans hiv))))
    (mul_le_mul (add_le_add (mul_le_mul_of_nonneg_left hiu hc)
      (mul_le_mul_of_nonneg_left hiv hd)) hjv hj1
        (add_nonneg (mul_nonneg hc (hi0.trans hiu)) (mul_nonneg hd (hi1.trans hiv))))) hf

/-- All nine orientations, with the three diagonal classes counted at half weight. -/
private theorem numeric :
    (∑ i ∈ range 3, ∑ j ∈ range 3, budget i j) ≤ 2 * (0.589966105 : ℚ) := by
  decide +kernel

private theorem mass (hn : threshold ≤ N) :
    (∑ x ∈ early N ×ˢ early N, weight N x) ≤ 2 * 0.589966105 := by
  have hn' := (Rat.cast_le (K := ℝ)).mpr numeric
  push_cast at hn'
  have hm : ∀ p ∈ early N, Tables.level N p ∈ range 3 :=
    fun p hp => mem_range.mpr (mem_filter.mp hp).2
  have hb (i : ℕ) (hi : i ∈ range 3) :
      (early N).filter (fun p => Tables.level N p = i) = J12a.band N i := by
    ext p
    simp only [early, J12a.band, mem_filter]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.trans_lt (mem_range.mp hi)⟩,h.2⟩⟩
  norm_num only [Rat.cast_ofScientific] at hn' ⊢
  refine le_trans ?_ hn'
  rw [sum_product, ← sum_fiberwise_of_maps_to hm]
  refine sum_le_sum fun i hi => ?_
  rw [sum_comm, ← sum_fiberwise_of_maps_to hm]
  refine sum_le_sum fun j hj => ?_
  rw [hb i hi, hb j hj]
  exact rectangle hn (mem_range.mp hi) (mem_range.mp hj)

theorem main_bound (hn : threshold ≤ N) (he : Even N) :
    (∑ t ∈ duo N, rate N t * Ideal53.price true N (modulus t) ordinary (radius N t) (T09.X N)) ≤
      0.589966105 * (T09.X N * Q11.density (small N ordinary)) := by
  have h := mul_le_mul_of_nonneg_right (mass hn)
    (mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le)
  change (∑ t ∈ duo N, rate N t * Article169.BF15.main N t) ≤ _
  linarith only [ordered hn he,h]

/-- All pair prices use the same bound for the distribution error. -/
theorem density_bound (hn : threshold ≤ N) (he : Even N) :
    weighted N ≤ 0.589966105 * (T09.X N * Q11.density (small N ordinary)) +
      198 * totalErr N := by
  have herr : (∑ t ∈ duo N, rate N t * Article169.BF15.err N t) ≤ 198 * totalErr N := by
    have h := mul_le_mul_of_nonneg_left (Article169.BF15.error hn he) (by norm_num : (0:ℝ) ≤ 11)
    rw [mul_sum] at h
    refine le_trans (sum_le_sum fun t _ =>
      mul_le_mul_of_nonneg_right (rate_bounds N t).2 (show 0 ≤ Article169.BF15.err N t from abs_nonneg _)) ?_
    exact h.trans_eq (by ring)
  refine le_trans ?_ (add_le_add (main_bound hn he) herr)
  rw [← sum_add_distrib]
  unfold weighted
  refine sum_le_sum fun t _ => ?_
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (rate_bounds N t).1
  refine (Test53.tests hn he (by norm_num [ordinary] : 0 < ordinary)
    (modulus t) (radius N t)).2.trans ?_
  rw [add_comm, ← sub_le_iff_le_add]
  exact le_abs_self _


theorem pair_bound (hn : threshold ≤ N) (he : Even N) :
    Common56.weighted N ≤ 7.61195095 * H N + 198 * totalErr N := by
  refine (density_bound hn he).trans (add_le_add ?_ le_rfl)
  exact (mul_le_mul_of_nonneg_left (Integrated56.product hn he)
    (by norm_num : (0:ℝ) ≤ 0.589966105)).trans (by linarith only [P13.hpos (above hn)])

theorem lower (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    48.91130681 * H N < sumAP N (small N ordinary) (Joint.combined N) := by
  refine lt_of_lt_of_le ?_ (Switch56.ledger hn)
  linarith only [Integrated56.root hn he hb,BE04.shifted hn he hb,
    Integrated56.corrected hn he,pair_bound hn he,Band55.small_error hn hb,P13.hpos (above hn)]

end Article169.Corners56
