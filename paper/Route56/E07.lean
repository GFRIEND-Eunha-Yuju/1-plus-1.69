import Route55.Positive55
import Route55.D11

/-! Separate sieve levels for the six classes of unordered early pairs. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 24576
set_option maxHeartbeats 4000000
open scoped Classical
namespace Article169.BE07
open Finset Real Sift Duo55 Charge55 GoldbachBelowTwo.Sieve
variable {N p q i j : ℕ} {t : Finset ℕ}

private def anchor (i j : ℕ) : ℚ :=
  (0.499899 - Tables.edges.getD (i+1) 0 - Tables.edges.getD (j+1) 0) * 1149 / 100

/-- Beyond three use the first two positive terms in the logarithm series. -/
private def cost (a : ℚ) : ℚ :=
  if a ≤ 3 then 3.562588 / a else
    let x := (a-3)/(a+1)
    3.563 / a * (1 + 0.75*(a-3) - 1.462 * (2*(x+x^3/3)))

def cap (i j : ℕ) : ℚ := cost (anchor i j) + 1/10^6

private theorem table : ∀ i ∈ range 3, ∀ j ∈ range 3,
    0 < anchor i j ∧ anchor i j ≤ 5 ∧ 0 ≤ cap i j := by decide +kernel

private theorem numeric :
    (∑ i ∈ range 3, ∑ j ∈ range 3,
      cap i j * BL09.width i * BL09.width j) ≤ 2 * (0.111891502 : ℚ) := by decide +kernel

private theorem upper {a : ℚ} (ha : 0 < a) (hu : a ≤ 5) :
    buchstabF cBuchstab (a:ℝ) ≤ (cost a : ℝ) := by
  have ha0 : (0 : ℝ) < a := by exact_mod_cast ha
  unfold cost
  split
  · rename_i h
    rw [buchstabF_on_zero_three _ ha0 (by exact_mod_cast h)]
    push_cast
    exact div_le_div_of_nonneg_right BD07.constant_upper ha0.le
  · rename_i h
    have h3 : (3 : ℝ) ≤ a := by exact_mod_cast (le_of_not_ge h)
    have h5 : (a:ℝ) ≤ 5 := by exact_mod_cast hu
    let x : ℝ := (a-3 : ℝ)/(a+1)
    have hd : 0 < (a:ℝ)+1 := by linarith
    have hx : 0 ≤ x := div_nonneg (sub_nonneg.mpr h3) hd.le
    have hx' : x < 1 := (div_lt_one hd).mpr (by linarith)
    have he : (1+x)/(1-x) = ((a:ℝ)-1)/2 := by
      rw [div_eq_iff (by linarith : 1-x ≠ 0)]
      unfold x
      field_simp
      ring
    have hl := Real.sum_range_le_log_div hx hx' 2
    rw [he] at hl
    norm_num [sum_range_succ] at hl
    refine (BL19.F_le_recursion h3 h5 le_rfl).trans ?_
    dsimp only
    push_cast
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    unfold x at hl
    linarith only [hl]

/-- Use the available distribution level separately at each marked modulus. -/
def radius (N : ℕ) (t : Finset ℕ) : ℝ := (N:ℝ)^(0.499899:ℝ) / modulus t

theorem support (hn : threshold ≤ N) (ht : t ∈ duo N) :
    (modulus t:ℝ) * Kernel53.level N ordinary (radius N t) ≤ (N:ℝ)^(0.499899:ℝ) := by
  obtain ⟨k,hk⟩ := BD08.fits_some hn ht
  have hp : 0 < (modulus t : ℝ) := by exact_mod_cast T02.modulus_pos hk
  rw [mul_comm, ← le_div_iff₀ hp]
  refine max_le ?_ le_rfl
  rw [le_div_iff₀ hp, mul_comm]
  exact (mul_le_mul_of_nonneg_left (le_max_left _ _) hp.le).trans (BD06.size hn ht)

private theorem edge_le (hn : threshold ≤ N) (hp : p ∈ J12a.band N i) (hi : i < 3) :
    (p:ℝ) ≤ (N:ℝ)^(Range52.edge (i+1)) := by
  rw [BD11.band_eq hn (by omega : i < 16)] at hp
  have hh : p < Cut.z N (Range52.edge (i+1)) :=
    mem_range.mp (mem_filter.mp (mem_sdiff.mp (mem_filter.mp hp).1).1).1
  exact (Nat.lt_ceil.mp hh).le

theorem factor (hn : threshold ≤ N) (hi : i < 3) (hj : j < 3)
    (hp : p ∈ J12a.band N i) (hq : q ∈ J12a.band N j) (hne : p ≠ q) :
    Kernel53.factor true N ordinary (radius N {p,q}) ≤ (cap i j : ℝ) := by
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have h0 := zero_lt_one.trans hN
  have hd : (N:ℝ)^(BD15.power i - Range52.edge (j+1)) ≤ radius N {p,q} := by
    have pp := (F18.mem_late.mp (mem_filter.mp (mem_filter.mp hp).1).1).1.pos
    have pq := (F18.mem_late.mp (mem_filter.mp (mem_filter.mp hq).1).1).1.pos
    rw [radius, modulus, prod_pair hne, Nat.cast_mul, le_div_iff₀ (by positivity)]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul (edge_le hn hp hi) (edge_le hn hq hj)
      (by positivity) (by positivity)) (by positivity)).trans_eq ?_
    rw [← rpow_add h0, ← rpow_add h0, BD15.power]
    congr 1
    ring
  obtain ⟨ha,hb,_⟩ := table i (mem_range.mpr hi) j (mem_range.mpr hj)
  have ha' : (0:ℝ) < anchor i j := by exact_mod_cast ha
  rw [cap, Rat.cast_add, Rat.cast_div, Rat.cast_one, Rat.cast_pow, Rat.cast_ofNat]
  refine BL07.ordinary_le hn hd ha' ?_ (upper ha hb)
  unfold anchor BD15.power Range52.edge ordinary
  push_cast
  exact le_of_eq (by ring)

private theorem cap_nonneg (hi : i < 3) (hj : j < 3) : 0 ≤ (cap i j : ℝ) := by
  exact_mod_cast (table i (mem_range.mpr hi) j (mem_range.mpr hj)).2.2

private theorem local_nonneg (hp : p ∈ early N) : 0 ≤ Z13.a p :=
  div_nonneg zero_le_one (sub_nonneg.mpr (by exact_mod_cast (BD05.early_prime N p hp).one_le))

private def main (N : ℕ) (t : Finset ℕ) :=
  Ideal53.price true N (modulus t) ordinary (radius N t) (T09.X N)

private def weight (N : ℕ) (x : ℕ × ℕ) : ℝ :=
  (cap (Tables.level N x.1) (Tables.level N x.2) : ℝ) * Z13.a x.1 * Z13.a x.2

private theorem weight_nonneg {x : ℕ × ℕ} (hx : x ∈ early N ×ˢ early N) :
    0 ≤ weight N x := by
  obtain ⟨hp,hq⟩ := mem_product.mp hx
  exact mul_nonneg (mul_nonneg (cap_nonneg (mem_filter.mp hp).2 (mem_filter.mp hq).2)
    (local_nonneg hp)) (local_nonneg hq)

private theorem point (hn : threshold ≤ N) (he : Even N)
    (hp : p ∈ early N) (hq : q ∈ early N) (hne : p ≠ q) :
    main N {p,q} ≤ (T09.X N * Q11.density (small N ordinary)) * weight N (p,q) := by
  have h := factor hn (mem_filter.mp hp).2 (mem_filter.mp hq).2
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
  have hh : main N {p,q} = scalar N (radius N {p,q}) * (1 / ((modulus {p,q}).totient:ℝ)) := by
    unfold main Ideal53.price scalar
    ring
  rw [hh,hv]
  refine (mul_le_mul_of_nonneg_right hprice (mul_nonneg (local_nonneg hp)
    (local_nonneg hq))).trans_eq ?_
  unfold weight
  ring

/-- The two orientations of each pair occur in a single fiber. The diagonal
is discarded only after the comparison with nonnegative weights. -/
private theorem ordered (hn : threshold ≤ N) (he : Even N) :
    2 * (∑ t ∈ duo N, main N t) ≤
      (T09.X N * Q11.density (small N ordinary)) * ∑ x ∈ early N ×ˢ early N, weight N x := by
  let S := early N ×ˢ early N
  let f := fun x : ℕ × ℕ => (T09.X N * Q11.density (small N ordinary)) * weight N x
  let g := fun x : ℕ × ℕ => ({x.1,x.2} : Finset ℕ)
  have hn0 : ∀ x ∈ S, 0 ≤ f x := fun _ h => mul_nonneg
    (mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le) (weight_nonneg h)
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

private theorem mass (hn : threshold ≤ N) :
    (∑ x ∈ early N ×ˢ early N, weight N x) ≤ 2 * 0.111891502 := by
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
  have hc := cap_nonneg (mem_range.mp hi) (mem_range.mp hj)
  refine le_trans ?_ (mul_le_mul (mul_le_mul_of_nonneg_left (h1 i hi) hc)
    (h1 j hj) (h0 j) (mul_nonneg hc ((h0 i).trans (h1 i hi))))
  rw [hb i hi, hb j hj]
  simp only [Z10.mass,mul_sum,sum_mul]
  refine sum_le_sum fun q hq => sum_le_sum fun p hp => ?_
  simp only [weight,Z13.a,(mem_filter.mp hp).2,(mem_filter.mp hq).2,le_refl]

theorem main_bound (hn : threshold ≤ N) (he : Even N) :
    (∑ t ∈ duo N, Ideal53.price true N (modulus t) ordinary (radius N t) (T09.X N)) ≤
      0.111891502 * (T09.X N * Q11.density (small N ordinary)) := by
  have h := mul_le_mul_of_nonneg_right (mass hn)
    (mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le)
  change (∑ t ∈ duo N, main N t) ≤ _
  linarith only [ordered hn he,h]

private def err (N : ℕ) (t : Finset ℕ) :=
  |Kernel53.test true N (modulus t) ordinary (radius N t) (Kernel53.realAP N) - main N t|

/-- Varying the level inside each class does not increase the total error allowance. -/
private theorem error (hn : threshold ≤ N) (he : Even N) :
    (∑ t ∈ duo N, err N t) ≤ 18 * totalErr N := by
  have h : (∑ _k ∈ Double55.keys, ((1:ℝ) + 2) * totalErr N) = 18 * totalErr N := by
    rw [sum_const, show Double55.keys.card = 6 by decide, nsmul_eq_mul]
    norm_num
    ring
  rw [← h]
  refine le_trans (b := ∑ k ∈ Double55.keys,
    ∑ t ∈ (duo N).filter (· ∈ Scheme53.eligible N k), err N t) ?_ (sum_le_sum ?_)
  · simp only [sum_filter]
    rw [sum_comm (s := Double55.keys)]
    refine sum_le_sum fun t ht => ?_
    obtain ⟨k,hk,hk'⟩ := BD08.fits hn ht
    have hh := single_le_sum (f := fun j => if t ∈ Scheme53.eligible N j then err N t else 0)
      (fun j _ => by split <;> [exact abs_nonneg _; exact le_rfl])
      (show k ∈ Double55.keys from List.mem_toFinset.mpr hk')
    rwa [ite_eq_left hk] at hh
  · intro k _
    exact BL17.marks_abs_sum (D := radius N) (k := k) hn
      (fun _ ht => (mem_filter.mp ht).2)
      (fun _ ht => support hn (mem_filter.mp ht).1) true (by norm_num)
      (fun _ _ => BL04.beta hn he _)

/-- The finite moment estimate before imposing any distribution hypothesis. -/
theorem density_bound (hn : threshold ≤ N) (he : Even N) :
    moments N ≤ 0.111891502 * (T09.X N * Q11.density (small N ordinary)) +
      18 * totalErr N := by
  rw [BD03.moments_eq hn,pairSum]
  refine le_trans ?_ (add_le_add (main_bound hn he) (error hn he))
  rw [← sum_add_distrib]
  refine sum_le_sum fun t _ => (Test53.tests hn he (by norm_num [ordinary] : 0 < ordinary)
    (modulus t) (radius N t)).2.trans ?_
  rw [add_comm, ← sub_le_iff_le_add]
  exact le_abs_self _

theorem explicit_error (hn : threshold ≤ N) (he : Even N) :
    moments N ≤ 1.443664 * H N + 18 * totalErr N := by
  have hl : 0 < log N := by linarith only [K15.huge hn]
  have hc : 0 < CN N := by linarith only [Sector.cn N]
  have h := (mul_le_mul_of_nonneg_left (BD10.density hn he) (BL01.mass_nonneg N)).trans
    (mul_le_mul_of_nonneg_right (BL01.mass_le hn) (by positivity))
  refine (density_bound hn he).trans (add_le_add ?_ le_rfl)
  refine (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 0.111891502)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (by norm_num : (0.111891502:ℝ) * 1.000001 * 12.90234 ≤ 1.443664) (P13.hpos (above hn)).le)
  unfold H
  exact le_of_eq (by ring)

theorem bound_strong (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    moments N ≤ 1.443665 * H N := by
  linarith only [explicit_error hn he, Band55.small_error hn hb, P13.hpos (above hn)]

theorem bound (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    Duo55.moments N ≤ 1.48 * H N :=
  (bound_strong hn he hb).trans (mul_le_mul_of_nonneg_right (by norm_num)
    (P13.hpos (above hn)).le)

/-- The signed balance with the same hypotheses and the original pair penalty. -/
theorem lower (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    36.98785 * H N < sumAP N (small N ordinary) (Joint.combined N) := by
  refine lt_of_lt_of_le ?_ (BD04.ledger hn fun _ hp => Positive55.point hp)
  linarith only [Positive55.ordinary_lower hn he hb,
    BD15.singles_of_density hn he (by norm_num) (BD10.density hn he), explicit_error hn he,
    Band55.small_error hn hb, P13.hpos (above hn)]

end Article169.BE07
