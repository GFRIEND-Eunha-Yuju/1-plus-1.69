import Route56.Graded56
import Route56.F04
import Route56.E07
import Route56.E15

/-! Tariff-weighted pairs. Each of the six rectangles uses its four corner
values of the upper sieve factor and both first logarithmic moments. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 7000000
open scoped Classical
namespace Article169.BF15
open Finset Real Sift Duo55 Charge55 GoldbachBelowTwo.Sieve Graded56
open BE07 (radius support)
variable {N p q i j : ℕ} {t : Finset ℕ}

private def edge (i : ℕ) := Tables.edges.getD i 0
private def spanQ (i : ℕ) := edge (i+1) - edge i
private def start (i j : ℕ) := (0.499899 - edge i - edge j)*1149/100
private def stepQ (i : ℕ) := (1149/100:ℚ) * spanQ i

-- Use the same pointwise Buchstab estimate as BE07, now at every corner.
private def cost (a : ℚ) : ℚ :=
  if a ≤ 3 then 3.562588 / a else
    let x := (a-3)/(a+1)
    3.563 / a * (1 + 0.75*(a-3) - 1.462 * (2*(x+x^3/3)))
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

private def A (i j : ℕ) := cost (start i j) + 1/10^6
private def B (i j : ℕ) := (A (i+1) j - A i j)/spanQ i
private def C (i j : ℕ) := (A i (j+1) - A i j)/spanQ j
private def D (i j : ℕ) :=
  (A (i+1) (j+1) - A (i+1) j - A i (j+1) + A i j)/(spanQ i * spanQ j)
private def fee (i j : ℕ) : ℚ := (tariff [i,j] : ℚ)/10^7
private def corner (a : ℚ) (v : ℚ) : Prop := 2 ≤ a ∧ a ≤ 5 ∧ cost a ≤ v - 1/10^6
private instance (a v : ℚ) : Decidable (corner a v) := by unfold corner; infer_instance

private theorem table : ∀ i ∈ range 3, ∀ j ∈ range 3,
    0 ≤ fee i j ∧ 0 ≤ A i j ∧ 0 ≤ B i j ∧ 0 ≤ C i j ∧ 0 ≤ D i j ∧
    corner (start i j) (A i j) ∧
    corner (start i j - stepQ i) (A i j + B i j * spanQ i) ∧
    corner (start i j - stepQ j) (A i j + C i j * spanQ j) ∧
    corner (start i j - stepQ i - stepQ j)
      (A i j + B i j * spanQ i + (C i j + D i j * spanQ i) * spanQ j) := by
  decide +kernel

private theorem corner_le {a v : ℚ} (h : corner a v) :
    buchstabF cBuchstab (a:ℝ) + 1/10^6 ≤ (v:ℝ) := by
  have ht := (Rat.cast_le (K := ℝ)).mpr h.2.2
  push_cast at ht
  exact le_sub_iff_add_le.mp ((upper (by linarith only [h.1]) h.2.1).trans ht)

private theorem segment {r u l m b : ℝ} (hm : 0 ≤ m)
    (hu : 0 ≤ u) (hb : u ≤ b) (hr : 2 ≤ r - 11.49*b)
    (ha : buchstabF cBuchstab r + 1/10^6 ≤ l)
    (hz : buchstabF cBuchstab (r - 11.49*b) + 1/10^6 ≤ l + m*b) :
    buchstabF cBuchstab (r - 11.49*u) + 1/10^6 ≤ l + m*u := by
  have h := BE15.secant (u := (100/1149)*m) (v := l + (100/1149)*m*r - 1/10^6)
    (by positivity) hr (s := r-11.49*u) (b := r) (by linarith only [hb])
    (by linarith only [hu]) (by linarith only [hz]) (by linarith only [ha])
  linarith only [h]

private def plane (i j : ℕ) (x y : ℝ) :=
  (A i j:ℝ) + (B i j:ℝ)*x + ((C i j:ℝ) + (D i j:ℝ)*x)*y

private theorem interpolate (hi : i < 3) (hj : j < 3) {x y : ℝ}
    (hx : 0 ≤ x) (hx' : x ≤ spanQ i) (hy : 0 ≤ y) (hy' : y ≤ spanQ j) :
    buchstabF cBuchstab ((start i j:ℝ) - 11.49*x - 11.49*y) + 1/10^6 ≤ plane i j x y := by
  obtain ⟨_,_,hb,hc,hd,h00,h10,h01,h11⟩ := table i (mem_range.mpr hi) j (mem_range.mpr hj)
  have b := (Rat.cast_le (K := ℝ)).mpr hb
  have c := (Rat.cast_le (K := ℝ)).mpr hc
  have d := (Rat.cast_le (K := ℝ)).mpr hd
  have h₀ := corner_le h00
  have h₁ := corner_le h10
  have h₂ := corner_le h01
  have h₃ := corner_le h11
  have r₁ := (Rat.cast_le (K := ℝ)).mpr h10.1
  have r₃ := (Rat.cast_le (K := ℝ)).mpr h11.1
  unfold stepQ at h₁ h₂ h₃ r₁ r₃
  push_cast at b c d h₁ h₂ h₃ r₁ r₃
  rw [show (1149:ℝ)/100 = 11.49 by norm_num] at h₁ h₂ h₃ r₁ r₃
  refine segment (b := (spanQ j:ℝ)) (m := (C i j:ℝ) + (D i j:ℝ)*x)
    (l := (A i j:ℝ) + (B i j:ℝ)*x) (by positivity) hy hy'
    (by linarith only [r₃,hx']) (segment b hx hx' r₁ h₀ h₁) ?_
  have last := segment (m := (B i j:ℝ) + (D i j:ℝ)*(spanQ j:ℝ))
    (add_nonneg b (mul_nonneg d (hy.trans hy'))) hx hx' (by linarith only [r₃] :
      2 ≤ (start i j:ℝ) - 11.49*spanQ j - 11.49*spanQ i) h₂
    (by rw [sub_right_comm]; linarith only [h₃])
  rw [sub_right_comm]
  linarith only [last]


private def gap (N i p : ℕ) := log p / log N - (edge i:ℝ)
private theorem gap_bounds (hn : threshold ≤ N) (hi : i < 3) (hp : p ∈ J12a.band N i) :
    0 ≤ gap N i p ∧ gap N i p ≤ spanQ i := by
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have h0 := zero_lt_one.trans hN
  have hl := log_pos hN
  have hpr := (Prime55.facts hn (mem_filter.mp hp).1).1
  have hp' : (0:ℝ) < p := by exact_mod_cast hpr.pos
  obtain ⟨hr,ho⟩ := mem_sdiff.mp (BL09.band_subset hn (by omega : i < 16) hp)
  have hp0 : Cut.z N (Range52.edge i) ≤ p := le_of_not_gt fun h =>
    ho (mem_filter.mpr ⟨mem_range.mpr h,hpr⟩)
  unfold gap spanQ
  rw [Rat.cast_sub, sub_le_sub_iff_right,sub_nonneg,le_div_iff₀ hl,div_le_iff₀ hl,
    ← log_rpow h0, ← log_rpow h0]
  exact ⟨log_le_log (by positivity) (Nat.ceil_le.mp hp0),
    log_le_log hp' (Nat.lt_ceil.mp (mem_range.mp (mem_filter.mp hr).1)).le⟩

private theorem factor (hn : threshold ≤ N) (hi : i < 3) (hj : j < 3)
    (hp : p ∈ J12a.band N i) (hq : q ∈ J12a.band N j) (hne : p ≠ q) :
    Kernel53.factor true N ordinary (radius N {p,q}) ≤ plane i j (gap N i p) (gap N j q) := by
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have h0 := zero_lt_one.trans hN
  have hl := log_pos hN
  have hp' : (0:ℝ) < p := by exact_mod_cast (Prime55.facts hn (mem_filter.mp hp).1).1.pos
  have hq' : (0:ℝ) < q := by exact_mod_cast (Prime55.facts hn (mem_filter.mp hq).1).1.pos
  obtain ⟨hx,hx'⟩ := gap_bounds hn hi hp
  obtain ⟨hy,hy'⟩ := gap_bounds hn hj hq
  have h := interpolate hi hj hx hx' hy hy'
  have hr := (Rat.cast_le (K := ℝ)).mpr
    (table i (mem_range.mpr hi) j (mem_range.mpr hj)).2.2.2.2.2.2.2.2.1
  unfold stepQ at hr
  push_cast at hr
  let t := (start i j:ℝ) - 11.49 * gap N i p - 11.49 * gap N j q
  have ht : 0 < t := by unfold t; linarith only [hx',hy',hr]
  have hd : (N:ℝ)^(0.499899 - (log p/log N + log q/log N)) ≤ radius N {p,q} := by
    rw [BE07.radius, modulus, prod_pair hne, Nat.cast_mul, rpow_sub h0, rpow_add h0,
      rpow_def_of_pos h0 (log p/log N), rpow_def_of_pos h0 (log q/log N),
      mul_div_cancel₀ _ hl.ne', mul_div_cancel₀ _ hl.ne', exp_log hp',exp_log hq']
  refine (BL07.ordinary_le hn hd ht ?_ le_rfl).trans h
  unfold t start gap ordinary
  push_cast
  exact le_of_eq (by ring)

private theorem local_nonneg (hp : p ∈ early N) : 0 ≤ Z13.a p :=
  div_nonneg zero_le_one (sub_nonneg.mpr (by exact_mod_cast (BD05.early_prime N p hp).one_le))

private def main (N : ℕ) (t : Finset ℕ) :=
  Ideal53.price true N (modulus t) ordinary (radius N t) (T09.X N)

private def weight (N : ℕ) (x : ℕ × ℕ) : ℝ :=
  let i := Tables.level N x.1
  let j := Tables.level N x.2
  (fee i j:ℝ) * plane i j (gap N i x.1) (gap N j x.2) * Z13.a x.1 * Z13.a x.2

private theorem coeffs (hi : i < 3) (hj : j < 3) :
    0 ≤ (fee i j:ℝ) ∧ 0 ≤ (A i j:ℝ) ∧ 0 ≤ (B i j:ℝ) ∧
      0 ≤ (C i j:ℝ) ∧ 0 ≤ (D i j:ℝ) := by
  obtain ⟨hf,ha,hb,hc,hd,_⟩ := table i (mem_range.mpr hi) j (mem_range.mpr hj)
  exact ⟨by exact_mod_cast hf, by exact_mod_cast ha, by exact_mod_cast hb,
    by exact_mod_cast hc, by exact_mod_cast hd⟩

private theorem weight_nonneg (hn : threshold ≤ N) {x : ℕ × ℕ} (hx : x ∈ early N ×ˢ early N) :
    0 ≤ weight N x := by
  obtain ⟨hp,hq⟩ := mem_product.mp hx
  have hi := (mem_filter.mp hp).2
  have hj := (mem_filter.mp hq).2
  have hu := (gap_bounds hn hi (mem_filter.mpr ⟨(mem_filter.mp hp).1,rfl⟩)).1
  have hv := (gap_bounds hn hj (mem_filter.mpr ⟨(mem_filter.mp hq).1,rfl⟩)).1
  obtain ⟨hf,ha,hb,hc,hd⟩ := coeffs hi hj
  refine mul_nonneg (mul_nonneg (mul_nonneg hf ?_) (local_nonneg hp)) (local_nonneg hq)
  unfold plane
  positivity

private theorem point (hn : threshold ≤ N) (he : Even N)
    (hp : p ∈ early N) (hq : q ∈ early N) (hne : p ≠ q) :
    rate N {p,q} * main N {p,q} ≤ (T09.X N * Q11.density (small N ordinary)) * weight N (p,q) := by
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
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hprice (mul_nonneg (local_nonneg hp)
    (local_nonneg hq))) (rate_bounds _ _).1).trans_eq ?_
  rw [BF04.pair hne]
  simp only [weight,fee,Rat.cast_div,Rat.cast_intCast,Rat.cast_pow,Rat.cast_ofNat]
  ring

/-- The two orientations of each pair occur in a single fiber. The diagonal
is discarded only after the comparison with nonnegative weights. -/
private theorem ordered (hn : threshold ≤ N) (he : Even N) :
    2 * (∑ t ∈ duo N, rate N t * main N t) ≤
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

private def first (N i : ℕ) := ∑ p ∈ J12a.band N i, gap N i p * Z13.a p
private def zero (N i : ℕ) := ∑ p ∈ J12a.band N i, Z13.a p
private def limit (i : ℕ) : ℚ :=
  spanQ i + 1/10^12 - edge i * (BL09.width i - 2/10^9)

private theorem moments_bound (hn : threshold ≤ N) (hi : i < 3) :
    0 ≤ zero N i ∧ zero N i ≤ (BL09.width i : ℝ) ∧
    0 ≤ first N i ∧ first N i ≤ (limit i : ℝ) := by
  have hi' : i < 16 := by omega
  have h0 : ∀ p ∈ J12a.band N i, 0 ≤ Z13.a p := fun p hp =>
    local_nonneg (mem_filter.mpr ⟨(mem_filter.mp hp).1,(mem_filter.mp hp).2.trans_lt hi⟩)
  refine ⟨sum_nonneg h0, BL09.band_numeric hn hi', sum_nonneg fun p hp =>
    mul_nonneg (gap_bounds hn hi hp).1 (h0 p hp), ?_⟩
  have h : 0 ≤ (edge i:ℝ) := le_trans (by norm_num : (0:ℝ) ≤ 0.01) (BL09.endpoints hi').1
  have ht := sub_le_sub (BE15.moment hn hi')
    (mul_le_mul_of_nonneg_left (BD11.band_numeric hn hi') h)
  unfold first gap Z13.a limit spanQ
  push_cast
  simp only [sub_mul,sum_sub_distrib,← mul_sum]
  simp only [mul_one_div]
  exact ht

private def budget (i j : ℕ) : ℚ :=
  fee i j * ((A i j * BL09.width i + B i j * limit i) * BL09.width j +
    (C i j * BL09.width i + D i j * limit i) * limit j)

private theorem rectangle (hn : threshold ≤ N) (hi : i < 3) (hj : j < 3) :
    (∑ q ∈ J12a.band N j, ∑ p ∈ J12a.band N i, weight N (p,q)) ≤ (budget i j:ℝ) := by
  have he :
      (∑ q ∈ J12a.band N j, ∑ p ∈ J12a.band N i, weight N (p,q)) =
      (fee i j:ℝ) * (((A i j:ℝ)*zero N i + (B i j:ℝ)*first N i)*zero N j +
        ((C i j:ℝ)*zero N i + (D i j:ℝ)*first N i)*first N j) := by
    unfold zero first
    rw [mul_sum (s := J12a.band N j),mul_sum (s := J12a.band N j),← sum_add_distrib,mul_sum]
    refine sum_congr rfl fun q hq => ?_
    simp only [mul_sum,← sum_add_distrib,sum_mul]
    refine sum_congr rfl fun p hp => ?_
    simp only [weight,plane,(mem_filter.mp hp).2,(mem_filter.mp hq).2]
    ring
  rw [he]
  obtain ⟨hf,ha,hb,hc,hd⟩ := coeffs hi hj
  obtain ⟨hi0,hiu,hi1,hiv⟩ := moments_bound hn hi
  obtain ⟨hj0,hju,hj1,hjv⟩ := moments_bound hn hj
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
    (∑ i ∈ range 3, ∑ j ∈ range 3, budget i j) ≤ 2 * (0.549652251 : ℚ) := by
  decide +kernel

private theorem mass (hn : threshold ≤ N) :
    (∑ x ∈ early N ×ˢ early N, weight N x) ≤ 2 * 0.549652251 := by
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
      0.549652251 * (T09.X N * Q11.density (small N ordinary)) := by
  have h := mul_le_mul_of_nonneg_right (mass hn)
    (mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le)
  change (∑ t ∈ duo N, rate N t * main N t) ≤ _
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

/-- All pair prices use the same bound for the distribution error. -/
theorem density_bound (hn : threshold ≤ N) (he : Even N) :
    weighted N ≤ 0.549652251 * (T09.X N * Q11.density (small N ordinary)) +
      216 * totalErr N := by
  have herr : (∑ t ∈ duo N, rate N t * err N t) ≤ 216 * totalErr N := by
    have h := mul_le_mul_of_nonneg_left (error hn he) (by norm_num : (0:ℝ) ≤ 12)
    rw [mul_sum] at h
    refine le_trans (sum_le_sum fun t _ =>
      mul_le_mul_of_nonneg_right (rate_bounds N t).2 (show 0 ≤ err N t from abs_nonneg _)) ?_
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

theorem explicit_error (hn : threshold ≤ N) (he : Even N) :
    weighted N ≤ 7.091807316 * H N + 216 * totalErr N := by
  have hl : 0 < log N := by linarith only [K15.huge hn]
  have hc : 0 < CN N := by linarith only [Sector.cn N]
  have h := (mul_le_mul_of_nonneg_left (BD10.density hn he) (BL01.mass_nonneg N)).trans
    (mul_le_mul_of_nonneg_right (BL01.mass_le hn) (by positivity))
  refine (density_bound hn he).trans (add_le_add ?_ le_rfl)
  refine (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 0.549652251)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (by norm_num : (0.549652251:ℝ) * 1.000001 * 12.90234 ≤ 7.091807316) (P13.hpos (above hn)).le)
  unfold H
  exact le_of_eq (by ring)

theorem bound_strong (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    Graded56.weighted N ≤ 7.091807317 * H N := by
  linarith only [explicit_error hn he, Band55.small_error hn hb, P13.hpos (above hn)]

theorem bound (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    Graded56.weighted N ≤ 7.5 * H N :=
  (bound_strong hn he hb).trans (mul_le_mul_of_nonneg_right (by norm_num)
    (P13.hpos (above hn)).le)

end Article169.BF15
