import Route60.Pool60

/-! Integrate the reciprocal branch over the sixteen oriented rectangles in Q12.
The same discrepancy estimate covers all pairs, with the radius chosen per modulus.
We adapt the oriented rectangle argument in Route58.N05 to bands 3–6.
The diagonal stays as a saving and the tariff is rounded only after summation. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 9000000
open scoped Classical
namespace Article169.R64A09
open Finset Real Sift Thin Tables Angle Pricing Charge55 GoldbachBelowTwo.Sieve BQ12
open private Article169.BP15.location from Route59.P15
open private Article169.BM15.chord from Route57.M15
open private Article169.BQ12.fits Article169.BQ12.prime Article169.BQ12.support
  Article169.BQ12.actual from Route60.Q12
variable {N i j p q : ℕ}

private def edge (i : ℕ) := Tables.edges.getD i 0
private def spanQ (i : ℕ) := edge (i+1) - edge i
private def start (i j : ℕ) := (0.499899 - edge i - edge j)*1149/100
private def stepQ (i : ℕ) := (1149/100:ℚ) * spanQ i
private def A (i j : ℕ) := 3.5621452 / start i j + 1/10^6
private def B (i j : ℕ) := (A (i+1) j - A i j)/spanQ i
private def C (i j : ℕ) := (A i (j+1) - A i j)/spanQ j
private def D (i j : ℕ) :=
  (A (i+1) (j+1) - A (i+1) j - A i (j+1) + A i j)/(spanQ i * spanQ j)

private def corner (a v : ℚ) : Prop :=
  1 ≤ a ∧ a ≤ 3 ∧ 3.5621452 / a + 1/10^6 ≤ v
private instance (a v : ℚ) : Decidable (corner a v) := by
  unfold corner
  infer_instance

private theorem table : ∀ i ∈ Ico 3 7, ∀ j ∈ Ico 3 7,
    0 ≤ A i j ∧ 0 ≤ B i j ∧ 0 ≤ C i j ∧ 0 ≤ D i j ∧
    corner (start i j) (A i j) ∧
    corner (start i j - stepQ i) (A i j + B i j * spanQ i) ∧
    corner (start i j - stepQ j) (A i j + C i j * spanQ j) ∧
    corner (start i j - stepQ i - stepQ j)
      (A i j + B i j * spanQ i + (C i j + D i j * spanQ i) * spanQ j) := by
  decide +kernel

private theorem corner_le {a v : ℚ} (h : corner a v) :
    buchstabF cBuchstab (a:ℝ) + 1/10^6 ≤ (v:ℝ) := by
  obtain ⟨ha,hb,hv⟩ := h
  have ha' : (0:ℝ) < a := by exact_mod_cast (zero_lt_one.trans_le ha)
  have hv' := (Rat.cast_le (K := ℝ)).mpr hv
  push_cast at hv'
  rw [buchstabF_on_zero_three _ ha' (by exact_mod_cast hb)]
  exact (add_le_add (div_le_div_of_nonneg_right BP15.constant_upper ha'.le) le_rfl).trans hv'

private theorem segment {r u l m b : ℝ} (hm : 0 ≤ m)
    (hu : 0 ≤ u) (hb : u ≤ b) (hr : 1 ≤ r - 11.49*b) (hr' : r ≤ 3)
    (ha : buchstabF cBuchstab r + 1/10^6 ≤ l)
    (hz : buchstabF cBuchstab (r - 11.49*b) + 1/10^6 ≤ l + m*b) :
    buchstabF cBuchstab (r - 11.49*u) + 1/10^6 ≤ l + m*u := by
  have h := Article169.BM15.chord (u := (100/1149)*m) (v := l + (100/1149)*m*r - 1/10^6)
    (by positivity) (zero_lt_one.trans_le hr) (Or.inr hr') (s := r-11.49*u)
    (by linarith only [hb]) (by linarith only [hu]) (by linarith only [hz]) (by linarith only [ha])
  linarith only [h]

private def plane (i j : ℕ) (x y : ℝ) :=
  (A i j:ℝ) + (B i j:ℝ)*x + ((C i j:ℝ) + (D i j:ℝ)*x)*y

private theorem interpolate (hi : i ∈ Ico 3 7) (hj : j ∈ Ico 3 7) {x y : ℝ}
    (hx : 0 ≤ x) (hx' : x ≤ spanQ i) (hy : 0 ≤ y) (hy' : y ≤ spanQ j) :
    buchstabF cBuchstab ((start i j:ℝ) - 11.49*x - 11.49*y) + 1/10^6 ≤ plane i j x y := by
  obtain ⟨_,hb,hc,hd,h00,h10,h01,h11⟩ := table i hi j hj
  have b := (Rat.cast_le (K := ℝ)).mpr hb
  have c := (Rat.cast_le (K := ℝ)).mpr hc
  have d := (Rat.cast_le (K := ℝ)).mpr hd
  have top : (start i j:ℝ) ≤ 3 := by exact_mod_cast h00.2.1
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
    (by linarith only [r₃,hx']) (by linarith only [top,hx]) (segment b hx hx' r₁ top h₀ h₁) ?_
  have last := segment (m := (B i j:ℝ) + (D i j:ℝ)*(spanQ j:ℝ))
    (add_nonneg b (mul_nonneg d (hy.trans hy'))) hx hx' (by linarith only [r₃] :
      1 ≤ (start i j:ℝ) - 11.49*spanQ j - 11.49*spanQ i) (by linarith only [top,hy,hy']) h₂
    (by rw [sub_right_comm]; linarith only [h₃])
  rw [sub_right_comm]
  linarith only [last]

private theorem in_strip (hi : i ∈ Ico 3 7) (hp : p ∈ J12a.band N i) : p ∈ strip N :=
  mem_filter.mpr ⟨(mem_filter.mp hp).1,(mem_filter.mp hp).2.symm ▸ mem_Ico.mp hi⟩

private theorem rate_nn (hp : p ∈ strip N) : 0 ≤ Z13.a p :=
  div_nonneg zero_le_one (sub_nonneg.mpr (by exact_mod_cast (Article169.BQ12.prime hp).one_le))

private def gap (N i p : ℕ) := log p / log N - (edge i:ℝ)
private theorem gap_bounds (hn : threshold ≤ N) (hi : i ∈ Ico 3 7) (hp : p ∈ J12a.band N i) :
    0 ≤ gap N i p ∧ gap N i p ≤ spanQ i := by
  unfold gap spanQ
  rw [Rat.cast_sub, sub_le_sub_iff_right,sub_nonneg]
  exact Article169.BP15.location hn ((mem_Ico.mp hi).2.trans (by decide)) hp

private theorem factor (hn : threshold ≤ N) (hi : i ∈ Ico 3 7) (hj : j ∈ Ico 3 7)
    (hp : p ∈ J12a.band N i) (hq : q ∈ J12a.band N j) (hne : p ≠ q) :
    Kernel53.factor true N ordinary (BE07.radius N {p,q}) ≤ plane i j (gap N i p) (gap N j q) := by
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have h0 := zero_lt_one.trans hN
  have hl := log_pos hN
  have hp' : (0:ℝ) < p := by exact_mod_cast (Article169.BQ12.prime (in_strip hi hp)).pos
  have hq' : (0:ℝ) < q := by exact_mod_cast (Article169.BQ12.prime (in_strip hj hq)).pos
  obtain ⟨hx,hx'⟩ := gap_bounds hn hi hp
  obtain ⟨hy,hy'⟩ := gap_bounds hn hj hq
  have h := interpolate hi hj hx hx' hy hy'
  have hr := (Rat.cast_le (K := ℝ)).mpr
    (table i hi j hj).2.2.2.2.2.2.2.1
  unfold stepQ at hr
  push_cast at hr
  let t := (start i j:ℝ) - 11.49 * gap N i p - 11.49 * gap N j q
  have ht : 0 < t := by unfold t; linarith only [hx',hy',hr]
  have hd : (N:ℝ)^(0.499899 - (log p/log N + log q/log N)) ≤ BE07.radius N {p,q} := by
    rw [BE07.radius, modulus, prod_pair hne, Nat.cast_mul, rpow_sub h0, rpow_add h0,
      rpow_def_of_pos h0 (log p/log N), rpow_def_of_pos h0 (log q/log N),
      mul_div_cancel₀ _ hl.ne', mul_div_cancel₀ _ hl.ne', exp_log hp',exp_log hq']
  refine (BL07.ordinary_le hn hd ht ?_ le_rfl).trans h
  unfold t start gap ordinary
  push_cast
  exact le_of_eq (by ring)

private def first (N i : ℕ) := ∑ p ∈ J12a.band N i, gap N i p * Z13.a p
private def zero (N i : ℕ) := ∑ p ∈ J12a.band N i, Z13.a p
private def limit (i : ℕ) : ℚ :=
  spanQ i + 1/10^12 - edge i * (BL09.width i - 2/10^9)

private theorem moments_bound (hn : threshold ≤ N) (hi : i ∈ Ico 3 7) :
    0 ≤ zero N i ∧ zero N i ≤ (BL09.width i : ℝ) ∧
    0 ≤ first N i ∧ first N i ≤ (limit i : ℝ) := by
  have hu : i < 16 := (mem_Ico.mp hi).2.trans (by decide)
  have h0 : ∀ p ∈ J12a.band N i, 0 ≤ Z13.a p := fun _ hp ↦ rate_nn (in_strip hi hp)
  refine ⟨sum_nonneg h0, BL09.band_numeric hn hu, sum_nonneg fun p hp ↦
    mul_nonneg (gap_bounds hn hi hp).1 (h0 p hp), ?_⟩
  have h : 0 ≤ (edge i:ℝ) := le_trans (by norm_num : (0:ℝ) ≤ 0.01) (BL09.endpoints hu).1
  have ht := sub_le_sub (BE15.moment hn hu)
    (mul_le_mul_of_nonneg_left (BD11.band_numeric hn hu) h)
  unfold first gap Z13.a limit spanQ
  push_cast
  simp only [sub_mul,sum_sub_distrib,← mul_sum]
  simp only [mul_one_div]
  exact ht

private def piece (N i j : ℕ) (x : ℕ × ℕ) :=
  plane i j (gap N i x.1) (gap N j x.2) * Z13.a x.1 * Z13.a x.2

private def grid := Ico 3 7 ×ˢ Ico 3 7
private def entry (N : ℕ) (x y : ℕ × ℕ) :=
  if x ∈ J12a.band N y.1 ×ˢ J12a.band N y.2 then piece N y.1 y.2 x else 0
private def weight (N : ℕ) (x : ℕ × ℕ) := ∑ y ∈ grid, entry N x y

private theorem coeffs (hi : i ∈ Ico 3 7) (hj : j ∈ Ico 3 7) :
    0 ≤ (A i j:ℝ) ∧ 0 ≤ (B i j:ℝ) ∧
      0 ≤ (C i j:ℝ) ∧ 0 ≤ (D i j:ℝ) := by
  obtain ⟨ha,hb,hc,hd,_⟩ := table i hi j hj
  exact ⟨by exact_mod_cast ha, by exact_mod_cast hb,
    by exact_mod_cast hc, by exact_mod_cast hd⟩

private theorem entry_nonneg (hn : threshold ≤ N) (x y : ℕ × ℕ) (hy : y ∈ grid) :
    0 ≤ entry N x y := by
  obtain ⟨hi,hj⟩ := mem_product.mp hy
  unfold entry
  split
  · rename_i hx
    obtain ⟨hp,hq⟩ := mem_product.mp hx
    have hu := (gap_bounds hn hi hp).1
    have hv := (gap_bounds hn hj hq).1
    obtain ⟨ha,hb,hc,hd⟩ := coeffs hi hj
    refine mul_nonneg (mul_nonneg ?_
      (rate_nn (in_strip hi hp)))
      (rate_nn (in_strip hj hq))
    unfold plane
    positivity
  · exact le_rfl

private def main (N : ℕ) (t : Finset ℕ) :=
  Ideal53.price true N (modulus t) ordinary (BE07.radius N t) (T09.X N)

private theorem covers (hp : p ∈ strip N) : ∃ i ∈ Ico 3 7, p ∈ J12a.band N i :=
  ⟨level N p,mem_Ico.mpr (mem_filter.mp hp).2,mem_filter.mpr ⟨(mem_filter.mp hp).1,rfl⟩⟩

private theorem pair_point (hn : threshold ≤ N) (he : Even N)
    (hp : p ∈ strip N) (hq : q ∈ strip N) (hne : p ≠ q) :
    main N {p,q} ≤ (T09.X N * Q11.density (small N ordinary)) * weight N (p,q) := by
  obtain ⟨i,hi,hp'⟩ := covers hp
  obtain ⟨j,hj,hq'⟩ := covers hq
  have hl := single_le_sum (entry_nonneg hn (p,q))
    (show (i,j) ∈ grid from mem_product.mpr ⟨hi,hj⟩)
  change (if (p,q) ∈ J12a.band N i ×ˢ J12a.band N j then piece N i j (p,q) else 0) ≤ _ at hl
  rw [ite_eq_left (mem_product.mpr ⟨hp',hq'⟩)] at hl
  have h0 := mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hl h0)
  have hv : (1:ℝ) / (modulus {p,q}).totient = Z13.a p * Z13.a q := by
    have pr : ∀ r ∈ ({p,q} : Finset ℕ), r.Prime := by
      intro r hr
      simp only [mem_insert,mem_singleton] at hr
      rcases hr with rfl | rfl
      · exact Article169.BQ12.prime hp
      · exact Article169.BQ12.prime hq
    rw [← Z13.rho_eq pr, Y05.rho, prod_pair hne]
  have hm : main N {p,q} = (T09.X N * Q11.density (small N ordinary)) *
      (Kernel53.factor true N ordinary (BE07.radius N {p,q}) * (1 / ((modulus {p,q}).totient:ℝ))) := by
    unfold main Ideal53.price
    ring
  rw [hm,hv]
  apply mul_le_mul_of_nonneg_left _ h0
  unfold piece
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (factor hn hi hj hp' hq' hne) (rate_nn hp)) (rate_nn hq)

/-- The two-prime test never needs a repeated prime. Keep the whole diagonal saving. -/
def diagonal (N : ℕ) :=
  ∑ x ∈ strip N ×ˢ strip N with x.1 = x.2,
    (T09.X N * Q11.density (small N ordinary)) * weight N x

theorem diagonal_nonneg (hn : threshold ≤ N) (he : Even N) : 0 ≤ diagonal N :=
  sum_nonneg fun x _ ↦ mul_nonneg
    (mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le)
    (sum_nonneg (entry_nonneg hn x))

private theorem ordered (hn : threshold ≤ N) (he : Even N) :
    2 * (∑ t ∈ pairs N, main N t) + diagonal N ≤
      (T09.X N * Q11.density (small N ordinary)) * ∑ x ∈ strip N ×ˢ strip N, weight N x := by
  let S := strip N ×ˢ strip N
  let f := fun x : ℕ × ℕ ↦ (T09.X N * Q11.density (small N ordinary)) * weight N x
  let g := fun x : ℕ × ℕ ↦ ({x.1,x.2} : Finset ℕ)
  have hn0 : ∀ x ∈ S, 0 ≤ f x := fun x _ ↦ mul_nonneg
    (mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le) (sum_nonneg (entry_nonneg hn x))
  rw [mul_sum, mul_sum,add_comm]
  have hd : diagonal N + (∑ x ∈ S with ¬x.1 = x.2, f x) = ∑ x ∈ S, f x :=
    sum_filter_add_sum_filter_not S (fun x ↦ x.1 = x.2) f
  refine le_trans (add_le_add le_rfl ?_) hd.le
  refine le_trans (b := ∑ t ∈ pairs N, ∑ x ∈ S with g x = t, f x) (sum_le_sum ?_) ?_
  · intro t ht
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp ht
    obtain ⟨p,q,hpq,rfl⟩ := card_eq_two.mp hc
    have hp := hs (mem_insert_self _ _)
    have hq := hs (mem_insert_of_mem (mem_singleton_self _))
    have sub : {(p,q),(q,p)} ⊆ S.filter (fun x ↦ g x = {p,q}) := by
      intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · exact mem_filter.mpr ⟨mem_product.mpr ⟨hp,hq⟩,rfl⟩
      · rw [mem_singleton.mp hx]
        exact mem_filter.mpr ⟨mem_product.mpr ⟨hq,hp⟩,pair_comm _ _⟩
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f := f) sub
      (fun x h _ ↦ hn0 x (mem_filter.mp h).1))
    rw [sum_pair (show (p,q) ≠ (q,p) by simp [hpq]),two_mul]
    refine add_le_add (pair_point hn he hp hq hpq) ?_
    rw [pair_comm p q]
    exact pair_point hn he hq hp hpq.symm
  · rw [sum_fiberwise_eq_sum_filter]
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun x h _ ↦ hn0 x (mem_filter.mp h).1)
    rintro ⟨p,q⟩ h
    obtain ⟨hs,ht⟩ := mem_filter.mp h
    refine mem_filter.mpr ⟨hs,?_⟩
    change p ≠ q
    intro heq
    have hc : ({p,q} : Finset ℕ).card = 2 := (mem_powersetCard.mp ht).2
    simp [heq] at hc

private def budget (i j : ℕ) : ℚ :=
  ((A i j * BL09.width i + B i j * limit i) * BL09.width j +
    (C i j * BL09.width i + D i j * limit i) * limit j)

private theorem rectangle (hn : threshold ≤ N) (hi : i ∈ Ico 3 7) (hj : j ∈ Ico 3 7) :
    (∑ q ∈ J12a.band N j, ∑ p ∈ J12a.band N i, piece N i j (p,q)) ≤ (budget i j:ℝ) := by
  have he :
      (∑ q ∈ J12a.band N j, ∑ p ∈ J12a.band N i, piece N i j (p,q)) =
      (((A i j:ℝ)*zero N i + (B i j:ℝ)*first N i)*zero N j +
        ((C i j:ℝ)*zero N i + (D i j:ℝ)*first N i)*first N j) := by
    unfold zero first
    rw [mul_sum (s := J12a.band N j),mul_sum (s := J12a.band N j),← sum_add_distrib]
    refine sum_congr rfl fun q _ ↦ ?_
    simp only [mul_sum,← sum_add_distrib,sum_mul]
    refine sum_congr rfl fun p _ ↦ ?_
    simp only [piece,plane]
    ring
  rw [he]
  obtain ⟨ha,hb,hc,hd⟩ := coeffs hi hj
  obtain ⟨hi0,hiu,hi1,hiv⟩ := moments_bound hn hi
  obtain ⟨hj0,hju,hj1,hjv⟩ := moments_bound hn hj
  unfold budget
  push_cast
  exact add_le_add
    (mul_le_mul (add_le_add (mul_le_mul_of_nonneg_left hiu ha)
      (mul_le_mul_of_nonneg_left hiv hb)) hju hj0
        (add_nonneg (mul_nonneg ha (hi0.trans hiu)) (mul_nonneg hb (hi1.trans hiv))))
    (mul_le_mul (add_le_add (mul_le_mul_of_nonneg_left hiu hc)
      (mul_le_mul_of_nonneg_left hiv hd)) hjv hj1
        (add_nonneg (mul_nonneg hc (hi0.trans hiu)) (mul_nonneg hd (hi1.trans hiv))))

private theorem numeric :
    (∑ i ∈ Ico 3 7, ∑ j ∈ Ico 3 7, budget i j) ≤ 2 * (0.083114525434 : ℚ) := by
  decide +kernel

private theorem mass (hn : threshold ≤ N) :
    (∑ x ∈ strip N ×ˢ strip N, weight N x) ≤ 2 * 0.083114525434 := by
  have h := (Rat.cast_le (K := ℝ)).mpr numeric
  push_cast at h
  norm_num only [Rat.cast_ofScientific] at h ⊢
  unfold weight grid
  rw [sum_comm, sum_product]
  refine le_trans ?_ h
  refine sum_le_sum fun i hi ↦ sum_le_sum fun j hj ↦ ?_
  change (∑ x ∈ strip N ×ˢ strip N,
    if x ∈ J12a.band N i ×ˢ J12a.band N j then piece N i j x else 0) ≤ _
  have hs : J12a.band N i ×ˢ J12a.band N j ⊆ strip N ×ˢ strip N :=
    fun x hx ↦ mem_product.mpr ⟨in_strip hi (mem_product.mp hx).1,
      in_strip hj (mem_product.mp hx).2⟩
  rw [← sum_filter, show (strip N ×ˢ strip N).filter (· ∈ J12a.band N i ×ˢ J12a.band N j) =
    J12a.band N i ×ˢ J12a.band N j by
      ext x
      rw [mem_filter, and_iff_right_of_imp (fun h ↦ hs h)], sum_product, sum_comm]
  exact rectangle hn hi hj

private theorem support (hn : threshold ≤ N) {t : Finset ℕ} (ht : t ∈ pairs N) :
    (modulus t:ℝ) * Kernel53.level N ordinary (BE07.radius N t) ≤
      (N:ℝ)^(0.499899:ℝ) := by
  obtain ⟨_,hk⟩ := Article169.BQ12.fits hn ht
  have hp : 0 < (modulus t : ℝ) := by exact_mod_cast T02.modulus_pos hk
  rw [mul_comm, ← le_div_iff₀ hp]
  refine max_le ?_ le_rfl
  rw [le_div_iff₀ hp, mul_comm]
  exact (mul_le_mul_of_nonneg_left (le_max_left _ _) hp.le).trans
    (Article169.BQ12.support hn ht)

/-- The four middle bands share one discrepancy sum even with adaptive radii. -/
theorem pair_bound (hn : threshold ≤ N) (he : Even N) :
    BQ12.second N ≤ 1.07237294658 * H N - diagonal N / 2 + 3 * totalErr N := by
  have h0 := mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  have hmain : (∑ t ∈ pairs N, main N t) ≤ 1.07237294658 * H N - diagonal N / 2 := by
    have h := (ordered hn he).trans (mul_le_mul_of_nonneg_left (mass hn) h0)
    linarith only [h,Integrated56.product hn he,P13.hpos (above hn)]
  have herr := BM17.mixed_abs_sum (s := pairs N) (D := BE07.radius N) hn
    (fun _ h ↦ Article169.BQ12.fits hn h) (fun _ h ↦ support hn h) true
    (by norm_num : (0:ℝ) ≤ 2) (fun _ _ ↦ BL17.beta_le_two hn he _ _)
  rw [Article169.BQ12.actual hn,show (3:ℝ) = 1+2 by norm_num]
  refine le_trans ?_ (add_le_add hmain herr)
  rw [← sum_add_distrib]
  refine sum_le_sum fun t _ ↦ (Test53.tests hn he
    (by norm_num [ordinary] : 0 < ordinary) (modulus t) (BE07.radius N t)).2.trans ?_
  rw [add_comm,← sub_le_iff_le_add]
  exact le_abs_self _

open private Article169.BQ12.pool Article169.BQ12.cost Article169.BQ12.total
  Article169.BQ12.bill Article169.BQ12.due Article169.BQ12.labels Article169.BQ12.high
  Article169.BQ12.pay_cap Article169.BQ12.high_bill Article169.BQ12.low_price
  Article169.BQ12.certified from Route60.Q12
open private Article169.BG12.high_of_all from Route57.G12

/-- Keep the exact Q12 tariff and its entire unspent credit. -/
theorem joint_error (hn : threshold ≤ N) (he : Even N) :
    Top.total N + 18 * (OffDiagonal.count N:ℝ) + BQ12.credit N ≤
      186.203769869799 * H N + 761 * totalErr N - 0.7539307 * diagonal N := by
  have ha : ∀ j : Fin 16, (Article169.BQ12.fee ∘ BG12.bin) j.val ≤ 150000000 := by decide +kernel
  have hb : (∑ i ∈ range 16, ((BQ12.fee ∘ BG12.bin) i : ℚ) / 10^7 * BE15.budget i) ≤
      211230646852771 / 10^14 := by decide +kernel
  have hr := (Rat.cast_le (K := ℝ)).mpr hb
  push_cast at hr
  have h := Article169.BQ12.cost hn he (BQ12.fee ∘ BG12.bin)
    (by norm_num : (0:ℝ) ≤ 2.11230646852771)
    (fun i hi ↦ ha ⟨i,hi⟩) (hr.trans (by norm_num))
  unfold Article169.BQ12.credit
  refine le_trans (Article169.BQ12.pool hn he (b := 2.4292453) (by norm_num) (by norm_num) _
    (Article169.BQ12.due N) (fun _ ↦ by unfold Article169.BQ12.due; positivity) ?_) ?_
  · intro p hp
    have hc : Article169.BQ12.bill N p ≤ max (W N (N-p)) 4.7547168 :=
      max_le (max_le (le_max_left _ _) (le_trans (by norm_num) (le_max_right _ _)))
        ((Article169.BQ12.pay_cap hp).trans (le_max_right _ _))
    rw [add_max]
    have hd : 0 ≤ Article169.BQ12.due N p := by unfold Article169.BQ12.due; positivity
    by_cases ha : ∀ i ∈ (Article169.BQ12.labels N p).map BG12.bin, 6 ≤ i
    · rw [ite_eq_left (show p ∈ Article169.BQ12.high N from Article169.BG12.high_of_all hn hp ha)]
      exact max_le (by linarith only [Article169.BQ12.high_bill hp ha,hd]) (by linarith only [hc])
    · have hh : (0:ℝ) ≤ if p ∈ Article169.BQ12.high N then 18-2.4292453 else 0 := by split <;> norm_num
      have hl := Article169.BQ12.low_price Article169.BQ12.certified hp ha
      exact max_le (by linarith only [hl,hc,hh]) (by linarith only [hc,hh])

  · rw [Article169.BQ12.total]
    linarith only [h,BP17.explicit_all hn he,BP12.mixed hn he,pair_bound hn he,
      Band55.total_nonneg N,P13.hpos (above hn)]

theorem joint (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    Top.total N + 18 * (OffDiagonal.count N:ℝ) + BQ12.credit N ≤ 186.2037698698 * H N := by
  linarith only [joint_error hn he,diagonal_nonneg hn he,Band55.small_error hn hb,
    P13.hpos (above hn)]

open Filter in
theorem eventual : ∀ᶠ N : ℕ in atTop, Even N →
    Top.total N + 18 * (OffDiagonal.count N:ℝ) + BQ12.credit N ≤ 186.2037698698 * H N := by
  filter_upwards [Prefix54.eventual,eventually_ge_atTop threshold] with N hb hn he
  exact joint hn he hb

#print axioms pair_bound
#print axioms joint_error
#print axioms joint
#print axioms eventual

end Article169.R64A09
