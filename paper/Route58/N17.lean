import Route58.Base58

/-! Interpolate the reciprocal in each of three coordinates separately.
This retains the three first logarithmic moments instead of interpolating
only in the total logarithm of the modulus. -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 24576
set_option maxHeartbeats 5000000
open scoped Classical
namespace Article169.BN17
open Finset Filter Real Sift Duo55 Charge55 GoldbachBelowTwo.Sieve

variable {N p q r : ℕ} {S : Finset ℕ}

private def D : ℝ := 0.499899 - 3 * ordinary
private def x (N p : ℕ) : ℝ := log p / log N - ordinary

/-- The coefficients are rounded upward successively at the four distinct vertices. -/
private structure Box where
  h : ℝ
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  span : 3 * h < D
  ha : 0 ≤ a
  hb : 0 ≤ b
  hc : 0 ≤ c
  hd : 0 ≤ d
  v0 : 3.562588 * ordinary ≤ D * a
  v1 : a ≤ (D - h) * b
  v2 : 2 * b ≤ (D - 2 * h) * c
  v3 : 3 * c ≤ (D - 3 * h) * d

private def first : Box where
  h := 0.105 - ordinary
  a := 1.2983951821
  b := 5.879491731
  c := 57.9640610144
  d := 940.4711926144
  span := by norm_num [D,ordinary]
  ha := by norm_num
  hb := by norm_num
  hc := by norm_num
  hd := by norm_num
  v0 := by norm_num [D,ordinary]
  v1 := by norm_num [D,ordinary]
  v2 := by norm_num [D,ordinary]
  v3 := by norm_num [D,ordinary]

private def full : Box where
  h := 0.1345 - ordinary
  a := 1.2983951821
  b := 6.7859927483
  c := 94.3371624116
  d := 2935.834264202
  span := by norm_num [D,ordinary]
  ha := by norm_num
  hb := by norm_num
  hc := by norm_num
  hd := by norm_num
  v0 := by norm_num [D,ordinary]
  v1 := by norm_num [D,ordinary]
  v2 := by norm_num [D,ordinary]
  v3 := by norm_num [D,ordinary]

private def poly (B : Box) (u v w : ℝ) :=
  B.a + B.b * (u+v+w) + B.c * (u*v+v*w+w*u) + B.d * (u*v*w)

/-- After clearing the denominator, each coordinate contributes a
nonnegative multiple of its distance product to the two endpoints. -/
private theorem interpolate (B : Box) {u v w : ℝ}
    (hu : 0 ≤ u ∧ u ≤ B.h) (hv : 0 ≤ v ∧ v ≤ B.h) (hw : 0 ≤ w ∧ w ≤ B.h) :
    3.562588 * ordinary ≤ (D - (u+v+w)) * poly B u v w := by
  have h0 := sub_nonneg.mpr B.v0
  have h1 := sub_nonneg.mpr B.v1
  have h2 := sub_nonneg.mpr B.v2
  have h3 := sub_nonneg.mpr B.v3
  have hb := B.hb
  have hc := B.hc
  have hd := B.hd
  obtain ⟨hu,hu'⟩ := hu
  obtain ⟨hv,hv'⟩ := hv
  obtain ⟨hw,hw'⟩ := hw
  have tu := sub_nonneg.mpr hu'
  have tv := sub_nonneg.mpr hv'
  have tw := sub_nonneg.mpr hw'
  apply sub_nonneg.mp
  rw [show (D - (u+v+w)) * poly B u v w - 3.562588 * ordinary =
    (D * B.a - 3.562588 * ordinary) +
    ((D - B.h) * B.b - B.a) * (u+v+w) +
    ((D - 2*B.h) * B.c - 2*B.b) * (u*v+v*w+w*u) +
    ((D - 3*B.h) * B.d - 3*B.c) * (u*v*w) +
    u * (B.h-u) * (B.b+B.c*(v+w)+B.d*v*w) +
    v * (B.h-v) * (B.b+B.c*(w+u)+B.d*w*u) +
    w * (B.h-w) * (B.b+B.c*(u+v)+B.d*u*v) by unfold poly; ring]
  positivity

private theorem x_nonneg (hn : threshold ≤ N) (hp : p ∈ early N) : 0 ≤ x N p :=
  sub_nonneg.mpr (I17.late_range hn (mem_filter.mp (mem_filter.mp hp).1).1).1

private theorem ap_nonneg (hp : p ∈ early N) : 0 ≤ Z13.a p :=
  div_nonneg zero_le_one (sub_nonneg.mpr (by exact_mod_cast (BD05.early_prime N _ hp).one_le))

private theorem vertex (B : Box) (hn : threshold ≤ N) (hp : p ∈ early N)
    (hq : q ∈ early N) (hr : r ∈ early N)
    (hu : x N p ≤ B.h) (hv : x N q ≤ B.h) (hw : x N r ≤ B.h)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    Kernel53.factor true N ordinary (BE07.radius N {p,q,r}) ≤
      poly B (x N p) (x N q) (x N r) + 1/10^6 := by
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have h0 := zero_lt_one.trans hN
  let d := D - (x N p + x N q + x N r)
  have hd : 0 < d := by unfold d; linarith only [hu,hv,hw,B.span]
  have hD : d ≤ 3 * ordinary := by
    have he : D ≤ 3 * ordinary := by norm_num [D,ordinary]
    unfold d
    linarith only [he,x_nonneg hn hp,x_nonneg hn hq,x_nonneg hn hr]
  have exp_eq (t : ℕ) (ht : t ∈ early N) : (N:ℝ)^(ordinary + x N t) = t := by
    have ht' : 0 < (t:ℝ) := by exact_mod_cast (BD05.early_prime N _ ht).pos
    rw [x,add_sub_cancel, rpow_def_of_pos h0,mul_div_cancel₀ _ (log_pos hN).ne',exp_log ht']
  have hd' : (N:ℝ)^d ≤ BE07.radius N {p,q,r} := by
    rw [BE07.radius,modulus,prod_insert (by simp [hpq,hpr] : p ∉ ({q,r} : Finset ℕ)),
      prod_pair hqr,Nat.cast_mul,Nat.cast_mul,← exp_eq p hp,← exp_eq q hq,← exp_eq r hr,
      ← rpow_add h0,← rpow_add h0,← rpow_sub h0]
    exact le_of_eq (congrArg (fun t : ℝ => (N:ℝ)^t) (by unfold d D; ring))
  have ho : 0 < ordinary := by norm_num [ordinary]
  have hs := div_pos hd ho
  refine BL07.ordinary_le hn hd' hs (div_mul_cancel₀ _ ho.ne').le ?_
  rw [buchstabF_on_zero_three _ hs ((div_le_iff₀ ho).mpr hD)]
  refine (div_le_div_of_nonneg_right BD07.constant_upper hs.le).trans ?_
  rw [div_div_eq_mul_div, div_le_iff₀ hd, mul_comm _ d]
  exact interpolate B ⟨x_nonneg hn hp,hu⟩ ⟨x_nonneg hn hq,hv⟩ ⟨x_nonneg hn hr,hw⟩

private def mass (N : ℕ) (S : Finset ℕ) := ∑ p ∈ S, x N p * Z13.a p

private def price (B : Box) (M J : ℝ) :=
  (B.a + 1/10^6) * M^3 + 3*B.b * M^2*J + 3*B.c * M*J^2 + B.d * J^3

private def major (B : Box) (N : ℕ) (z : BG17.Triple) :=
  (poly B (x N z.1) (x N z.2.1) (x N z.2.2) + 1/10^6) *
    Z13.a z.1 * Z13.a z.2.1 * Z13.a z.2.2

/-- The multilinear polynomial integrates using just the mass and its first moment. -/
private theorem integrate (B : Box) (N : ℕ) (S : Finset ℕ) :
    (∑ z ∈ S ×ˢ S ×ˢ S, major B N z) = price B (Z10.mass S) (mass N S) := by
  let f := Z13.a
  let g := fun p => x N p * f p
  have h (p q r : ℕ) : major B N (p,q,r) =
      (B.a + 1/10^6) * (f p * f q * f r) +
      B.b * (g p * f q * f r + f p * g q * f r + f p * f q * g r) +
      B.c * (g p * g q * f r + f p * g q * g r + g p * f q * g r) +
      B.d * (g p * g q * g r) := by
    simp only [major,poly,f,g]
    ring
  change _ = price B (∑ p ∈ S, f p) (∑ p ∈ S, g p)
  simp only [sum_product,h,mul_add,sum_add_distrib,← mul_sum,← sum_mul,price]
  ring

private theorem main_le (B : Box) (hn : threshold ≤ N) (he : Even N) (hs : S ⊆ early N)
    (hx : ∀ p ∈ S, x N p ≤ B.h) {M J K : ℝ}
    (hm : Z10.mass S ≤ M) (hj : mass N S ≤ J) (hk : price B M J ≤ 6 * K) :
    (∑ t ∈ S.powersetCard 3, BG17.main N t) ≤
      K * (T09.X N * Q11.density (small N ordinary)) := by
  have hm0 := Z10.mass_nonneg S fun p hp => BD05.early_prime N _ (hs hp)
  have hj0 : 0 ≤ mass N S :=
    sum_nonneg fun p hp => mul_nonneg (x_nonneg hn (hs hp)) (ap_nonneg (hs hp))
  have ha := B.ha
  have hb := B.hb
  have hc := B.hc
  have hd := B.hd
  have hprice : price B (Z10.mass S) (mass N S) ≤ 6*K := by
    have hm' := hm0.trans hm
    have hj' := hj0.trans hj
    refine le_trans ?_ hk
    unfold price
    gcongr
  let X := T09.X N * Q11.density (small N ordinary)
  have hX : 0 ≤ X := mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  have hw : ∀ z ∈ S ×ˢ S ×ˢ S, 0 ≤ X * major B N z := by
    rintro ⟨p,q,r⟩ hz
    simp only [mem_product] at hz
    obtain ⟨hp,hq,hr⟩ := hz
    refine mul_nonneg hX (mul_nonneg (mul_nonneg (mul_nonneg ?_
      (ap_nonneg (hs hp))) (ap_nonneg (hs hq))) (ap_nonneg (hs hr)))
    have hu := x_nonneg hn (hs hp)
    have hv := x_nonneg hn (hs hq)
    have ht := x_nonneg hn (hs hr)
    simp only [poly]
    positivity
  have h := BG17.ordered S (BG17.main N) (fun z => X * major B N z) hw
    (fun p hp q hq r hr hpq hpr hqr => BG17.price_le he (hs hp) (hs hq) (hs hr)
      hpq hpr hqr (vertex B hn (hs hp) (hs hq) (hs hr) (hx p hp) (hx q hq) (hx r hr) hpq hpr hqr))
  rw [← mul_sum,integrate] at h
  change _ ≤ K * X
  linarith only [h,mul_le_mul_of_nonneg_left hprice hX]

private theorem band (hn : threshold ≤ N) {i : ℕ} (hi : i < 16) {L : ℝ}
    (hl : L ≤ Z10.mass (J12a.band N i)) :
    mass N (J12a.band N i) ≤
      Range52.edge (i+1) - Range52.edge i + 1/10^12 - ordinary * L := by
  unfold mass x
  simp only [sub_mul,sum_sub_distrib,← mul_sum]
  refine sub_le_sub ?_ (mul_le_mul_of_nonneg_left hl (by norm_num [ordinary]))
  simpa only [Z13.a,div_eq_mul_inv,one_mul] using BE15.moment hn hi

private theorem early_mass (hn : threshold ≤ N) :
    mass N (early N) ≤ 0.00958389835 := by
  have hmap : ∀ p ∈ early N, Tables.level N p ∈ range 3 :=
    fun _ hp => mem_range.mpr (mem_filter.mp hp).2
  have hb (i : ℕ) (hi : i < 3) :
      (early N).filter (fun p => Tables.level N p = i) = J12a.band N i := by
    ext p
    simp only [early, J12a.band, mem_filter]
    exact ⟨fun h => ⟨h.1.1,h.2⟩, fun h => ⟨⟨h.1,h.2.trans_lt hi⟩,h.2⟩⟩
  unfold mass
  rw [← sum_fiberwise_of_maps_to hmap]
  simp only [sum_range_succ,sum_range_zero,zero_add,hb 0 (by decide),hb 1 (by decide),hb 2 (by decide)]
  refine (add_le_add (add_le_add
    (band hn (by decide : 0 < 16) (BD11.band0 hn))
    (band hn (by decide : 1 < 16) (BD11.band1 hn)))
    (band hn (by decide : 2 < 16) (BD11.band2 hn))).trans ?_
  norm_num [Range52.edge,Tables.edges,List.getD,ordinary]

private theorem first_sub (N : ℕ) : J12a.band N 0 ⊆ early N :=
  fun _ hp => mem_filter.mpr ⟨(mem_filter.mp hp).1, by rw [(mem_filter.mp hp).2]; decide⟩

private theorem offset_le (hn : threshold ≤ N) (hp : p ∈ early N) {b : ℝ}
    (h : (p:ℝ) ≤ (N:ℝ)^b) : x N p ≤ b - ordinary := by
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  unfold x
  refine sub_le_sub ?_ le_rfl
  rw [div_le_iff₀ (log_pos hN),← log_rpow (zero_lt_one.trans hN)]
  exact log_le_log (by exact_mod_cast (BD05.early_prime N p hp).pos) h

/-- Apply the four vertices for the first band, including repeated labels. -/
theorem main000 (hn : threshold ≤ N) (he : Even N) :
    (∑ t ∈ (J12a.band N 0).powersetCard 3, BG17.main N t) ≤
      0.001614959244 * (T09.X N * Q11.density (small N ordinary)) := by
  refine main_le first hn he (first_sub N) ?_ (M := 0.187682164) (J := 0.001633406268) ?_ ?_ ?_
  · intro p hp
    have h : p < Cut.z N (Range52.edge (0+1)) :=
      mem_range.mp (mem_filter.mp (mem_sdiff.mp (BL09.band_subset hn (by decide : 0 < 16) hp)).1).1
    rw [show Range52.edge (0+1) = 0.105 by norm_num [Range52.edge,Tables.edges,List.getD]] at h
    exact offset_le hn (first_sub N hp) (Nat.lt_ceil.mp h).le
  · refine (BL09.band_numeric hn (by decide : 0 < 16)).trans ?_
    norm_num [BL09.width,List.getD]
  · refine (band hn (by decide : 0 < 16) (BD11.band0 hn)).trans ?_
    norm_num [Range52.edge,Tables.edges,List.getD,ordinary]
  · norm_num [price,first]

/-- The same interpolation on the full three-band cube improves the global third moment. -/
theorem main_all (hn : threshold ≤ N) (he : Even N) :
    (∑ t ∈ (early N).powersetCard 3, BG17.main N t) ≤
      0.026325552434 * (T09.X N * Q11.density (small N ordinary)) := by
  refine main_le full hn he (Subset.refl _) (fun _ hp => offset_le hn hp (BD06.label hn hp).le)
    (BD05.early_mass hn) (early_mass hn) ?_
  norm_num [price,full]

private theorem actual (hn : threshold ≤ N) (he : Even N) (hs : S ⊆ early N)
    {K Y : ℝ} (hk : 0 ≤ K)
    (hm : (∑ t ∈ S.powersetCard 3, BG17.main N t) ≤
      K * (T09.X N * Q11.density (small N ordinary))) (hy : K * 1.000001 * 12.90234 ≤ Y) :
    (∑ t ∈ S.powersetCard 3, V04.restricted N ordinary (fun _ => 1) (modulus t)) ≤
      Y * H N + 3 * totalErr N := by
  have hsub : S.powersetCard 3 ⊆ (early N).powersetCard 3 := by
    intro t ht
    obtain ⟨h,hc⟩ := mem_powersetCard.mp ht
    exact mem_powersetCard.mpr ⟨h.trans hs,hc⟩
  have hl : 0 < log N := by linarith only [K15.huge hn]
  have hc : 0 < CN N := by linarith only [Sector.cn N]
  have h := (mul_le_mul_of_nonneg_left (BD10.density hn he) (BL01.mass_nonneg N)).trans
    (mul_le_mul_of_nonneg_right (BL01.mass_le hn) (by positivity))
  refine (BM17.sieve hn he hsub).trans (add_le_add (hm.trans ?_) le_rfl)
  refine (mul_le_mul_of_nonneg_left h hk).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hy (P13.hpos (above hn)).le)
  unfold H
  exact le_of_eq (by ring)

theorem explicit000 (hn : threshold ≤ N) (he : Even N) :
    Base58.triples N ≤ 0.02083677409 * H N + 3 * totalErr N := by
  rw [Base58.triples,BM17.anchor_eq]
  exact actual hn he (first_sub N) (by norm_num) (main000 hn he) (by norm_num)

theorem bound000 (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    Base58.triples N ≤ 0.0208367741 * H N := by
  linarith only [explicit000 hn he,Band55.small_error hn hb,P13.hpos (above hn)]

theorem explicit_all (hn : threshold ≤ N) (he : Even N) :
    (∑ p ∈ V20.survivors N, ((hits (V20.low N (N-p))).choose 3 : ℝ)) ≤
      0.3396615679 * H N + 3 * totalErr N := by
  rw [BG17.moments_eq hn]
  exact actual hn he (Subset.refl _) (by norm_num) (main_all hn he) (by norm_num)

theorem bound (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    (∑ p ∈ V20.survivors N, ((hits (V20.low N (N-p))).choose 3 : ℝ)) ≤
      0.339661568 * H N := by
  linarith only [explicit_all hn he,Band55.small_error hn hb,P13.hpos (above hn)]

theorem eventual : ∀ᶠ N : ℕ in atTop, Even N →
    Base58.triples N ≤ 0.0208367741 * H N ∧
    (∑ p ∈ V20.survivors N, ((hits (V20.low N (N-p))).choose 3 : ℝ)) ≤
      0.339661568 * H N := by
  filter_upwards [Prefix54.eventual, eventually_ge_atTop threshold] with N hb hn he
  exact ⟨bound000 hn he hb, bound hn he hb⟩

end Article169.BN17
