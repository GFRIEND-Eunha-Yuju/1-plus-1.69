import Route58.Base58
import Route57.G08

/-! A lower estimate for unordered pairs of distinct first-band divisors.
The lower sieve uses the full available radius at each pair. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 24576
set_option maxHeartbeats 5000000
open scoped Classical

namespace Article169.BN08
open Finset Real Sift Charge55 GoldbachBelowTwo.Sieve
open private Article169.BG08.constant_lower from Route57.G08
open private Article169.BM17.x Article169.BM17.in_band Article169.BM17.in_early from Route57.M17
attribute [local irreducible] Mertens52.eps
variable {N p q : ℕ} {t : Finset ℕ}

/-- The anchor count is an exact binomial moment at every order. -/
theorem anchor_eq (N k : ℕ) :
    (∑ p ∈ V20.survivors N, ((Anchor57.start N p).card.choose k : ℝ)) =
    ∑ t ∈ (J12a.band N 0).powersetCard k, V04.restricted N ordinary (fun _ => 1) (modulus t) := by
  simp only [← Prime55.count_eq, S14.count, ← sum_boole]
  rw [sum_comm (s := (J12a.band N 0).powersetCard k)]
  refine sum_congr rfl fun p _ => ?_
  rw [sum_boole, ← card_powersetCard]
  have hpr (q : ℕ) (hq : q ∈ J12a.band N 0) := BD05.early_prime N q (Article169.BM17.in_early hq)
  congr 2
  ext t
  rw [mem_filter, mem_powersetCard, mem_powersetCard]
  constructor
  · rintro ⟨hs,hc⟩
    have h : t ⊆ J12a.band N 0 := hs.trans (filter_subset _ _)
    exact ⟨⟨h,hc⟩,(Q10.forall_dvd_iff_prod_dvd t _ (fun q hq => hpr q (h hq))).mp
      (fun _ hq => (mem_filter.mp (hs hq)).2)⟩
  · rintro ⟨⟨hs,hc⟩,hd⟩
    have h := (Q10.forall_dvd_iff_prod_dvd t _ (fun q hq => hpr q (hs hq))).mpr hd
    exact ⟨fun q hq => mem_filter.mpr ⟨hs hq,h q hq⟩,hc⟩

private def width : ℝ := 0.105 - 100/1149
private def arg (u v : ℝ) := 3.74383951 - 11.49 * (u+v)
private def plane (u v : ℝ) := 0.96037210 - 1.264504 * (u+v) - 30.72524*u*v
private def good (u v : ℝ) := arg u v * plane u v ≤ 3.562144 * log (arg u v - 1)

private theorem tangent {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    a * log b ≤ a * log a + (b-a) := by
  have h := log_le_sub_one_of_pos (div_pos hb ha)
  rw [log_div hb.ne' ha.ne', le_sub_iff_add_le, le_div_iff₀ ha] at h
  linarith only [h]

/-- The product of the two decreasing affine factors lies below its chord.
The logarithm lies above its chord on the same interval. -/
private theorem interpolate {u v : ℝ} (hu : 0 ≤ u) (hu' : u ≤ width)
    (hv : 0 ≤ v) (hv' : v ≤ width) (ha : good 0 v) (hb : good width v) : good u v := by
  have hw : 0 < width := by norm_num [width]
  have h₀ : 0 < arg 0 v - 1 := by unfold arg; unfold width at hv'; linarith
  have h₁ : 0 < arg width v - 1 := by unfold arg width; unfold width at hv'; linarith
  have h : 0 < arg u v - 1 := by unfold arg; unfold width at hu' hv'; linarith
  have hl : (width-u)*log (arg 0 v - 1) + u*log (arg width v - 1) ≤
      width * log (arg u v - 1) := by
    apply le_of_mul_le_mul_left _ h
    have hL := mul_le_mul_of_nonneg_left (tangent h h₀) (sub_nonneg.mpr hu')
    have hR := mul_le_mul_of_nonneg_left (tangent h h₁) hu
    unfold arg at hL hR ⊢
    linarith only [hL,hR]
  unfold good at ha hb ⊢
  apply le_of_mul_le_mul_left _ hw
  have hL := mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hu')
  have hR := mul_le_mul_of_nonneg_left hb hu
  have hz := mul_nonneg (mul_nonneg hu (sub_nonneg.mpr hu')) (mul_nonneg hw.le
    (by positivity : 0 ≤ 1.264504 + 30.72524*v))
  unfold arg plane at hL hR ⊢
  unfold arg at hl
  linarith only [hL,hR,hl,hz]

private theorem symm {u v : ℝ} (h : good u v) : good v u := by
  unfold good arg plane at h ⊢
  rw [add_comm v u, show 30.72524*v*u = 30.72524*u*v by ring]
  exact h

private theorem corners : good 0 0 ∧ good width 0 ∧ good width width := by
  refine ⟨?_, ?_, ?_⟩
  · let y := (arg 0 0 - 2) / arg 0 0
    have h := Real.sum_range_le_log_div (by norm_num [y, arg, width] : 0 ≤ y)
      (by norm_num [y, arg, width]) 9
    rw [show (1+y)/(1-y) = arg 0 0 - 1 by norm_num [y, arg, width]] at h
    norm_num [good, plane, y, arg, width, sum_range_succ] at h ⊢
    linarith only [h]
  · let y := (arg width 0 - 2) / arg width 0
    have h := Real.sum_range_le_log_div (by norm_num [y, arg, width] : 0 ≤ y)
      (by norm_num [y, arg, width]) 9
    rw [show (1+y)/(1-y) = arg width 0 - 1 by norm_num [y, arg, width]] at h
    norm_num [good, plane, y, arg, width, sum_range_succ] at h ⊢
    linarith only [h]
  · let y := (arg width width - 2) / arg width width
    have h := Real.sum_range_le_log_div (by norm_num [y, arg, width] : 0 ≤ y)
      (by norm_num [y, arg, width]) 9
    rw [show (1+y)/(1-y) = arg width width - 1 by norm_num [y, arg, width]] at h
    norm_num [good, plane, y, arg, width, sum_range_succ] at h ⊢
    linarith only [h]

private theorem minorant {u v : ℝ} (hu : 0 ≤ u) (hu' : u ≤ width)
    (hv : 0 ≤ v) (hv' : v ≤ width) :
    plane u v ≤ buchstabf cBuchstab (arg u v) := by
  obtain ⟨h₀,h₁,h₂⟩ := corners
  have hw : 0 ≤ width := by norm_num [width]
  have h := interpolate hu hu' hv hv' (symm (interpolate hv hv' le_rfl hw h₀ h₁))
    (symm (interpolate hv hv' hw le_rfl (symm h₁) h₂))
  have hl : 2 ≤ arg u v := by unfold arg; unfold width at hu' hv'; linarith
  have hr : arg u v ≤ 4 := by unfold arg; linarith
  rw [buchstabf_eq_on_2_4 _ hl hr, le_div_iff₀ (by linarith : 0 < arg u v), mul_comm]
  exact h.trans (mul_le_mul_of_nonneg_right Article169.BG08.constant_lower (log_nonneg (by linarith)))

private def gap (N p : ℕ) : ℝ := Article169.BM17.x N p - 100/1149

private theorem gap_bounds (hn : threshold ≤ N) (hp : p ∈ J12a.band N 0) :
    0 ≤ gap N p ∧ gap N p ≤ width := by
  obtain ⟨hl,hu⟩ := Article169.BM17.in_band hn hp
  exact ⟨sub_nonneg.mpr hl, sub_le_sub hu le_rfl⟩

private theorem pr (hp : p ∈ J12a.band N 0) : p.Prime :=
  BD05.early_prime N p (Article169.BM17.in_early hp)

private theorem pos (hp : p ∈ J12a.band N 0) : 0 ≤ Z13.a p :=
  div_nonneg zero_le_one (sub_nonneg.mpr (by exact_mod_cast (pr hp).one_le))

private def F (N : ℕ) (t : Finset ℕ) :=
  Kernel53.factor false N ordinary (BE07.radius N t)

/-- Interpolate separately in the two logarithmic prime coordinates. -/
private theorem factor00 (hn : threshold ≤ N) (hp : p ∈ J12a.band N 0)
    (hq : q ∈ J12a.band N 0) (hne : p ≠ q) :
    plane (gap N p) (gap N q) - 1/10^6 ≤ F N {p,q} := by
  have hN : (1 : ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have hp' : (0 : ℝ) < p := by exact_mod_cast (pr hp).pos
  have hq' : (0 : ℝ) < q := by exact_mod_cast (pr hq).pos
  have hl := log_pos hN
  have hz := (S10.z_gt_one_iff hn).mpr (by norm_num [ordinary] : 0 < ordinary)
  obtain ⟨ha,hb⟩ := gap_bounds hn hp
  obtain ⟨hc,hd⟩ := gap_bounds hn hq
  have harg : 0 < arg (gap N p) (gap N q) := by
    unfold arg
    unfold width at hb hd
    linarith only [hb,hd]
  have hs : arg (gap N p) (gap N q) ≤
      log (Kernel53.level N ordinary (BE07.radius N {p,q})) / log (Core53.z N ordinary) := by
    rw [le_div_iff₀ (log_pos hz)]
    have hr : 0 < BE07.radius N {p,q} := by
      rw [BE07.radius, modulus, prod_pair hne, Nat.cast_mul]
      positivity
    refine le_trans ?_ (log_le_log hr (le_max_right _ _))
    rw [BE07.radius, modulus, prod_pair hne, Nat.cast_mul, log_div (by positivity) (by positivity),
      log_mul hp'.ne' hq'.ne', Core53.z, log_rpow (zero_lt_one.trans hN),
      log_rpow (zero_lt_one.trans hN)]
    unfold arg gap Article169.BM17.x ordinary
    exact le_of_eq (by field_simp; ring)
  exact sub_le_sub ((minorant ha hb hc hd).trans (buchstabf_monotoneOn cBuchstab_pos
    (Set.mem_Ioi.mpr harg) (Set.mem_Ioi.mpr (harg.trans_le hs)) hs)) Positive54.eps_small

private def penalty (N : ℕ) (z : ℕ × ℕ) : ℝ :=
  (1.264504 * (gap N z.1 + gap N z.2) + 30.72524 * gap N z.1 * gap N z.2) *
    Z13.a z.1 * Z13.a z.2

private theorem integrate (N : ℕ) (S : Finset ℕ) :
    (∑ z ∈ S ×ˢ S, penalty N z) =
      2 * 1.264504 * (∑ p ∈ S, gap N p * Z13.a p) * Z10.mass S +
      30.72524 * (∑ p ∈ S, gap N p * Z13.a p)^2 := by
  have h (p q : ℕ) : penalty N (p,q) =
      1.264504 * ((gap N p * Z13.a p) * Z13.a q) +
      1.264504 * (Z13.a p * (gap N q * Z13.a q)) +
      30.72524 * ((gap N p * Z13.a p) * (gap N q * Z13.a q)) := by
    unfold penalty
    ring
  simp only [sum_product, h, sum_add_distrib, ← mul_sum, ← sum_mul]
  unfold Z10.mass Z13.a
  ring

private theorem integral (hn : threshold ≤ N) :
    (∑ z ∈ J12a.band N 0 ×ˢ J12a.band N 0, penalty N z) ≤ 0.000857271219 := by
  rw [integrate]
  have hu : Z10.mass (J12a.band N 0) ≤ 0.187682164 := by
    refine le_trans (BL09.band_numeric hn (by decide : 0 < 16)) ?_
    norm_num [BL09.width,List.getD]
  have hl : 0.187682162 ≤ Z10.mass (J12a.band N 0) := BD11.band0 hn
  have hm : (∑ p ∈ J12a.band N 0, Article169.BM17.x N p * Z13.a p) ≤ 0.105 - 100/1149 + 1/10^12 := by
    have h := BE15.moment hn (by decide : 0 < 16)
    rw [show Range52.edge 0 = 100/1149 by norm_num [Range52.edge,Tables.edges,List.getD],
      show Range52.edge (0+1) = 0.105 by norm_num [Range52.edge,Tables.edges,List.getD]] at h
    simpa only [Article169.BM17.x,Z13.a,div_eq_mul_inv,one_mul] using h
  have hg : (∑ p ∈ J12a.band N 0, gap N p * Z13.a p) ≤ 0.001633406268 := by
    simp only [gap, sub_mul, sum_sub_distrib, ← mul_sum]
    change 0.187682162 ≤ ∑ p ∈ J12a.band N 0, Z13.a p at hl
    linarith only [hm, hl]
  have h0 : 0 ≤ ∑ p ∈ J12a.band N 0, gap N p * Z13.a p :=
    sum_nonneg fun _ h => mul_nonneg (gap_bounds hn h).1 (pos h)
  refine (add_le_add (mul_le_mul (mul_le_mul_of_nonneg_left hg (by norm_num :
    (0 : ℝ) ≤ 2 * 1.264504)) hu (by linarith only [hl]) (by norm_num))
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 hg 2) (by norm_num :
      (0 : ℝ) ≤ 30.72524))).trans (by norm_num)

private def delta (N : ℕ) (t : Finset ℕ) : ℝ :=
  (0.96037110 - F N t) * (1 / ((modulus t).totient : ℝ))

private theorem point (hn : threshold ≤ N) (hp : p ∈ J12a.band N 0)
    (hq : q ∈ J12a.band N 0) (hne : p ≠ q) : delta N {p,q} ≤ penalty N (p,q) := by
  have hv : 1 / ((modulus {p,q}).totient : ℝ) = Z13.a p * Z13.a q := by
    have hpr : ∀ r ∈ ({p,q} : Finset ℕ), r.Prime := by
      intro r hr
      simp only [mem_insert, mem_singleton] at hr
      rcases hr with rfl | rfl
      · exact pr hp
      · exact pr hq
    rw [← Z13.rho_eq hpr, Y05.rho, prod_pair hne]
  have hf := factor00 hn hp hq hne
  unfold plane at hf
  rw [delta, hv, penalty, mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (mul_nonneg (pos hp) (pos hq))
  dsimp only
  linarith only [hf]

/-- Both orders occur in the same fiber. The omitted diagonal has nonnegative cost. -/
private theorem ordered (hn : threshold ≤ N) :
    2 * (∑ t ∈ (J12a.band N 0).powersetCard 2, delta N t) ≤ 0.000857271219 := by
  let S := J12a.band N 0 ×ˢ J12a.band N 0
  let g := fun z : ℕ × ℕ => ({z.1,z.2} : Finset ℕ)
  have hz : ∀ z ∈ S, 0 ≤ penalty N z := by
    rintro ⟨p,q⟩ h
    obtain ⟨hp,hq⟩ := mem_product.mp h
    have hl := (gap_bounds hn hp).1
    have hr := (gap_bounds hn hq).1
    refine mul_nonneg (mul_nonneg ?_ (pos hp)) (pos hq)
    dsimp only
    positivity
  rw [mul_sum]
  refine le_trans (b := ∑ t ∈ (J12a.band N 0).powersetCard 2,
    ∑ z ∈ S with g z = t, penalty N z) (sum_le_sum ?_) ?_
  · intro t ht
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp ht
    obtain ⟨p,q,hpq,rfl⟩ := card_eq_two.mp hc
    have hp := hs (mem_insert_self _ _)
    have hq := hs (mem_insert_of_mem (mem_singleton_self _))
    have sub : {(p,q),(q,p)} ⊆ S.filter (fun z => g z = {p,q}) := by
      intro z hz'
      rcases mem_insert.mp hz' with rfl | hz'
      · exact mem_filter.mpr ⟨mem_product.mpr ⟨hp,hq⟩,rfl⟩
      · rw [mem_singleton.mp hz']
        exact mem_filter.mpr ⟨mem_product.mpr ⟨hq,hp⟩,pair_comm _ _⟩
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f := penalty N) sub
      (fun z h _ => hz z (mem_filter.mp h).1))
    rw [sum_pair (show (p,q) ≠ (q,p) by simp [hpq]), two_mul]
    refine add_le_add (point hn hp hq hpq) ?_
    rw [pair_comm p q]
    exact point hn hq hp hpq.symm
  · rw [sum_fiberwise_eq_sum_filter]
    exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun z h _ => hz z h)).trans
      (integral hn)

/-- The lower main term uses the unordered reciprocal mass with its diagonal removed. -/
theorem main00 (hn : threshold ≤ N) (he : Even N) :
    0.212704155 * H N ≤ ∑ t ∈ (J12a.band N 0).powersetCard 2,
      Ideal53.price false N (modulus t) ordinary (BE07.radius N t) (T09.X N) := by
  have h := ordered hn
  have hl := BD11.pair00 hn
  simp only [delta, sub_mul, sum_sub_distrib, ← mul_sum] at h
  unfold Z10.layer at hl
  have hm : 0.01648570533 ≤ ∑ t ∈ (J12a.band N 0).powersetCard 2,
      F N t * (1 / ((modulus t).totient : ℝ)) := by
    linarith only [h, hl]
  have hx := BG08.base_lower hn he
  refine le_trans (mul_le_mul_of_nonneg_right (by norm_num :
    (0.212704155 : ℝ) ≤ 12.9023388 * 0.01648570533) (P13.hpos (above hn)).le) ?_
  rw [mul_right_comm]
  refine (mul_le_mul hx hm (by norm_num)
    (mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le)).trans_eq ?_
  rw [mul_sum]
  exact sum_congr rfl fun t _ => by unfold F Ideal53.price; ring

/-- The actual moment with the progression error left explicit. -/
theorem explicit_lower (hn : threshold ≤ N) (he : Even N) :
    0.212704155 * H N - 3 * totalErr N ≤
      ∑ p ∈ V20.survivors N, ((Anchor57.start N p).card.choose 2 : ℝ) := by
  have hs : (J12a.band N 0).powersetCard 2 ⊆ Duo55.duo N := by
    intro t ht
    obtain ⟨h,hc⟩ := mem_powersetCard.mp ht
    exact mem_powersetCard.mpr ⟨fun _ hp => Article169.BM17.in_early (h hp), hc⟩
  have he' : (∑ t ∈ (J12a.band N 0).powersetCard 2, BG08.loss N (BE07.radius N) t) ≤
      3 * totalErr N := by
    rw [show (3 : ℝ) = 1 + 2 by norm_num]
    exact BM17.mixed_abs_sum (D := BE07.radius N) hn (fun _ ht => BD08.fits_some hn (hs ht))
      (fun _ ht => BE07.support hn (hs ht)) false (by norm_num)
      (fun _ _ => BL17.beta_le_two hn he _ _)
  rw [anchor_eq]
  refine le_trans (sub_le_sub (main00 hn he) he') ?_
  rw [← sum_sub_distrib]
  refine sum_le_sum fun t _ => le_trans ?_
    (Test53.tests hn he (by norm_num [ordinary] : 0 < ordinary) (modulus t) (BE07.radius N t)).1
  rw [BG08.loss, sub_le_comm, abs_sub_comm]
  exact le_abs_self _

theorem lower_strong (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    0.212704154 * H N < ∑ p ∈ V20.survivors N, ((Anchor57.start N p).card.choose 2 : ℝ) := by
  linarith only [explicit_lower hn he, Band55.small_error hn hb, P13.hpos (above hn)]

theorem lower (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    0.19 * H N < ∑ p ∈ V20.survivors N, ((Anchor57.start N p).card.choose 2 : ℝ) := by
  linarith only [lower_strong hn he hb, P13.hpos (above hn)]

open Filter in
theorem eventual : ∀ᶠ N : ℕ in atTop, Even N →
    0.212704154 * H N < ∑ p ∈ V20.survivors N, ((Anchor57.start N p).card.choose 2 : ℝ) := by
  filter_upwards [Prefix54.eventual, eventually_ge_atTop threshold] with N hb hn he
  exact lower_strong hn he hb

end Article169.BN08
