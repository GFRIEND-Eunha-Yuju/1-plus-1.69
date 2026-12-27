import Route60.Pool60

/-! Band-restricted deficit quadrature for the two secondary prime bands.
Use the actual product radius for a pair, retaining the diagonal only when
majorizing a nonnegative deficit. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 14000000
open scoped Classical
namespace Article169.Rect64
open Finset Sift Duo55 Charge55
open private Article169.BN05.edge Article169.BN05.tile from Route58.N05
open private Article169.BN17.ap_nonneg from Route58.N17
open private Article169.BP17.hiWt Article169.BP17.loWt Article169.BP17.node
  Article169.BP17.axis Article169.BP17.weights Article169.BP17.size_bounds from Route59.P17
open private Article169.BQ08.band Article169.BQ08.D Article169.BQ08.arg Article169.BQ08.nonneg
  Article169.BQ08.nodes Article169.BQ08.cap Article169.BQ08.cap_le Article169.BQ08.window
  Article169.BQ08.delta Article169.BQ08.weight Article169.BQ08.point Article169.BQ08.F from Route60.Q08
open private Article169.BQ11.slots Article169.BQ11.partition Article169.BQ11.disjoint
  Article169.BQ11.early from Route60.Q11
open private Article169.BQ16.keys Article169.BQ16.apart Article169.BQ16.inject
  Article169.BQ16.diag_eq Article169.BQ16.acts Article169.BQ16.cross_eq from Route60.Q16
variable {N i j : ℕ}

private def quad (i : ℕ) (f : ℝ → ℝ) :=
  ∑ k ∈ Article169.BQ11.slots i, ((Article169.BP17.loWt k:ℝ) * f (Article169.BP17.node k) +
    (Article169.BP17.hiWt k:ℝ) * f (Article169.BP17.node (k+1)))
private def quadQ (i : ℕ) (f : ℚ → ℚ) :=
  ∑ k ∈ Article169.BQ11.slots i, (Article169.BP17.loWt k * f (Article169.BN05.edge k) +
    Article169.BP17.hiWt k * f (Article169.BN05.edge (k+1)))
private def rectangle (i j : ℕ) := quadQ i fun x ↦ quadQ j (Article169.BQ08.cap x)

private theorem cast_quad {f : ℝ → ℝ} {g : ℚ → ℚ}
    (h : ∀ t : ℚ, Article169.BQ08.band t → f t ≤ (g t : ℝ)) :
    quad i f ≤ (quadQ i g : ℝ) := by
  unfold quad quadQ
  push_cast
  refine sum_le_sum fun k hk ↦ ?_
  have hk' := mem_range.mp (mem_filter.mp hk).1
  obtain ⟨_,hl,hr,_⟩ := Article169.BP17.weights hk'
  obtain ⟨ha,hb⟩ := Article169.BQ08.nodes hk'
  exact add_le_add (mul_le_mul_of_nonneg_left (h _ ha) hl) (mul_le_mul_of_nonneg_left (h _ hb) hr)

private theorem axis_bound (hn : threshold ≤ N) (hi : i < 3) {x : ℝ}
    (hx : Article169.BQ08.band x) :
    Article169.BP17.axis N (J12a.band N i) (Article169.BQ08.D x) ≤
      quad i (Article169.BQ08.D x) := by
  rw [Article169.BP17.axis, Article169.BQ11.partition hn hi,
    sum_biUnion (Article169.BQ11.disjoint hn i)]
  exact sum_le_sum fun _ hk ↦ Article169.BQ08.window hn (mem_range.mp (mem_filter.mp hk).1) hx

private theorem box (hn : threshold ≤ N) (hi : i < 3) (hj : j < 3) :
    (∑ z ∈ J12a.band N i ×ˢ J12a.band N j, Article169.BQ08.weight N z) ≤
      (rectangle j i:ℝ) := by
  rw [sum_product]
  simp only [Article169.BQ08.weight, ← sum_mul]
  refine le_trans (b := Article169.BP17.axis N (J12a.band N i)
    (fun x ↦ quad j (Article169.BQ08.D x))) (sum_le_sum fun p hp ↦
      mul_le_mul_of_nonneg_right
        (axis_bound hn hj (Article169.BP17.size_bounds hn (Article169.BQ11.early hi hp)))
        (Article169.BN17.ap_nonneg (Article169.BQ11.early hi hp))) ?_
  have exch (f : ℝ → ℝ → ℝ) :
      Article169.BP17.axis N (J12a.band N i) (fun x ↦ quad j (f x)) =
        quad j (fun y ↦ Article169.BP17.axis N (J12a.band N i) (fun x ↦ f x y)) := by
    unfold Article169.BP17.axis quad
    simp only [sum_mul,add_mul,mul_sum,← sum_add_distrib,mul_assoc]
    rw [sum_comm]
  rw [exch,rectangle]
  refine cast_quad fun v hv ↦ ?_
  rw [show (fun t ↦ Article169.BQ08.D t v) = Article169.BQ08.D v by
    funext t; unfold Article169.BQ08.D Article169.BQ08.arg; rw [add_comm t]]
  exact (axis_bound hn hi hv).trans (cast_quad fun u hu ↦ Article169.BQ08.cap_le hv hu)

private theorem rect11 : rectangle 1 1 ≤ 0.00219298803055 := by decide +kernel
private theorem rect12 : rectangle 2 1 ≤ 0.00273799734943 := by decide +kernel
private theorem rect22 : rectangle 2 2 ≤ 0.00338243165478 := by decide +kernel

private theorem ordered (hn : threshold ≤ N) (hi : i < 3) :
    2 * (∑ t ∈ (J12a.band N i).powersetCard 2, Article169.BQ08.delta N t) ≤ (rectangle i i:ℝ) := by
  let S := J12a.band N i ×ˢ J12a.band N i
  let g := fun z : ℕ × ℕ ↦ ({z.1,z.2} : Finset ℕ)
  have hz : ∀ z ∈ S, 0 ≤ Article169.BQ08.weight N z := by
    rintro ⟨p,q⟩ hw
    obtain ⟨hp,hq⟩ := mem_product.mp hw
    have ep := Article169.BQ11.early hi hp
    have eq := Article169.BQ11.early hi hq
    exact mul_nonneg (mul_nonneg (Article169.BQ08.nonneg (Article169.BP17.size_bounds hn ep)
      (Article169.BP17.size_bounds hn eq)) (Article169.BN17.ap_nonneg eq))
      (Article169.BN17.ap_nonneg ep)
  rw [mul_sum]
  refine le_trans (b := ∑ t ∈ (J12a.band N i).powersetCard 2,
    ∑ z ∈ S with g z = t, Article169.BQ08.weight N z) (sum_le_sum ?_) ?_
  · intro t ht
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp ht
    obtain ⟨p,q,hpq,rfl⟩ := card_eq_two.mp hc
    have hp := hs (mem_insert_self _ _)
    have hq := hs (mem_insert_of_mem (mem_singleton_self _))
    have sub : {(p,q),(q,p)} ⊆ S.filter (fun z ↦ g z = {p,q}) := by
      intro z hz'
      rcases mem_insert.mp hz' with rfl | hz'
      · exact mem_filter.mpr ⟨mem_product.mpr ⟨hp,hq⟩,rfl⟩
      · rw [mem_singleton.mp hz']
        exact mem_filter.mpr ⟨mem_product.mpr ⟨hq,hp⟩,pair_comm _ _⟩
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f := Article169.BQ08.weight N) sub
      (fun z h _ ↦ hz z (mem_filter.mp h).1))
    rw [sum_pair (show (p,q) ≠ (q,p) by simp [hpq]), two_mul]
    refine add_le_add (Article169.BQ08.point hn (Article169.BQ11.early hi hp) (Article169.BQ11.early hi hq) hpq) ?_
    rw [pair_comm p q]
    exact Article169.BQ08.point hn (Article169.BQ11.early hi hq) (Article169.BQ11.early hi hp) hpq.symm
  · rw [sum_fiberwise_eq_sum_filter]
    refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun z h _ ↦ hz z h)).trans ?_
    exact box hn hi hi

private theorem price (hn : threshold ≤ N) (he : Even N) {S : Finset (Finset ℕ)}
    (hs : S ⊆ Duo55.duo N) {L U B : ℚ}
    (hm : (L:ℝ) ≤ ∑ t ∈ S, 1 / ((modulus t).totient:ℝ))
    (hd : (∑ t ∈ S, Article169.BQ08.delta N t) ≤ (U:ℝ))
    (hc : 0 ≤ 0.9999999999 * L - U ∧ B ≤ 12.9023388 * (0.9999999999 * L - U)) :
    (B:ℝ) * H N - 3 * totalErr N ≤ ∑ t ∈ S, Article169.BQ16.acts N t := by
  have herr : (∑ t ∈ S, BG08.loss N (BE07.radius N) t) ≤ 3 * totalErr N := by
    rw [show (3 : ℝ) = 1 + 2 by norm_num]
    exact BM17.mixed_abs_sum (D := BE07.radius N) hn (fun _ ht ↦ BD08.fits_some hn (hs ht))
      (fun _ ht ↦ BE07.support hn (hs ht)) false (by norm_num)
      (fun _ _ ↦ BL17.beta_le_two hn he _ _)
  have hf : ((0.9999999999 * L - U : ℚ):ℝ) ≤ ∑ t ∈ S,
      Kernel53.factor false N ordinary (BE07.radius N t) * (1 / ((modulus t).totient:ℝ)) := by
    simp only [Article169.BQ08.delta,Article169.BQ08.F,sub_mul,sum_sub_distrib,← mul_sum] at hd
    push_cast
    norm_num only [Rat.cast_ofScientific]
    linarith only [hd,mul_le_mul_of_nonneg_left hm (by norm_num : (0:ℝ) ≤ 0.9999999999)]
  have hx := mul_le_mul (BG08.base_lower hn he) hf ((Rat.cast_nonneg (K := ℝ)).mpr hc.1)
    (mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le)
  have hmain : (B:ℝ) * H N ≤ ∑ t ∈ S,
      Ideal53.price false N (modulus t) ordinary (BE07.radius N t) (T09.X N) := by
    have h := (Rat.cast_le (K := ℝ)).mpr hc.2
    rw [Rat.cast_mul,show ((12.9023388:ℚ):ℝ) = 12.9023388 by norm_num] at h
    refine (mul_le_mul_of_nonneg_right h (P13.hpos (above hn)).le).trans ?_
    rw [mul_right_comm]
    refine hx.trans_eq ?_
    rw [mul_sum]
    exact sum_congr rfl fun t _ ↦ by unfold Ideal53.price; ring
  refine (sub_le_sub hmain herr).trans ?_
  rw [← sum_sub_distrib]
  refine sum_le_sum fun t _ ↦ le_trans ?_
    (Test53.tests hn he (by norm_num [ordinary] : 0 < ordinary) (modulus t) (BE07.radius N t)).1
  rw [BG08.loss,sub_le_comm,abs_sub_comm]
  exact le_abs_self _


theorem pair11 (hn : threshold ≤ N) (he : Even N) :
    0.09379994996 * H N - 3 * totalErr N ≤ BQ16.diag N 1 := by
  rw [Article169.BQ16.diag_eq N (by decide : 1 < 3)]
  have h := (Rat.cast_le (K := ℝ)).mpr rect11
  rw [show (0.09379994996:ℝ) = ((0.09379994996:ℚ):ℝ) by norm_num]
  refine price hn he (L := 0.0083664899) (U := 0.00219298803055/2) ?_ ?_ ?_ (by norm_num)
  · intro t ht
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp ht
    exact mem_powersetCard.mpr ⟨fun _ hx ↦ Article169.BQ11.early (by decide : 1 < 3) (hs hx),hc⟩
  · exact le_trans (by norm_num) (BD11.pair11 hn)
  · rw [Rat.cast_div,Rat.cast_ofNat]
    linarith only [ordered hn (by decide : 1 < 3),h]
theorem pair22 (hn : threshold ≤ N) (he : Even N) :
    0.06838314748 * H N - 3 * totalErr N ≤ BQ16.diag N 2 := by
  rw [Article169.BQ16.diag_eq N (by decide : 2 < 3)]
  have h := (Rat.cast_le (K := ℝ)).mpr rect22
  rw [show (0.06838314748:ℝ) = ((0.06838314748:ℚ):ℝ) by norm_num]
  refine price hn he (L := 0.0069912741) (U := 0.00338243165478/2) ?_ ?_ ?_ (by norm_num)
  · intro t ht
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp ht
    exact mem_powersetCard.mpr ⟨fun _ hx ↦ Article169.BQ11.early (by decide : 2 < 3) (hs hx),hc⟩
  · exact le_trans (by norm_num) (BD11.pair22 hn)
  · rw [Rat.cast_div,Rat.cast_ofNat]
    linarith only [ordered hn (by decide : 2 < 3),h]

theorem pair12 (hn : threshold ≤ N) (he : Even N) :
    0.16202848347 * H N - 3 * totalErr N ≤ BQ16.cross N 1 2 := by
  have hi : 1 < 3 := by decide
  have hj : 2 < 3 := by decide
  have hne : (1:ℕ) ≠ 2 := by decide
  rw [Article169.BQ16.cross_eq hi hj hne,
    show (0.16202848347:ℝ) = ((0.16202848347:ℚ):ℝ) by norm_num]
  refine price hn he (L := 0.0152960681) (U := 0.00273799734943) ?_ ?_ ?_ (by norm_num)
  · intro t ht
    obtain ⟨⟨p,q⟩,hx,rfl⟩ := mem_image.mp ht
    obtain ⟨hp,hq⟩ := mem_product.mp hx
    refine mem_powersetCard.mpr ⟨?_, card_eq_two.mpr ⟨p,q,Article169.BQ16.apart hne hp hq,rfl⟩⟩
    intro r hr
    rcases mem_insert.mp hr with h | h
    · rw [h]; exact Article169.BQ11.early hi hp
    · rw [mem_singleton.mp h]; exact Article169.BQ11.early hj hq
  · rw [Article169.BQ16.keys,sum_image (Article169.BQ16.inject hne N),sum_product]
    refine le_trans (by norm_num) ((BD11.pair12 hn).trans_eq
      (sum_congr rfl fun p hp ↦ sum_congr rfl fun q hq ↦ ?_))
    dsimp only
    rw [modulus,prod_pair (Article169.BQ16.apart hne hp hq)]
  · rw [Article169.BQ16.keys,sum_image (Article169.BQ16.inject hne N)]
    refine le_trans (sum_le_sum ?_) ((box hn hi hj).trans ((Rat.cast_le (K := ℝ)).mpr rect12))
    rintro ⟨p,q⟩ h
    obtain ⟨hp,hq⟩ := mem_product.mp h
    exact Article169.BQ08.point hn (Article169.BQ11.early hi hp) (Article169.BQ11.early hj hq)
      (Article169.BQ16.apart hne hp hq)

end Article169.Rect64
