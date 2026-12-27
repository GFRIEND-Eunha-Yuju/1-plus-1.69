import Sieve74

/-! Retain the same unnormalized mass for every positive pair and every
negative triple in the signed Tail74 bound. The seven mixed triple charges
use one error sum, with the actual coefficients from Tail74.moments. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 30000000
open scoped Classical
namespace Article169.Side75A17
open Finset Real Sift Charge55 Duo55
variable {N i j : ℕ}

private def base (N : ℕ) := (T09.X N * Q11.density (small N ordinary)) / 12.9023388

private theorem base_id (N : ℕ) :
    12.9023388 * base N = T09.X N * Q11.density (small N ordinary) := by
  unfold base
  ring

private theorem base_pos (N : ℕ) (he : Even N) : 0 ≤ base N :=
  div_nonneg (mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le) (by norm_num)

section Reserve
open Anchor57
open private Article169.R66A14.ids Article169.R66A14.mass
  Article169.R66A14.pair_integral Article169.R66A14.pairsAt
  Article169.R66A14.lossAt Article169.R66A14.ap Article169.R66A14.idx
  Article169.R66A14.avg Article169.R66A14.lo Article169.R66A14.wt
  Article169.R66A14.pf Article169.R66A14.gap Article169.R66A14.X
  Article169.R66A14.x0 Article169.R66A14.A Article169.R66A14.B
  Article169.R66A14.E1 Article169.R66A14.F1 from R66A14
open private Article169.BQ11.orientation Article169.BQ11.product_eq from Route60.Q11
open private Article169.Pair74.meanQ Article169.Pair74.table Article169.Pair74.lower_axis
  Article169.Pair74.loss from Pair74
private theorem lower (hn : threshold ≤ N) (he : Even N) (hl : 3 ≤ i) (hu : i < 8) :
    (Pair74.rate i : ℝ) * base N - 3 * totalErr N ≤ block N i := by
  have hi : i ∈ Article169.R66A14.ids := mem_Ico.mpr ⟨hl,hu⟩
  obtain ⟨_,h0,hc⟩ := Article169.Pair74.table i hi
  have h0' : 0 ≤ (Article169.Pair74.meanQ i : ℝ) := Rat.cast_nonneg.mpr h0
  have ht : (Pair74.rate i : ℝ) ≤ 12.9023388 * (Article169.R66A14.lo 0 : ℝ) * Article169.R66A14.lo i * Article169.Pair74.meanQ i := by
    have h := (Rat.cast_le (K := ℝ)).mpr hc
    push_cast at h
    norm_num at h ⊢
    exact h
  have hm := Article169.R66A14.mass hn (by decide : 0 < 8)
  have ha := Article169.R66A14.mass hn hu
  have hx := mul_le_mul (base_id N).le hm.2.1 hm.1 (Article169.R66A14.x0 he)
  have hy := mul_le_mul_of_nonneg_left ha.2.1 h0'
  have hz := mul_le_mul hx (hy.trans (Article169.Pair74.lower_axis hn hi))
    (mul_nonneg h0' ha.1) (mul_nonneg (Article169.R66A14.x0 he) (hm.1.trans hm.2.1))
  have hb : (Pair74.rate i : ℝ) * base N ≤ Article169.R66A14.X N * Article169.R66A14.wt N 0 *
      ∑ q ∈ J12a.band N i, Article169.R66A14.pf i (Article169.R66A14.avg 0) (Article169.R66A14.gap N i q) * Z13.a q := by
    refine (mul_le_mul_of_nonneg_right ht (base_pos N he)).trans ?_
    exact (le_of_eq (by ring)).trans hz
  have hsum : (Pair74.rate i : ℝ) * base N ≤ ∑ q ∈ J12a.band N i,
      (Article169.R66A14.pairsAt N q + Article169.R66A14.lossAt N q) := by
    rw [mul_sum] at hb
    refine hb.trans (sum_le_sum fun q hq ↦ ?_)
    refine le_trans (le_of_eq ?_) (Article169.R66A14.pair_integral hn he hi hq)
    ring
  rw [sum_add_distrib, ← sub_le_iff_le_add] at hsum
  refine (sub_le_sub le_rfl (Article169.Pair74.loss hn he hi)).trans (hsum.trans_eq ?_)
  rw [block, Article169.BQ11.product_eq N (by omega : 1 ≤ i), sum_product, sum_comm]
  rfl

private theorem reserve (hn : threshold ≤ N) (he : Even N) :
    2.112527563371992076 * base N - 48.0335616 * totalErr N ≤ Tail74.reserve N := by
  have h4 := lower hn he (by decide : 3 ≤ 4) (by decide)
  have h5 := lower hn he (by decide : 3 ≤ 5) (by decide)
  have h6 := lower hn he (by decide : 3 ≤ 6) (by decide)
  have h7 := lower hn he (by decide : 3 ≤ 7) (by decide)
  norm_num [Pair74.rate, List.getD] at h4 h5 h6 h7
  unfold Tail74.reserve
  linarith only [h4, h5, h6, h7]

end Reserve

section Pairs
open private Article169.BQ08.band Article169.BQ08.D Article169.BQ08.arg Article169.BQ08.nonneg
  Article169.BQ08.nodes Article169.BQ08.cap Article169.BQ08.cap_le Article169.BQ08.window
  Article169.BQ08.delta Article169.BQ08.weight Article169.BQ08.point Article169.BQ08.F from Route60.Q08
open private Article169.BQ11.slots Article169.BQ11.partition Article169.BQ11.disjoint
  Article169.BQ11.early from Route60.Q11
open private Article169.BQ16.keys Article169.BQ16.apart Article169.BQ16.inject
  Article169.BQ16.diag_eq Article169.BQ16.acts Article169.BQ16.cross_eq from Route60.Q16
open private Article169.BM17.in_early from Route57.M17
open private Article169.Rect64.rect11 Article169.Rect64.rect12 Article169.Rect64.rect22
  Article169.Rect64.ordered Article169.Rect64.box from Rect64
open private Article169.R66A08.mass Article169.R66A08.mixedBox Article169.R66A08.mixedCost
  Article169.R66A08.numeric01 Article169.R66A08.numeric02 from R66A08
private theorem price (hn : threshold ≤ N) (he : Even N) {S : Finset (Finset ℕ)}
    (hs : S ⊆ Duo55.duo N) {L U B : ℚ}
    (hm : (L:ℝ) ≤ ∑ t ∈ S, 1 / ((modulus t).totient:ℝ))
    (hd : (∑ t ∈ S, Article169.BQ08.delta N t) ≤ (U:ℝ))
    (hc : 0 ≤ 0.9999999999 * L - U ∧ B ≤ 12.9023388 * (0.9999999999 * L - U)) :
    (B:ℝ) * base N - 3 * totalErr N ≤ ∑ t ∈ S, Article169.BQ16.acts N t := by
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
  have hx := mul_le_mul (base_id N).le hf ((Rat.cast_nonneg (K := ℝ)).mpr hc.1)
    (mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le)
  have hmain : (B:ℝ) * base N ≤ ∑ t ∈ S,
      Ideal53.price false N (modulus t) ordinary (BE07.radius N t) (T09.X N) := by
    have h := (Rat.cast_le (K := ℝ)).mpr hc.2
    rw [Rat.cast_mul,show ((12.9023388:ℚ):ℝ) = 12.9023388 by norm_num] at h
    refine (mul_le_mul_of_nonneg_right h (base_pos N he)).trans ?_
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

private theorem band1 (hn : threshold ≤ N) :
    0.129356021212 ≤ Z10.mass (J12a.band N 1) := by
  rw [Z10.mass, BD11.band_eq hn (by decide : 1 < 16),
    show Range52.edge 1 = 0.105 by norm_num [Range52.edge,Tables.edges,List.getD],
    show Range52.edge (1+1) = 0.1195 by norm_num [Range52.edge,Tables.edges,List.getD]]
  refine le_trans ?_ (BD11.interval_lower hn (by norm_num) (by norm_num) (by norm_num))
  rw [le_sub_iff_add_le,le_log_iff_exp_le (by norm_num)]
  refine (Real.exp_bound' (by norm_num) (by norm_num) (n:=10) (by decide)).trans ?_
  norm_num [sum_range_succ, Nat.factorial]

private theorem band2 (hn : threshold ≤ N) :
    0.118247827668 ≤ Z10.mass (J12a.band N 2) := by
  rw [Z10.mass, BD11.band_eq hn (by decide : 2 < 16),
    show Range52.edge 2 = 0.1195 by norm_num [Range52.edge,Tables.edges,List.getD],
    show Range52.edge (2+1) = 0.1345 by norm_num [Range52.edge,Tables.edges,List.getD]]
  refine le_trans ?_ (BD11.interval_lower hn (by norm_num) (by norm_num) (by norm_num))
  rw [le_sub_iff_add_le,le_log_iff_exp_le (by norm_num)]
  refine (Real.exp_bound' (by norm_num) (by norm_num) (n:=10) (by decide)).trans ?_
  norm_num [sum_range_succ, Nat.factorial]

private theorem pair11 (hn : threshold ≤ N) (he : Even N) :
    0.09379995270253464780 * base N - 3 * totalErr N ≤ BQ16.diag N 1 := by
  rw [Article169.BQ16.diag_eq N (by decide : 1 < 3)]
  have h := (Rat.cast_le (K := ℝ)).mpr Article169.Rect64.rect11
  rw [show (0.09379995270253464780:ℝ) = ((0.09379995270253464780:ℚ):ℝ) by norm_num]
  refine price hn he (L := 0.0083664901118996969738252) (U := 0.00219298803055/2) ?_ ?_ ?_ (by norm_num)
  · intro t ht
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp ht
    exact mem_powersetCard.mpr ⟨fun _ hx ↦ Article169.BQ11.early (by decide : 1 < 3) (hs hx),hc⟩
  · exact le_trans (by norm_num) (BD11.pair_lower hn (filter_subset _ _) (by norm_num) (band1 hn))
  · rw [Rat.cast_div,Rat.cast_ofNat]
    linarith only [Article169.Rect64.ordered hn (by decide : 1 < 3),h]

private theorem pair22 (hn : threshold ≤ N) (he : Even N) :
    0.06838315102047428723 * base N - 3 * totalErr N ≤ BQ16.diag N 2 := by
  rw [Article169.BQ16.diag_eq N (by decide : 2 < 3)]
  have h := (Rat.cast_le (K := ℝ)).mpr Article169.Rect64.rect22
  rw [show (0.06838315102047428723:ℝ) = ((0.06838315102047428723:ℚ):ℝ) by norm_num]
  refine price hn he (L := 0.0069912743741005131585207) (U := 0.00338243165478/2) ?_ ?_ ?_ (by norm_num)
  · intro t ht
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp ht
    exact mem_powersetCard.mpr ⟨fun _ hx ↦ Article169.BQ11.early (by decide : 2 < 3) (hs hx),hc⟩
  · exact le_trans (by norm_num) (BD11.pair_lower hn (filter_subset _ _) (by norm_num) (band2 hn))
  · rw [Rat.cast_div,Rat.cast_ofNat]
    linarith only [Article169.Rect64.ordered hn (by decide : 2 < 3),h]

private theorem lower12 (hn : threshold ≤ N) :
    0.129356021212 * 0.118247827668 ≤
      ∑ p ∈ J12a.band N 1, ∑ q ∈ J12a.band N 2, 1 / ((p*q).totient:ℝ) := by
  rw [BD11.cross N (by decide : 1 ≠ 2)]
  exact mul_le_mul (band1 hn) (band2 hn) (by norm_num)
    ((by norm_num : (0:ℝ) ≤ 0.129356021212).trans (band1 hn))

private theorem pair12 (hn : threshold ≤ N) (he : Even N) :
    0.16202848869225602161 * base N - 3 * totalErr N ≤ BQ16.cross N 1 2 := by
  have hi : 1 < 3 := by decide
  have hj : 2 < 3 := by decide
  have hne : (1:ℕ) ≠ 2 := by decide
  rw [Article169.BQ16.cross_eq hi hj hne,
    show (0.16202848869225602161:ℝ) = ((0.16202848869225602161:ℚ):ℝ) by norm_num]
  refine price hn he (L := 0.0152960685040947284936160) (U := 0.00273799734943) ?_ ?_ ?_ (by norm_num)
  · intro t ht
    obtain ⟨⟨p,q⟩,hx,rfl⟩ := mem_image.mp ht
    obtain ⟨hp,hq⟩ := mem_product.mp hx
    refine mem_powersetCard.mpr ⟨?_, card_eq_two.mpr ⟨p,q,Article169.BQ16.apart hne hp hq,rfl⟩⟩
    intro r hr
    rcases mem_insert.mp hr with h | h
    · rw [h]; exact Article169.BQ11.early hi hp
    · rw [mem_singleton.mp h]; exact Article169.BQ11.early hj hq
  · rw [Article169.BQ16.keys,sum_image (Article169.BQ16.inject hne N),sum_product]
    refine le_trans (by norm_num) ((lower12 hn).trans_eq
      (sum_congr rfl fun p hp ↦ sum_congr rfl fun q hq ↦ ?_))
    dsimp only
    rw [modulus,prod_pair (Article169.BQ16.apart hne hp hq)]
  · rw [Article169.BQ16.keys,sum_image (Article169.BQ16.inject hne N)]
    refine le_trans (sum_le_sum ?_) ((Article169.Rect64.box hn hi hj).trans ((Rat.cast_le (K := ℝ)).mpr Article169.Rect64.rect12))
    rintro ⟨p,q⟩ h
    obtain ⟨hp,hq⟩ := mem_product.mp h
    exact Article169.BQ08.point hn (Article169.BQ11.early hi hp) (Article169.BQ11.early hj hq)
      (Article169.BQ16.apart hne hp hq)

private theorem mixedPrice (hn : threshold ≤ N) (he : Even N)
    (hj : j < 3) (hne : 0 ≠ j) {L U B : ℚ}
    (hm : (L:ℝ) ≤ Z10.mass (J12a.band N j)) (hu : Article169.R66A08.mixedCost j ≤ U)
    (hc : 0 ≤ L ∧ 0 ≤ 0.9999999999 * (0.187682163034 * L) - U ∧
      B ≤ 12.9023388 * (0.9999999999 * (0.187682163034 * L) - U)) :
    (B:ℝ) * base N - 3 * totalErr N ≤ BQ16.cross N 0 j := by
  rw [Article169.BQ16.cross_eq (by decide : 0 < 3) hj hne]
  refine price hn he ?_ ?_ ?_ hc.2
  · intro t ht
    obtain ⟨⟨p,q⟩,hx,rfl⟩ := mem_image.mp ht
    obtain ⟨hp,hq⟩ := mem_product.mp hx
    refine mem_powersetCard.mpr ⟨?_, card_eq_two.mpr ⟨p,q,Article169.BQ16.apart hne hp hq,rfl⟩⟩
    intro r hr
    rcases mem_insert.mp hr with h | h
    · rw [h]; exact Article169.BM17.in_early hp
    · rw [mem_singleton.mp h]; exact Article169.BQ11.early hj hq
  · rw [Article169.BQ16.keys, sum_image (Article169.BQ16.inject hne N), sum_product,
      Rat.cast_mul, show ((0.187682163034:ℚ):ℝ) = 0.187682163034 by norm_num]
    refine (mul_le_mul (Article169.R66A08.mass hn) hm ((Rat.cast_nonneg (K := ℝ)).mpr hc.1)
      ((by norm_num : (0:ℝ) ≤ 0.187682163034).trans (Article169.R66A08.mass hn))).trans_eq ?_
    rw [← BD11.cross N hne]
    refine sum_congr rfl fun p hp ↦ sum_congr rfl fun q hq ↦ ?_
    dsimp only
    rw [modulus, prod_pair (Article169.BQ16.apart hne hp hq)]
  · rw [Article169.BQ16.keys,sum_image (Article169.BQ16.inject hne N)]
    refine le_trans (sum_le_sum ?_) ((Article169.R66A08.mixedBox hn hj).trans ((Rat.cast_le (K := ℝ)).mpr hu))
    rintro ⟨p,q⟩ h
    obtain ⟨hp,hq⟩ := mem_product.mp h
    exact Article169.BQ08.point hn (Article169.BM17.in_early hp) (Article169.BQ11.early hj hq)
      (Article169.BQ16.apart hne hp hq)

private theorem pair01 (hn : threshold ≤ N) (he : Even N) :
    0.28461935413932 * base N - 3 * totalErr N ≤ BQ16.cross N 0 1 := by
  rw [show (0.28461935413932:ℝ) = ((0.28461935413932:ℚ):ℝ) by norm_num]
  refine mixedPrice hn he (by decide) (by decide) (L := 0.129356021212) ?_
    Article169.R66A08.numeric01 (by norm_num)
  rw [show ((0.129356021212:ℚ):ℝ) = 0.129356021212 by norm_num]
  exact band1 hn

private theorem pair02 (hn : threshold ≤ N) (he : Even N) :
    0.25003797069841 * base N - 3 * totalErr N ≤ BQ16.cross N 0 2 := by
  rw [show (0.25003797069841:ℝ) = ((0.25003797069841:ℚ):ℝ) by norm_num]
  refine mixedPrice hn he (by decide) (by decide) (L := 0.118247827668) ?_
    Article169.R66A08.numeric02 (by norm_num)
  rw [show ((0.118247827668:ℚ):ℝ) = 0.118247827668 by norm_num]
  exact band2 hn

end Pairs

section Triples
open GoldbachBelowTwo.Sieve Base60 Fine66
variable {S T I J : Finset ℕ}
open private Article169.BQ14.mainSum Article169.BQ14.rows Article169.BQ14.pack
  Article169.BQ14.twice Article169.BQ14.unique Article169.BQ14.support
  Article169.BQ14.transpose Article169.BQ14.moment Article169.BQ14.apart
  Article169.BQ14.side_eq from Route60.Q14
open private Article169.Fine66.divisors from Fine66Bounds
open private Article169.R70A16.Cover Article169.R70A16.cells Article169.R70A16.value
  Article169.R70A16.rectangle Article169.R70A16.loss Article169.R70A16.code Article169.R70A16.digit
  Article169.R70A16.num03 Article169.R70A16.num01 Article169.R70A16.num10 Article169.R70A16.num12
  Article169.R70A16.num20 Article169.R70A16.num21 Article169.R70A16.num11 Article169.R70A16.cover
  Article169.R70A16.coverOther Article169.R70A16.code_rows Article169.R70A16.code_band
  Article169.R70A16.code_side Article169.R70A16.local_sieve Article169.R70A16.main_le from R70A16
private theorem scaled (hn : threshold ≤ N) (he : Even N)
    (hs : Article169.R70A16.Cover N S I) (ht : Article169.R70A16.Cover N T J) (hd : Disjoint S T) {v : ℚ} {c : ℝ}
    (hv : Article169.R70A16.value I J ≤ v) (hc : (v : ℝ) ≤ 2 * c) :
    Article169.BQ14.mainSum N S T ≤ c * (T09.X N * Q11.density (small N ordinary)) := by
  have hX := mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  have h₁ := (Article169.R70A16.rectangle hn he hs ht hd).trans
    (mul_le_mul_of_nonneg_left (Rat.cast_le.mpr hv) hX)
  linarith only [h₁,mul_le_mul_of_nonneg_right hc hX]

private theorem price_point (k : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    4.7105121 * (if 4 ≤ k ∧ k ≤ 6 then x else 0) +
    2.1347711 * (if k = 6 then x else 0) + 12.4425897 * (if k = 9 then x else 0) +
    5.1283021 * (if k = 3 then x else 0) + 1.1137466 * (if k = 1 then x else 0) +
    4.2695411 * (if k = 8 then x else 0) + 3.6026956 * (if k = 2 then x else 0)
      ≤ 12.4425897 * x := by
  by_cases hk : k ≤ 9
  · interval_cases k <;> norm_num <;> linarith only [hx]
  · simp only [ite_eq_right (by omega : ¬ (4 ≤ k ∧ k ≤ 6)),
      ite_eq_right (by omega : k ≠ 6),ite_eq_right (by omega : k ≠ 9),
      ite_eq_right (by omega : k ≠ 3),ite_eq_right (by omega : k ≠ 1),
      ite_eq_right (by omega : k ≠ 8),ite_eq_right (by omega : k ≠ 2)]
    linarith only [hx]

private theorem price_loss (hn : threshold ≤ N) (he : Even N) :
    4.7105121 * Article169.R70A16.loss N (fun k ↦ 4 ≤ k ∧ k ≤ 6) +
    2.1347711 * Article169.R70A16.loss N (fun k ↦ k = 6) + 12.4425897 * Article169.R70A16.loss N (fun k ↦ k = 9) +
    5.1283021 * Article169.R70A16.loss N (fun k ↦ k = 3) + 1.1137466 * Article169.R70A16.loss N (fun k ↦ k = 1) +
    4.2695411 * Article169.R70A16.loss N (fun k ↦ k = 8) + 3.6026956 * Article169.R70A16.loss N (fun k ↦ k = 2)
      ≤ 37.3277691 * totalErr N := by
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left (BM17.error hn he)
    (by norm_num : (0:ℝ) ≤ 12.4425897)).trans_eq (by ring))
  simp only [Article169.R70A16.loss,mul_sum,← sum_add_distrib]
  exact sum_le_sum fun t _ ↦ price_point (Article169.R70A16.code N t) (BG17.err N t) (abs_nonneg _)

private theorem mixed_local (hn : threshold ≤ N) (he : Even N) (hi : i < 3) (hj : j < 3)
    (hne : i ≠ j) {v : ℚ} {c : ℝ}
    (hv : Article169.R70A16.value (Article169.R70A16.cells i) (Article169.R70A16.cells j) ≤ v)
    (hc : (v : ℝ) ≤ 2 * c) :
    Article169.Fine66.tri N i j ≤ c * (T09.X N * Q11.density (small N ordinary)) + Article169.R70A16.loss N (fun k ↦ k = Article169.R70A16.digit i + 2 * Article169.R70A16.digit j) := by
  have hs := Article169.R70A16.cover hn hi
  have ht := Article169.R70A16.cover hn hj
  have hd : Disjoint (J12a.band N i) (J12a.band N j) :=
    disjoint_left.mpr fun _ hp hq ↦ hne ((mem_filter.mp hp).2.symm.trans (mem_filter.mp hq).2)
  change Article169.BQ14.moment N (J12a.band N i) (J12a.band N j) ≤ _
  rw [Article169.BQ14.transpose hs.2.1 ht.2.1 hd]
  exact (Article169.R70A16.local_sieve hn he (Article169.BQ14.support hs.2.1 ht.2.1 hd)
    (P := fun k ↦ k = Article169.R70A16.digit i + 2 * Article169.R70A16.digit j) (Article169.R70A16.code_rows hd)).trans
    (add_le_add (scaled hn he hs ht hd hv hc) le_rfl)

private theorem tri12_local (hn : threshold ≤ N) (he : Even N) :
    tri N 1 2 ≤ 0.0041944511538540/2 * (T09.X N * Q11.density (small N ordinary)) + Article169.R70A16.loss N (fun k ↦ k = 1) :=
  mixed_local hn he (by decide) (by decide) (by decide) Article169.R70A16.num12 (by norm_num)

private theorem cube1_local (hn : threshold ≤ N) (he : Even N) :
    cube N 1 ≤ 0.0041094157485181/6 * (T09.X N * Q11.density (small N ordinary)) + Article169.R70A16.loss N (fun k ↦ k = 3) := by
  have hs := Article169.R70A16.cover hn (by decide : 1 < 3)
  have heq : cube N 1 = ∑ t ∈ (J12a.band N 1).powersetCard 3,
      V04.restricted N ordinary (fun _ => 1) (modulus t) := by
    simp only [cube,BQ16.countAt,← Prime55.count_eq,S14.count,← sum_boole]
    rw [sum_comm (s := (J12a.band N 1).powersetCard 3)]
    refine sum_congr rfl fun p hp ↦ ?_
    rw [sum_boole,Article169.Fine66.divisors hs.2.1,card_powersetCard]
  rw [heq]
  have sub : (J12a.band N 1).powersetCard 3 ⊆ (early N).powersetCard 3 := by
    intro t ht
    obtain ⟨h,hc⟩ := mem_powersetCard.mp ht
    exact mem_powersetCard.mpr ⟨h.trans hs.2.1,hc⟩
  have hk : ∀ t ∈ (J12a.band N 1).powersetCard 3, Article169.R70A16.code N t = 3 := by
    intro t ht
    obtain ⟨h,hc⟩ := mem_powersetCard.mp ht
    rw [Article169.R70A16.code_band h,hc]
    decide
  refine (Article169.R70A16.local_sieve hn he sub (P := fun k ↦ k = 3) hk).trans (add_le_add ?_ le_rfl)
  refine (Article169.R70A16.main_le hn he hs (K := 0.0041094157485181/6) ?_).trans ?_
  · have h := (Rat.cast_le (K := ℝ)).mpr Article169.R70A16.num11
    norm_num at h ⊢
    exact h
  · exact le_rfl

private theorem tri01_local (hn : threshold ≤ N) (he : Even N) :
    tri N 0 1 ≤ 0.0054201215508710/2 * (T09.X N * Q11.density (small N ordinary)) + Article169.R70A16.loss N (fun k ↦ k = 6) :=
  mixed_local hn he (by decide) (by decide) (by decide) Article169.R70A16.num01 (by norm_num)

private theorem tri10_local (hn : threshold ≤ N) (he : Even N) :
    tri N 1 0 ≤ 0.0072083525201592/2 * (T09.X N * Q11.density (small N ordinary)) + Article169.R70A16.loss N (fun k ↦ k = 9) :=
  mixed_local hn he (by decide) (by decide) (by decide) Article169.R70A16.num10 (by norm_num)

private theorem tri20_local (hn : threshold ≤ N) (he : Even N) :
    tri N 2 0 ≤ 0.0071274568082249/2 * (T09.X N * Q11.density (small N ordinary)) + Article169.R70A16.loss N (fun k ↦ k = 8) :=
  mixed_local hn he (by decide) (by decide) (by decide) Article169.R70A16.num20 (by norm_num)

private theorem tri21_local (hn : threshold ≤ N) (he : Even N) :
    tri N 2 1 ≤ 0.0041309059207621/2 * (T09.X N * Q11.density (small N ordinary)) + Article169.R70A16.loss N (fun k ↦ k = 2) :=
  mixed_local hn he (by decide) (by decide) (by decide) Article169.R70A16.num21 (by norm_num)

private theorem side_explicit_local (hn : threshold ≤ N) (he : Even N) :
    BQ14.sideTriples N ≤ 0.0216419174290293/2 * (T09.X N * Q11.density (small N ordinary)) + Article169.R70A16.loss N (fun k ↦ 4 ≤ k ∧ k ≤ 6) := by
  have hs := Article169.R70A16.cover hn (by decide : 0 < 3)
  have ht := Article169.R70A16.coverOther hn
  have hd := Article169.BQ14.apart N
  rw [Article169.BQ14.side_eq hn, Article169.BQ14.transpose hs.2.1 ht.2.1 hd]
  exact (Article169.R70A16.local_sieve hn he (Article169.BQ14.support hs.2.1 ht.2.1 hd)
    (P := fun k ↦ 4 ≤ k ∧ k ≤ 6) (Article169.R70A16.code_side N)).trans
    (add_le_add (scaled hn he hs ht hd Article169.R70A16.num03 (by norm_num)) le_rfl)

end Triples

open private Article169.R74PairGrid.all_mass from R74PairGrid
private theorem shared (hn : threshold ≤ N) (he : Even N) :
    10.754803661905823088789077869 * base N +
      (12.623449354672518458411801056 / 3) * (T09.X N * Q11.density (small N ordinary)) +
      5.3207547 * Third58.refund N + 3.169811299999 * R70A12.markedErr N +
      35.7946184 * R74PairGrid.unused N - 406.23197820000018 * totalErr N ≤ Budget64.S N := by
  have h00 : 0.01651472386280223624 * (T09.X N * Q11.density (small N ordinary)) -
      3 * totalErr N ≤ ∑ p ∈ V20.survivors N, ((Anchor57.start N p).card.choose 2 : ℝ) :=
    R70A08.price00 hn he
  unfold R74PairGrid.unused Budget64.S
  rw [← BP16.ledger hn, R64A01.price hn]
  linarith only [Tail74.moments hn, reserve hn he, h00,
    pair01 hn he, pair02 hn he,
    pair11 hn he, pair12 hn he, pair22 hn he,
    side_explicit_local hn he, tri01_local hn he, tri10_local hn he,
    cube1_local hn he, tri12_local hn he, tri20_local hn he, tri21_local hn he,
    R70A12.root_complement hn he, R70A12.singles_marked hn he, Article169.R74PairGrid.all_mass hn he, price_loss hn he]

/-- All ten pair terms and the subtracted triples are priced before
the lower mass substitution. The marked, refund and unused terms survive. -/
theorem finite (hn : threshold ≤ N) (he : Even N) :
    65.04547779206312064897 * (H N + 0.999999999999 * (H N / log N)) +
      5.3207547 * Third58.refund N + 3.169811299999 * R70A12.markedErr N +
      35.7946184 * R74PairGrid.unused N - 406.23197820000018 * totalErr N ≤ Budget64.S N := by
  have h := shared hn he
  have hid := base_id N
  linarith only [h, hid, R71A08.base_tight hn he, P13.hpos (above hn),
    div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)]

theorem count_with_bill (hn : threshold ≤ N) (he : Even N) :
    65.04547779206312064896 * (H N + 0.999999999999 * (H N / log N)) +
      5.3207547 * Third58.refund N + 3.169811299999 * R70A12.markedErr N +
      35.7946184 * R74PairGrid.unused N - 406.23197820000018 * totalErr N -
      Sharp54.bill N < 18 * (D b170 N : ℝ) := by
  have h := finite hn he
  unfold Budget64.S at h
  unfold Sharp54.bill
  have hp := P13.hpos (above hn)
  linarith only [h, Sharp54.account hn, hp, div_nonneg hp.le (log_natCast_nonneg N)]

/-- Expand the unused first-band credit before cancelling its actual triples
against the rank floor. The sign of the resulting mass is positive. -/
theorem joint (hn : threshold ≤ N) (he : Even N) :
    3 * (65.788531854259731422 * (H N + 0.999999999999 * (H N / log N)) +
      5.3207547 * Third58.refund N + 3.169811299999 * R70A12.markedErr N -
      298.84812300000018 * totalErr N - Sharp54.bill N) +
      35.7946184 * (0.596084367729578 * H N + 0.60414579401715 * (H N / log N) -
        (25.7307399 + 41/566 + 589/2547) * totalErr N - Reduction74.cost N) <
      89.7946184 * (D b170 N : ℝ) := by
  have h := count_with_bill hn he
  unfold R74PairGrid.unused at h
  have hs : ((Band59.short N).card:ℝ) ≤ (D b170 N:ℝ) :=
    Nat.cast_le.mpr (Band59.lower_count hn (by norm_num [Band59.index,b170]))
  have hp := P13.hpos (above hn)
  linarith only [h, R71A08.base_tight hn he, Sieve74.ranks hn he, hs,
    Reduction74.price hn he, hp, div_nonneg hp.le (log_natCast_nonneg N)]

#print axioms finite
#print axioms count_with_bill
#print axioms joint
end Article169.Side75A17
