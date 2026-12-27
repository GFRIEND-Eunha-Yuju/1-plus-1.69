import Positive76

/-! The part of the anchor payment above the endpoint used in Clip76.
Multiply the lower chord in R70A14 by the actual falling gap, retaining
the affine tangent to the quadratic product. The weighted lower sieve
only charges moduli with a factor outside the ordinary primorial. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 22000000
open scoped Classical
namespace Article169.B76N04
open Finset Filter Real Sift Base57 Anchor57 BQ16 Charge55
open private Article169.R66A08.edge Article169.R66A08.width Article169.R66A08.tile
  Article169.R66A08.gap Article169.R66A08.gap_bounds Article169.R66A08.spanQ
  Article169.R66A08.tile_band Article169.R66A08.endpoints Article169.R66A08.tile_lower
  Article169.R66A08.first Article169.R66A08.moments_bound Article169.R66A08.limit from R66A08
open private Article169.R70A14.ordinate Article169.R70A14.chord Article169.R70A14.knot
  Article169.R70A14.partition Article169.R70A14.coeffs from R70A14
open private Article169.BQ15.low from Route60.Q15
open private Article169.BN15.local_pos from Route58.N15
open private Article169.R70A12.outside from R70A12
attribute [local irreducible] Mertens52.eps
variable {N i p : ℕ}

def gap (N r : ℕ) := 0.105 - V04.size N r
def extra (N p : ℕ) := ∑ r ∈ start N p, gap N r
def anchorExtra (N : ℕ) := ∑ p ∈ V20.survivors N, extra N p

private def leftGap (i : ℕ) := 0.105 - Article169.R66A08.edge i
private def mid (i : ℕ) := Article169.R66A08.spanQ i / 2
private def slope (i : ℕ) :=
  (Article169.R70A14.ordinate i - Article169.R70A14.ordinate (i+1))/Article169.R66A08.spanQ i
private def intercept (i : ℕ) :=
  leftGap i * Article169.R70A14.ordinate i - slope i * (mid i)^2
private def debit (i : ℕ) :=
  Article169.R70A14.ordinate i + slope i * (leftGap i - 2 * mid i)
private def panel (i : ℕ) :=
  intercept i * (Article169.R66A08.width i - 4/10^12) - debit i * Article169.R66A08.limit i

private theorem signs : ∀ i ∈ range 64, 0 ≤ intercept i ∧ 0 ≤ debit i := by
  decide +kernel

private theorem numeric : 0.00173169174679076159 ≤ ∑ i ∈ range 64, panel i := by
  decide +kernel

private theorem tangent {L w m z x v : ℝ} (hm : 0 ≤ m) (hx : x ≤ w) (hv : L - m*x ≤ v) :
    (w*L - m*z^2) - (L + m*(w-2*z))*x ≤ (w-x)*v := by
  linarith only [mul_nonneg hm (sq_nonneg (x-z)), mul_le_mul_of_nonneg_left hv (sub_nonneg.mpr hx)]

private theorem window (hn : threshold ≤ N) (hi : i < 64) :
    (panel i : ℝ) ≤ ∑ r ∈ Article169.R66A08.tile N i, gap N r * Article169.BQ15.low N r := by
  obtain ⟨_,hb,hd⟩ := Article169.R70A14.coeffs i (mem_range.mpr hi)
  have hb' : (Article169.R70A14.ordinate (i+1):ℝ) ≤ Article169.R70A14.ordinate i := by exact_mod_cast hb
  have hd' : 0 < (Article169.R66A08.spanQ i:ℝ) := by exact_mod_cast hd
  obtain ⟨ha,hc⟩ := signs i (mem_range.mpr hi)
  have ha' : (0:ℝ) ≤ intercept i := by exact_mod_cast ha
  have hc' : (0:ℝ) ≤ debit i := by exact_mod_cast hc
  have hu : (Article169.R66A08.edge (i+1):ℝ) ≤ 0.105 :=
    (Article169.R66A08.endpoints hi).2.2.2.2.trans
      (by norm_num [Range52.edge,Tables.edges,List.getD])
  have h₀ := Article169.R66A08.tile_lower hn hi
  have h₁ := (Article169.R66A08.moments_bound hn hi).2.2.2
  unfold panel
  push_cast
  refine (sub_le_sub (mul_le_mul_of_nonneg_left h₀ ha')
    (mul_le_mul_of_nonneg_left h₁ hc')).trans ?_
  unfold Article169.R66A08.first
  rw [mul_sum,mul_sum,← sum_sub_distrib]
  refine sum_le_sum fun r hr => ?_
  have hr' := Article169.R66A08.tile_band hn hi hr
  obtain ⟨hl,hx⟩ := Article169.R66A08.gap_bounds hn hi hr
  rw [Article169.R66A08.spanQ,Rat.cast_sub] at hd' hx
  unfold Article169.R66A08.gap at hl hx ⊢
  rw [← mul_assoc,Article169.BQ15.low,← mul_assoc,Z13.a,← sub_mul]
  refine mul_le_mul_of_nonneg_right ?_ (Article169.BN15.local_pos hn hr')
  have hv := (Article169.R70A14.chord hu (sub_pos.mp hd') (sub_nonneg.mp hl)
    ((sub_le_sub_iff_right _).mp hx) hb' (Article169.R70A14.knot hi.le)
    (Article169.R70A14.knot (Nat.succ_le_of_lt hi))).trans (BP10.full_factor hn hr')
  have hg : gap N r = (0.105 - (Article169.R66A08.edge i:ℝ)) -
      (log r/log N - (Article169.R66A08.edge i:ℝ)) := by unfold gap V04.size; ring
  rw [hg]
  unfold intercept debit slope leftGap Article169.R66A08.spanQ
  push_cast
  exact tangent (div_nonneg (sub_nonneg.mpr hb') hd'.le) (by linarith only [hu,hx]) hv

theorem weighted_sum (hn : threshold ≤ N) :
    0.00173169174679076159 ≤ ∑ r ∈ J12a.band N 0, gap N r * Article169.BQ15.low N r := by
  have h := (Rat.cast_le (K := ℝ)).mpr numeric
  rw [Rat.cast_ofScientific,Rat.cast_sum] at h
  rw [Article169.R70A14.partition hn]
  exact h.trans (sum_le_sum fun _ hi => window hn (mem_range.mp hi))

theorem transpose (N : ℕ) :
    anchorExtra N = ∑ r ∈ J12a.band N 0, gap N r * S14.count N r := by
  simp only [anchorExtra,extra,start,sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun r _ => ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
  rfl

#print axioms weighted_sum

open Kernel53 Ideal53 Prime55

private def err (N r : ℕ) := |test false N r ordinary (BL18.radius N r) (realAP N) -
  price false N r ordinary (BL18.radius N r) (T09.X N)|

/-- The correction at the base modulus is tiny even for lower tests.
The charged error shares the support already separated in R70A12. -/
private theorem band_error (hn : threshold ≤ N) (he : Even N) :
    (∑ r ∈ J12a.band N 0, err N r) ≤ 1.00000000000001 * R70A12.markedErr N := by
  have h := R70A12.marked_tails (radii := BL18.radius N) hn
    (fun _ hq => Ux17.width_le hn (BD19.admissible hn _ hq)) false
  have hs : (∑ d ∈ G19.late N, |Ux17.E N d|) ≤ R70A12.markedErr N := by
    refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => abs_nonneg _
    exact fun d hd => mem_filter.mpr ⟨inside hn hd,Article169.R70A12.outside hn hd⟩
  have hb (r : ℕ) : |T04.beta false N ordinary (BL18.radius N r)| ≤ 1 / 10^14 := by
    refine (Ux04.beta_small hn he le_rfl _).trans ?_
    exact (div_le_div_of_nonneg_left (by norm_num) (by positivity : (0:ℝ) < 10^15)
      (pow_le_pow_right₀ (by norm_num) (by decide : 15 ≤ 10000))).trans (by norm_num)
  refine le_trans (b := ∑ d ∈ G19.late N, err N d)
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => abs_nonneg _) ?_
  rw [show (1.00000000000001:ℝ) = 1 + 1/10^14 by norm_num,add_mul,one_mul]
  refine le_trans ?_ (add_le_add h (mul_le_mul_of_nonneg_left hs (by positivity)))
  rw [mul_sum,← sum_add_distrib]
  refine sum_le_sum fun d _ => (abs_sub_le _ _ _).trans (add_le_add le_rfl ?_)
  rw [Ux17.center,T04.center,add_sub_cancel_left,abs_mul]
  exact mul_le_mul_of_nonneg_right (hb d) (abs_nonneg _)

private theorem point_lower (hn : threshold ≤ N) (he : Even N) {r : ℕ} (hr : r ∈ J12a.band N 0) :
    BE11.base N * Article169.BQ15.low N r - err N r ≤ S14.count N r := by
  have pr := (Prime55.facts hn (mem_filter.mp hr).1).1
  have h : BE11.base N * Article169.BQ15.low N r =
      Ideal53.price false N r ordinary (BL18.radius N r) (T09.X N) := by
    rw [Ideal53.price,Nat.totient_prime pr,Nat.cast_sub pr.one_le,Nat.cast_one,
      BE11.base,Article169.BQ15.low,Z13.a]
    ring
  rw [h,Prime55.count_eq]
  refine le_trans ?_ (Test53.tests hn he (by norm_num [ordinary] : 0 < ordinary)
    r (BL18.radius N r)).1
  unfold err
  rw [sub_le_comm,abs_sub_comm]
  exact le_abs_self _

private theorem base_nn (he : Even N) : 0 ≤ BE11.base N :=
  mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le

open private Article169.R70A14.lowerSum from R70A14
theorem anchors (hn : threshold ≤ N) (he : Even N) :
    BE11.base N * 0.18684061607285451 - 1.00000000000001 * R70A12.markedErr N ≤
      J12a.bandCount N 0 := by
  rw [Band55.count_band]
  refine (sub_le_sub (mul_le_mul_of_nonneg_left (Article169.R70A14.lowerSum hn) (base_nn he))
    (band_error hn he)).trans ?_
  rw [mul_sum,← sum_sub_distrib]
  exact sum_le_sum fun _ hr => point_lower hn he hr

theorem gap_base (hn : threshold ≤ N) (he : Even N) :
    BE11.base N * 0.00173169174679076159 - 0.017967798085292 * R70A12.markedErr N ≤
      anchorExtra N := by
  have hcap : (0:ℝ) ≤ 0.105 - ordinary := by norm_num [ordinary]
  have hm : 0 ≤ R70A12.markedErr N := sum_nonneg fun _ _ => abs_nonneg _
  have he' := (mul_le_mul_of_nonneg_left (band_error hn he) hcap).trans
    (show (0.105 - ordinary) * (1.00000000000001 * R70A12.markedErr N) ≤
      0.017967798085292 * R70A12.markedErr N by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (by norm_num [ordinary]) hm)
  rw [transpose]
  refine (sub_le_sub (mul_le_mul_of_nonneg_left (weighted_sum hn) (base_nn he)) he').trans ?_
  rw [mul_sum,mul_sum,← sum_sub_distrib]
  refine sum_le_sum fun r hr => ?_
  have h0 : 0 ≤ gap N r := sub_nonneg.mpr (BM19.band_size hr).2.le
  have hu : gap N r ≤ 0.105 - ordinary := sub_le_sub_left (BM19.band_size hr).1 _
  linarith only [mul_le_mul_of_nonneg_left (point_lower hn he hr) h0,
    mul_le_mul_of_nonneg_right hu (show 0 ≤ err N r from abs_nonneg _)]

theorem anchor_gap (hn : threshold ≤ N) (he : Even N) :
    0.02234287384232202 * H N + 0.02234287384229967 * (H N / log N) -
      0.017967798085292 * R70A12.markedErr N <
      ∑ p ∈ V20.survivors N, ∑ r ∈ start N p, (0.105 - V04.size N r) := by
  change _ < anchorExtra N
  have hb : 12.9023389317 * (H N + 0.999999999999 * (H N / log N)) ≤ BE11.base N :=
    R71A08.base_tight hn he
  have hp := P13.hpos (above hn)
  linarith only [gap_base hn he,hb,hp,div_nonneg hp.le (log_natCast_nonneg N)]

#print axioms anchors
#print axioms anchor_gap

-- Coupling to the pointwise polynomial, prior to summing and rounding.
theorem anchor_total (hn : threshold ≤ N) (he : Even N) :
    0.02234287384232202 * H N + 0.02234287384229967 * (H N / log N) -
      0.017967798085292 * totalErr N < anchorExtra N := by
  have h := anchor_gap hn he
  change _ < anchorExtra N at h
  linarith only [h,R70A12.marked_le N]

theorem eventual_gap : ∀ᶠ N : ℕ in atTop, Even N →
    0.02234287384232202 * H N <
      ∑ p ∈ V20.survivors N, ∑ r ∈ start N p, (0.105 - V04.size N r) := by
  filter_upwards [Prefix54.eventual,eventually_ge_atTop threshold] with N hb hn he
  change _ < anchorExtra N
  have hp := P13.hpos (above hn)
  have hbase : 12.9023389317 * (H N + 0.999999999999 * (H N / log N)) ≤ BE11.base N :=
    R71A08.base_tight hn he
  linarith only [gap_base hn he,hbase,R70A12.marked_le N,hp,Band55.small_error hn hb,
    div_nonneg hp.le (log_natCast_nonneg N)]

open private Article169.Next75A18.limits from Next75A18
open private Article169.BQ16.hits Article169.BQ16.side_eq from Route60.Q16


private theorem no_anchor (h : countAt N p 0 = 0) : extra N p = 0 := by
  have hz : (start N p).card = 0 := h
  rw [extra,card_eq_zero.mp hz,sum_empty]

/-- The true first row consists of the endpoint credit and the full gap. -/
theorem row_exact (N p : ℕ) :
    0.1895 * countAt N p 0 + extra N p =
      ∑ r ∈ J12a.band N 0 with r ∣ N-p, pay N r := by
  change 0.1895 * ((start N p).card:ℝ) + (∑ r ∈ start N p, gap N r) =
    ∑ r ∈ start N p, pay N r
  rw [mul_comm,← nsmul_eq_mul,← sum_const,← sum_add_distrib]
  refine sum_congr rfl fun r hr => ?_
  have hs := (BM19.band_size (mem_filter.mp hr).1).2
  unfold gap pay Base57.y
  rw [max_eq_right (by linarith only [hs])]
  ring

theorem payment (hn : threshold ≤ N) (hp : p ∈ V20.survivors N) :
    0.1895 * countAt N p 0 + 0.175 * countAt N p 1 +
      0.16 * countAt N p 2 + Clip76.tail N p + extra N p ≤ Base57.cost N p := by
  let row (i : ℕ) := ∑ q ∈ J12a.band N i with q ∣ N-p, pay N q
  have hrows : (∑ i ∈ range 16, row i) = Base57.cost N p := by
    rw [BG01.cost_eq hn hp]
    simp only [row,J12a.band,sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun q hq ↦ ?_
    have hlev : Tables.level N q < 16 :=
      (F18.low_iff (above hn) (Prime55.facts hn hq).1).mpr
        (F18.mem_late.mp (mem_filter.mp hq).1).2.2
    simp [hlev]
  have get (i : ℕ) (hi : i < 16) (c : ℝ) (hc : c ≤ 0.2945 - Range52.edge (i+1)) :
      c * (countAt N p i:ℝ) ≤ row i := by
    rw [countAt,mul_comm,← nsmul_eq_mul,← sum_const]
    refine sum_le_sum fun q hq ↦ le_trans ?_ (le_max_right _ _)
    have h := (Article169.Next75A18.limits hn hi (mem_filter.mp hq).1).2
    unfold y
    linarith only [hc,h]
  rw [← hrows]
  refine le_trans (b := ∑ i ∈ range 8, row i) ?_
    (sum_le_sum_of_subset_of_nonneg (range_mono (by decide : 8 ≤ 16))
      fun _ _ _ ↦ sum_nonneg fun _ _ ↦ BG01.pay_nonneg _ _)
  simp only [sum_range_succ,sum_range_zero,zero_add,Clip76.tail]
  have h0 : 0.1895 * countAt N p 0 + extra N p = row 0 := row_exact N p
  have h1 := get 1 (by decide) 0.175 (by norm_num [Range52.edge,Tables.edges,List.getD])
  have h2 := get 2 (by decide) 0.16 (by norm_num [Range52.edge,Tables.edges,List.getD])
  have h3 := get 3 (by decide) 0.15175 (by norm_num [Range52.edge,Tables.edges,List.getD])
  have h4 := get 4 (by decide) 0.14275 (by norm_num [Range52.edge,Tables.edges,List.getD])
  have h5 := get 5 (by decide) 0.12775 (by norm_num [Range52.edge,Tables.edges,List.getD])
  have h6 := get 6 (by decide) 0.11075 (by norm_num [Range52.edge,Tables.edges,List.getD])
  have h7 := get 7 (by decide) 0.0991875 (by norm_num [Range52.edge,Tables.edges,List.getD])
  linarith only [h0,h1,h2,h3,h4,h5,h6,h7]

theorem point (hn : threshold ≤ N) (hp : p ∈ V20.survivors N) :
    (Clip76.poly (countAt N p 0) (countAt N p 1) (countAt N p 2) : ℝ) / 30000 +
      (1/2:ℝ) * (countAt N p 0:ℝ) * Clip76.tail N p -
      0.379375 * ((countAt N p 0).choose 3:ℝ) + extra N p ≤ max 0 (-score N p) := by
  have hb := Clip76.cap hp
  have hx := Clip76.check ⟨countAt N p 0,by omega⟩ ⟨countAt N p 1,by omega⟩
    ⟨countAt N p 2,by omega⟩ (by dsimp; omega)
  have h := (Int.cast_le (R := ℝ)).mpr hx
  dsimp only at h
  rw [Int.cast_max] at h
  push_cast at h
  have hu := payment hn hp
  have hg := Clip76.charge hp
  have ht : 0 ≤ Clip76.tail N p := by unfold Clip76.tail; positivity
  have hm : 0 ≤ max 0 (-score N p) := le_max_left _ _
  have hs := le_max_right (0:ℝ) (-score N p)
  unfold score at hs hm ⊢
  rcases le_max_iff.mp h with h|h
  · split at hg
    · rename_i hz
      linarith only [h,hg,hm,no_anchor hz]
    · rename_i hne
      have hk : 1 ≤ (countAt N p 0:ℝ) := by exact_mod_cast (show 1 ≤ countAt N p 0 by omega)
      linarith only [h,hg,hs,hu,hk,Nat.cast_nonneg (α := ℝ) (countAt N p 1),
        Nat.cast_nonneg (α := ℝ) (countAt N p 2)]
  · split at hg <;> linarith only [h,hg,hs,hu,ht]

theorem moments (hn : threshold ≤ N) :
    (345 * J12a.bandCount N 0 +
      5340 * (∑ p ∈ V20.survivors N, ((start N p).card.choose 2:ℝ)) +
      5250 * cross N 0 1 + 4800 * cross N 0 2 + 5160 * diag N 1 + 3880 * cross N 1 2 +
      3730 * diag N 2 -
      2130 * (∑ p ∈ V20.survivors N, ((Duo55.hits (V20.low N (N-p))).choose 3:ℝ)) -
      1750 * BQ14.sideTriples N - 3210 * Base58.triples N -
      1280 * Fine66.tri N 0 1 - 3120 * Fine66.tri N 1 0 - 2940 * Fine66.cube N 1 -
      2670 * Fine66.tri N 2 0 - 830 * Fine66.tri N 2 1) / 30000 +
    (0.15175 * block N 3 + 0.14275 * block N 4 +
      0.12775 * block N 5 + 0.11075 * block N 6 + 0.0991875 * block N 7) / 2 -
    0.379375 * Base58.triples N + anchorExtra N ≤ Clip76.refund N := by
  have he : J12a.bandCount N 0 = ∑ p ∈ V20.survivors N, ((start N p).card:ℝ) := by
    have h := BM01.start_sum N
    simp only [sum_const,nsmul_eq_mul,← sum_mul] at h
    linarith only [h]
  rw [he,BQ13.block_hits N (by decide : 3 ≠ 0),
    BQ13.block_hits N (by decide : 4 ≠ 0),
    BQ13.block_hits N (by decide : 5 ≠ 0),
    BQ13.block_hits N (by decide : 6 ≠ 0),
    BQ13.block_hits N (by decide : 7 ≠ 0)]
  simp only [BQ16.diag,BQ16.cross,Base58.triples,Fine66.tri,Fine66.cube,BQ14.sideTriples,
    anchorExtra,Clip76.refund,mul_sum,← sum_add_distrib,← sum_sub_distrib,sum_div,← sum_add_distrib]
  refine sum_le_sum fun p hp ↦ ?_
  have h := point hn hp
  rw [Article169.BQ16.side_eq hp, Article169.BQ16.hits,
    ← BN01.band_card hp (by decide : 0 < 16), ← BN01.band_card hp (by decide : 1 < 16),
    ← BN01.band_card hp (by decide : 2 < 16)]
  unfold Clip76.poly Clip76.tail at h
  push_cast at h
  simp only [Base60.a,start,countAt,Nat.add_assoc] at h ⊢
  linarith only [h]


#print axioms eventual_gap
#print axioms payment
#print axioms point
#print axioms moments

/-- Anchor incidences already have positive excess over 0.178. Thus the
gap survives the clipping step without costing any extra triple term. -/
theorem explicit_refund (hn : threshold ≤ N) (he : Even N) :
    0.21110806529436748 * H N + 0.08799368932835233 * (H N / Real.log N) -
      6.69540625 * totalErr N - 0.029467798085293 * R70A12.markedErr N < Clip76.refund N := by
  have hp := P13.hpos (above hn)
  have hm : 0 ≤ R70A12.markedErr N := sum_nonneg fun _ _ => abs_nonneg _
  have hg := anchor_gap hn he
  change _ < anchorExtra N at hg
  have ha := anchors hn he
  unfold BE11.base at ha
  have h3 := Pair74.lower hn he (by decide : 3 ≤ 3) (by decide)
  have h4 := Pair74.lower hn he (by decide : 3 ≤ 4) (by decide)
  have h5 := Pair74.lower hn he (by decide : 3 ≤ 5) (by decide)
  have h6 := Pair74.lower hn he (by decide : 3 ≤ 6) (by decide)
  have h7 := Pair74.lower hn he (by decide : 3 ≤ 7) (by decide)
  norm_num [Pair74.rate,List.getD] at h3 h4 h5 h6 h7
  linarith only [hm,hg,hp,div_nonneg hp.le (Real.log_natCast_nonneg N), moments hn,
    ha,R71A08.base_tight hn he,h3,h4,h5,h6,h7,
    R71A08.anchor_full_tight hn he,R66A08.pair01 hn he,R66A08.pair02 hn he,
    Rect64.pair11 hn he,Rect64.pair12 hn he,Rect64.pair22 hn he,
    R71A11.explicit_all_refined hn he,R71A09.side_explicit hn he,R71A10.explicit_sharp hn he,
    R70A16.tri01 hn he,R70A16.tri10 hn he,R70A16.cube1 hn he,
    R70A16.tri20 hn he,R70A16.tri21 hn he]


theorem lower (hn : threshold ≤ N) (he : Even N) :
    2.6983278631442647 * H N + 2.0066740655808557 * (H N / log N) +
      0.83445057255453 * R70A12.markedErr N - 55.46857443820226 * totalErr N <
      Clip76.mass N := by
  have hp := P13.hpos (above hn)
  have ht : 0 ≤ totalErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  have hm : 0 ≤ R70A12.markedErr N := sum_nonneg fun _ _ => abs_nonneg _
  unfold Clip76.mass
  rw [lt_div_iff₀ (by norm_num : (0:ℝ) < 0.178)]
  linarith only [Clip76.clean_sum hn,explicit_refund hn he,Clip76.signed hn he,hp,ht,hm,
    div_nonneg hp.le (Real.log_natCast_nonneg N)]

theorem eventual : ∀ᶠ N : ℕ in atTop, Even N →
    2.6983278631442646 * H N < Clip76.mass N ∧
    2.6983278631442646 * H N < ((candidates N).card:ℝ) := by
  filter_upwards [Prefix54.eventual,eventually_ge_atTop threshold] with N hb hn he
  have hp := P13.hpos (above hn)
  have hm : 0 ≤ R70A12.markedErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  suffices h : 2.6983278631442646 * H N < Clip76.mass N from ⟨h,h.trans_le (Clip76.cap_mass N)⟩
  linarith only [hp,div_nonneg hp.le (Real.log_natCast_nonneg N),hm,lower hn he,Band55.small_error hn hb]

#print axioms explicit_refund
#print axioms lower
#print axioms eventual

/-- The anchor gap can be extracted exactly, before choosing any polynomial.
When an anchor occurs, even the endpoint payment exceeds the clipping cutoff. -/
theorem clip_split (hn : threshold ≤ N) (hp : p ∈ V20.survivors N) :
    max 0 (-score N p) = extra N p + max 0 (-score N p - extra N p) := by
  by_cases hz : countAt N p 0 = 0
  · rw [no_anchor hz, sub_zero, zero_add]
  have hk : (1:ℝ) ≤ countAt N p 0 := by exact_mod_cast (show 1 ≤ countAt N p 0 by omega)
  have ht : 0 ≤ Clip76.tail N p := by unfold Clip76.tail; positivity
  have hg : 0 ≤ extra N p :=
    sum_nonneg fun _ h => sub_nonneg.mpr (BM19.band_size (mem_filter.mp h).1).2.le
  have hr : 0 ≤ -score N p - extra N p := by
    unfold score
    linarith only [payment hn hp,hk,ht,Nat.cast_nonneg (α := ℝ) (countAt N p 1),
      Nat.cast_nonneg (α := ℝ) (countAt N p 2)]
  rw [max_eq_right hr,max_eq_right (by linarith only [hr,hg] : 0 ≤ -score N p)]
  ring

theorem refund_split (hn : threshold ≤ N) :
    Clip76.refund N = anchorExtra N +
      ∑ p ∈ V20.survivors N, max 0 (-score N p - extra N p) := by
  rw [Clip76.refund,anchorExtra,← sum_add_distrib]
  exact sum_congr rfl fun _ hp => clip_split hn hp

/-- Any other polynomial using the original eight endpoint payments can
receive the same correction once, independent of its coefficients. -/
theorem lift (hn : threshold ≤ N) (he : Even N) {f : ℕ → ℝ}
    (hf : ∀ p ∈ V20.survivors N, f p ≤ max 0
      (0.1895 * countAt N p 0 + 0.175 * countAt N p 1 + 0.16 * countAt N p 2 +
        Clip76.tail N p - 0.178 : ℝ)) :
    (∑ p ∈ V20.survivors N, f p) +
      (0.02234287384232202 * H N + 0.02234287384229967 * (H N / log N) -
        0.017967798085292 * R70A12.markedErr N) < Clip76.refund N := by
  rw [refund_split hn,add_comm (anchorExtra N)]
  refine add_lt_add_of_le_of_lt (sum_le_sum fun p hp => ?_) (anchor_gap hn he)
  refine (hf p hp).trans (max_le_max le_rfl ?_)
  unfold score
  linarith only [payment hn hp]

#print axioms refund_split
#print axioms lift
end Article169.B76N04
