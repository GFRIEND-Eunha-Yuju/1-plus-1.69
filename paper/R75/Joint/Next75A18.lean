import Side75A18
import Route60.Q11
import Sieve74

/-! The side interval [0.1345,0.15175).  Price the positive residual
against the full product radius.  The two affine upper bounds below
apply to the product of the residual and the sieve factor. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 4800000
open scoped Classical
namespace Article169.Next75A18
open Finset Filter Sift Anchor57 Charge55 R70A01 Panel74
open private Article169.Side75A18.pair from Side75A18
open private Article169.BM15.discrepancy from Route57.M15
open private Article169.R70A13.bag_label from R70A13
open private Article169.BN15.lower_moment Article169.BN15.moment
  Article169.BN15.old Article169.BN15.gap_bounds Article169.BN15.local_pos from Route58.N15
open private Article169.BQ11.product_eq from Route60.Q11
open private Article169.R64A03.price_pair from R64A03
open private Article169.BP11.cut_iff from Route59.P11

variable {N i r q : ℕ} {z : ℕ × ℕ}
def strip (N : ℕ) := (panel N).filter fun z =>
  0.1345 ≤ V04.size N z.2 ∧ V04.size N z.2 < 0.15175
def mass (N : ℕ) := ∑ z ∈ strip N, residue N z * BP03.orderedActual N z

private def C (i : ℕ) : ℝ := if i = 3 then 0.185646 else 0.189626
private def L (i : ℕ) : ℝ := if i = 3 then 4.2314 else 4.422
private def K (i : ℕ) : ℝ := if i = 3 then 4.65252 else 4.89656
private def plane (i : ℕ) (x y : ℝ) := C i - L i*x - K i*y
private def minor (i : ℕ) (x y : ℝ) :=
  plane i x y * (0.283-x) - (101/2400-x-y) *
    ((BM15.offset i:ℝ) + (BM15.slope i:ℝ)*(0.15175-y) - (BN15.rate i:ℝ)*x)

/-- For fixed anchor gap, concavity of the difference after clearing
the denominator reduces the side coordinate to two endpoint tests. -/
private theorem chord {x y a b : ℝ} (ha : a ≤ y) (hb : y ≤ b) (hab : a < b)
    (hs : 0 ≤ (BM15.slope i:ℝ)) (hu : 0 ≤ minor i x a) (hv : 0 ≤ minor i x b) :
    0 ≤ minor i x y := by
  apply nonneg_of_mul_nonneg_right _ (sub_pos.mpr hab)
  have h := add_nonneg (mul_nonneg (sub_nonneg.mpr hb) hu) (mul_nonneg (sub_nonneg.mpr ha) hv)
  have hp := mul_nonneg (mul_nonneg hs (sub_nonneg.mpr ha))
    (mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr hab.le))
  unfold minor plane at h ⊢
  linarith only [h,hp]

private theorem major3 {x y : ℝ} (ha : 0.009 ≤ y) (hb : y ≤ 0.01725) :
    0 ≤ minor 3 x y := by
  have h1 : (BM15.slope 3:ℝ) = 38959/8250 := by
    rw [show BM15.slope 3 = 38959/8250 by decide +kernel]; norm_num
  have h2 : (BM15.offset 3:ℝ) = 9166777/16500000 := by
    rw [show BM15.offset 3 = 9166777/16500000 by decide +kernel]; norm_num
  have h3 : (BN15.rate 3:ℝ) = 3.22316 := by norm_num [BN15.rate,List.getD]
  apply chord ha hb (by norm_num) (by rw [h1]; norm_num)
  · norm_num [minor,plane,C,L,K,h1,h2,h3]
    linarith only [sq_nonneg (x - (0.185646 + 4.2314*0.283 - (9166777/16500000 +
      38959/8250*0.15175) - 101/2400*3.22316 - 0.009*(4.65252-3.22316-38959/8250)) /
      (2*(4.2314-3.22316)))]
  · norm_num [minor,plane,C,L,K,h1,h2,h3]
    linarith only [sq_nonneg (x - (0.185646 + 4.2314*0.283 - (9166777/16500000 +
      38959/8250*0.15175) - 101/2400*3.22316 - 0.01725*(4.65252-3.22316-38959/8250)) /
      (2*(4.2314-3.22316)))]

private theorem major4 {x y : ℝ} (hx : x ≤ 0.018) (ha : 0 ≤ y) (hb : y ≤ 0.009) :
    0 ≤ minor 4 x y := by
  have h1 : (BM15.slope 4:ℝ) = 9103/1800 := by
    rw [show BM15.slope 4 = 9103/1800 by decide +kernel]; norm_num
  have h2 : (BM15.offset 4:ℝ) = 18279091/36000000 := by
    rw [show BM15.offset 4 = 18279091/36000000 by decide +kernel]; norm_num
  have h3 : (BN15.rate 4:ℝ) = 3.9335 := by norm_num [BN15.rate,List.getD]
  apply chord ha hb (by norm_num) (by rw [h1]; norm_num)
  · norm_num [minor,plane,C,L,K,h1,h2,h3]
    linarith only [sq_nonneg (x - (0.189626 + 4.422*0.283 - (18279091/36000000 +
      9103/1800*0.15175) - 101/2400*3.9335) / (2*(4.422-3.9335)))]
  · norm_num [minor,plane,C,L,K,h1,h2,h3]
    linarith only [hx,sq_nonneg (x-0.018)]

private def gap (N q : ℕ) := 0.15175 - V04.size N q

private theorem limits (hn : threshold ≤ N) (hi : i < 16) (hq : q ∈ J12a.band N i) :
    Range52.edge i ≤ V04.size N q ∧ V04.size N q < Range52.edge (i+1) := by
  have hp := (Prime55.facts hn (mem_filter.mp hq).1).1
  obtain ⟨hu,hl⟩ := mem_sdiff.mp (BL09.band_subset hn hi hq)
  exact ⟨le_of_not_gt fun h => hl (mem_filter.mpr ⟨mem_range.mpr
    ((Article169.BP11.cut_iff hn hp).mpr h),hp⟩),
    (Article169.BP11.cut_iff hn hp).mp (mem_range.mp (mem_filter.mp hu).1)⟩

private theorem side (hn : threshold ≤ N) (hi : i = 3 ∨ i = 4) (hq : q ∈ J12a.band N i)
    {x : ℝ} (hx : x ≤ 0.018) :
    0 ≤ gap N q ∧ gap N q ≤ 0.01725 ∧ 0 ≤ minor i x (gap N q) := by
  have h := limits hn (show i < 16 by omega) hq
  rcases hi with rfl|rfl
  · norm_num [Range52.edge,Tables.edges,List.getD] at h
    unfold gap
    exact ⟨by linarith only [h],by linarith only [h],
      major3 (by linarith only [h]) (by linarith only [h])⟩
  · norm_num [Range52.edge,Tables.edges,List.getD] at h
    unfold gap
    exact ⟨by linarith only [h],by linarith only [h],
      major4 hx (by linarith only [h]) (by linarith only [h])⟩

private theorem weight {x y u p : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 0.018)
    (hy : 0 ≤ y) (hy' : y ≤ 0.01725) (hu : 0 ≤ u)
    (hp : p ≤ (101/2400-x-y)/(0.283-x))
    (hf : u + (BN15.rate i:ℝ)*x ≤
      (BM15.offset i:ℝ) + (BM15.slope i:ℝ)*(0.15175-y))
    (hm : 0 ≤ minor i x y) :
    p ≤ 505/3396 ∧ p*u ≤ plane i x y := by
  have hd : 0 < 0.283-x := by linarith only [hx']
  refine ⟨hp.trans ((div_le_iff₀ hd).mpr (by linarith only [hx,hy])),?_⟩
  refine (mul_le_mul_of_nonneg_right hp hu).trans ?_
  rw [div_mul_eq_mul_div, div_le_iff₀ hd]
  unfold minor at hm
  linarith only [hm,mul_le_mul_of_nonneg_left hf
    (show 0 ≤ 101/2400-x-y by linarith only [hx',hy'])]

private theorem point (hn : threshold ≤ N) (hi : i = 3 ∨ i = 4) (hz : z ∈ pairs N i) :
    residue N z ≤ 505/3396 ∧
    residue N z * BN15.actual N z.1 z.2 ≤ plane i (BN15.gap N z.1) (gap N z.2) := by
  obtain ⟨hr,hq⟩ := mem_product.mp (mem_filter.mp hz).1
  have hit : i < 16 := by omega
  obtain ⟨hx,hx'⟩ := Article169.BN15.gap_bounds hn hr
  obtain ⟨hy,hy',hm⟩ := side hn hi hq hx'
  obtain ⟨hu,hf⟩ := BN15.factor hn hit hr hq
  refine weight hx hx' hy hy' hu ?_ ?_ hm
  · have hd : 0 < 0.178 + V04.size N z.1 := by
      unfold BN15.gap at hx'; linarith only [hx']
    have hl : V04.size N z.2 < 0.2945 := by unfold gap at hy; linarith only [hy]
    refine max_le (div_nonneg (by linarith only [hx',hy']) (by linarith only [hx'])) ?_
    rw [R70A01.fee,R70A04.price,← sub_div,
      show 0.283 - BN15.gap N z.1 = 0.178 + V04.size N z.1 by unfold BN15.gap; ring]
    refine div_le_div_of_nonneg_right ?_ hd.le
    unfold BN11.price Base57.pay Base57.y R70A04.share R66A12.high BN15.gap gap
    rw [max_eq_left (sub_nonpos.mpr hl.le),max_eq_right (sub_nonneg.mpr hl.le),
        max_eq_right (by norm_num : (0:ℝ) ≤ 0.2945/3 - 0)]
    exact le_of_eq (by ring)
  · rw [gap,sub_sub_cancel]
    exact hf.trans (BM15.factor hn hit hq le_rfl)

private def term (N i : ℕ) (z : ℕ × ℕ) :=
  plane i (BN15.gap N z.1) (gap N z.2) * Z13.a z.1 * Z13.a z.2

private def error (N i : ℕ) :=
  ∑ z ∈ pairs N i, Article169.BM15.discrepancy N {z.1,z.2}

private theorem sieve (hn : threshold ≤ N) (he : Even N) (hi : i = 3 ∨ i = 4) :
    (∑ z ∈ pairs N i, residue N z * BP03.orderedActual N z) ≤
      BE11.base N * (∑ z ∈ pairs N i, term N i z) + 505/3396 * error N i := by
  have hb : 0 ≤ BE11.base N :=
    mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  rw [error,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun z hz => ?_
  obtain ⟨hr,hq⟩ := mem_product.mp (mem_filter.mp hz).1
  have hne := (mem_filter.mp hz).2
  have pr := (Prime55.facts hn (mem_filter.mp hr).1).1
  have pq := (Prime55.facts hn (mem_filter.mp hq).1).1
  have hlev : Kernel53.factor true N ordinary (BE07.radius N {z.1,z.2}) ≤
      BN15.actual N z.1 z.2 := by
    rw [BE07.radius,modulus,prod_pair hne,Nat.cast_mul]
    exact le_rfl
  have ha : Anchor57.actual N z ≤
      Ideal53.price true N (modulus {z.1,z.2}) ordinary (BE07.radius N {z.1,z.2}) (T09.X N) +
        Article169.BM15.discrepancy N {z.1,z.2} := by
    refine (Test53.tests hn he (by norm_num [ordinary] : 0 < ordinary)
      (modulus {z.1,z.2}) (BE07.radius N {z.1,z.2})).2.trans ?_
    rw [add_comm, ← sub_le_iff_le_add]
    exact le_abs_self _
  have hprice := Article169.R64A03.price_pair he pr pq hne hlev
  have ho := ((BP03.orderedActual_le_primeActual N z).trans
    (BP03.primeActual_le_actual N z)).trans (ha.trans (add_le_add hprice le_rfl))
  obtain ⟨hp,hm⟩ := point hn hi hz
  refine (mul_le_mul_of_nonneg_left ho (show 0 ≤ residue N z from le_max_left _ _)).trans ?_
  rw [mul_add]
  refine add_le_add ?_ (mul_le_mul_of_nonneg_right hp (abs_nonneg _))
  have h := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hm (Article169.BN15.local_pos hn hr))
    (Article169.BN15.local_pos hn hq)) hb
  exact le_trans (le_of_eq (by unfold Z13.a; ring)) h

private def W (N i : ℕ) := ∑ p ∈ J12a.band N i, Z13.a p
private def X (N : ℕ) := ∑ p ∈ J12a.band N 0, BN15.gap N p * Z13.a p
private def Y (N i : ℕ) := ∑ p ∈ J12a.band N i, gap N p * Z13.a p

private theorem integrate (N : ℕ) (hi : 1 ≤ i) :
    (∑ z ∈ pairs N i, term N i z) =
    C i * (W N 0 * W N i) - L i * (X N * W N i) - K i * (W N 0 * Y N i) := by
  rw [Article169.BQ11.product_eq N hi]
  unfold W X Y
  simp only [sum_product,sum_mul_sum]
  simp only [mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun r _ => sum_congr rfl fun q _ => ?_
  unfold term plane
  ring

private theorem widths (hn : threshold ≤ N) (hi : i < 16) :
    (BL09.width i:ℝ) - 2/10^9 ≤ W N i ∧ W N i ≤ (BL09.width i:ℝ) :=
  ⟨BD11.band_numeric hn hi, BL09.band_numeric hn hi⟩

private theorem anchor (hn : threshold ≤ N) : 0.001738828923 ≤ X N := by
  have h := Article169.BN15.lower_moment hn (by decide : 0 < 16)
    (by norm_num : (0:ℚ) ≤ 0.105)
  rw [show Article169.BN15.moment 0 0.105 = 1997914433341/1149000000000000 by decide +kernel,
    show ((0.105:ℚ):ℝ) = 0.105 by norm_num] at h
  exact le_trans (by norm_num) h

private def lowerY (i : ℕ) : ℝ := if i = 3 then 0.000783775833 else 0.000277931264
private def bound (i : ℕ) : ℝ := if i = 3 then 0.000951796633 else 0.001450395718

private theorem partner (hn : threshold ≤ N) (hi : i = 3 ∨ i = 4) :
    lowerY i ≤ Y N i := by
  have h := Article169.BN15.lower_moment hn (show i < 16 by omega)
    (by norm_num : (0:ℚ) ≤ 0.15175)
  rw [show ((0.15175:ℚ):ℝ) = 0.15175 by norm_num] at h
  refine le_trans ?_ h
  rcases hi with rfl|rfl
  · rw [show Article169.BN15.moment 3 0.15175 = 783775833/1000000000000 by decide +kernel]
    norm_num [lowerY]
  · rw [show Article169.BN15.moment 4 0.15175 = 1085669/3906250000 by decide +kernel]
    norm_num [lowerY]

private theorem estimate (hn : threshold ≤ N) (hi : i = 3 ∨ i = 4) :
    (∑ z ∈ pairs N i, term N i z) ≤ bound i := by
  rw [integrate N (by omega)]
  obtain ⟨hl,hu⟩ := widths hn (by decide : 0 < 16)
  obtain ⟨hl',hu'⟩ := widths hn (show i < 16 by omega)
  have hw : 0 ≤ (BL09.width i:ℝ) - 2/10^9 := by
    rcases hi with rfl|rfl <;> norm_num [BL09.width,List.getD]
  have hy : 0 ≤ lowerY i := by unfold lowerY; split <;> norm_num
  have hm := mul_le_mul hu hu' (hw.trans hl') (by norm_num [BL09.width,List.getD])
  have hx := mul_le_mul (anchor hn) hl' hw ((show (0:ℝ) ≤ 0.001738828923 by norm_num).trans
    (anchor hn))
  have hq := mul_le_mul hl (partner hn hi) hy
    ((show 0 ≤ (BL09.width 0:ℝ) - 2/10^9 by norm_num [BL09.width,List.getD]).trans hl)
  rcases hi with rfl|rfl <;>
    norm_num [C,L,K,bound,lowerY,BL09.width,List.getD] at hm hx hq ⊢ <;>
    linarith only [hm,hx,hq]

private theorem joint_error (hn : threshold ≤ N) (he : Even N) :
    error N 3 + error N 4 ≤ 3 * totalErr N := by
  have hd : Disjoint (bag N 3) (bag N 4) := by
    refine disjoint_left.mpr fun t ht hu => ?_
    have a := Article169.R70A13.bag_label hn (by decide : 3 < 16) ht
    have b := Article169.R70A13.bag_label hn (by decide : 4 < 16) hu
    have hh := a.symm.trans b
    simp at hh
  have h : (∑ t ∈ bag N 3 ∪ bag N 4, Article169.BM15.discrepancy N t) ≤
      (1+2) * totalErr N := by
    refine BM17.mixed_abs_sum (D := BE07.radius N) hn ?_ ?_ true (by norm_num)
      (fun _ _ ↦ BL04.beta hn he _)
    · intro t ht
      rcases mem_union.mp ht with ha|ha
      · exact ⟨[0,3],BM06.eligible hn (by decide : 3 < 16) ha⟩
      · exact ⟨[0,4],BM06.eligible hn (by decide : 4 < 16) ha⟩
    · intro t ht
      rcases mem_union.mp ht with ha|ha
      · exact BM15.support hn (by decide : 3 < 16) ha
      · exact BM15.support hn (by decide : 4 < 16) ha
  rw [sum_union hd,bag,bag,sum_image (pair_inj (by decide : 3 ≠ 0)),
    sum_image (pair_inj (by decide : 4 ≠ 0)),show (1:ℝ)+2 = 3 by norm_num] at h
  exact h

private theorem restricted (hn : threshold ≤ N) (he : Even N) (hi : i = 3 ∨ i = 4)
    {T : Finset (ℕ × ℕ)} (ht : T ⊆ pairs N i) :
    (∑ z ∈ T, residue N z * BP03.orderedActual N z) ≤
      BE11.base N * bound i + 505/3396 * error N i := by
  refine (sum_le_sum_of_subset_of_nonneg ht (fun _ _ _ =>
    mul_nonneg (le_max_left _ _) (Nat.cast_nonneg _))).trans ?_
  exact (sieve hn he hi).trans (add_le_add (mul_le_mul_of_nonneg_left (estimate hn hi)
    (mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le)) le_rfl)

/-- Preserve the common sieve normalization for combination with a signed ledger. -/
theorem shared (hn : threshold ≤ N) (he : Even N) :
    mass N ≤ 0.002402192351 * BE11.base N + 505/1132 * totalErr N := by
  have h3 : (strip N).filter (fun z => V04.size N z.2 < 0.14275) ⊆ pairs N 3 := by
    intro z hz
    obtain ⟨hs,hu⟩ := mem_filter.mp hz
    obtain ⟨hp,hl,_⟩ := mem_filter.mp hs
    apply Article169.Side75A18.pair hn hp (by decide)
    · norm_num [Range52.edge,Tables.edges,List.getD] at hl ⊢
      exact hl
    · norm_num [Range52.edge,Tables.edges,List.getD] at hu ⊢
      exact hu
  have h4 : (strip N).filter (fun z => ¬ V04.size N z.2 < 0.14275) ⊆ pairs N 4 := by
    intro z hz
    obtain ⟨hs,hl⟩ := mem_filter.mp hz
    obtain ⟨hp,_,hu⟩ := mem_filter.mp hs
    apply Article169.Side75A18.pair hn hp (by decide)
    · norm_num [Range52.edge,Tables.edges,List.getD] at hl ⊢
      exact hl
    · norm_num [Range52.edge,Tables.edges,List.getD] at hu ⊢
      exact hu
  rw [mass,← sum_filter_add_sum_filter_not (strip N) (fun z => V04.size N z.2 < 0.14275)]
  refine (add_le_add (restricted hn he (Or.inl rfl) h3)
    (restricted hn he (Or.inr rfl) h4)).trans ?_
  norm_num [bound]
  linarith only [joint_error hn he]

/-- No distribution hypothesis at the printed threshold. -/
theorem analytic (hn : threshold ≤ N) (he : Even N) :
    mass N ≤ 0.030993933687 * H N + 505/1132 * totalErr N := by
  have hb : BE11.base N ≤ 12.902353 * H N := Integrated56.product hn he
  linarith only [shared hn he,hb,P13.hpos (above hn)]

def tailFrom (N : ℕ) (a : ℝ) :=
  ∑ z ∈ panel N with ¬ V04.size N z.2 < a, residue N z * BP03.orderedActual N z

theorem split (N : ℕ) :
    tailFrom N 0.1345 = mass N + tailFrom N 0.15175 := by
  unfold tailFrom mass strip
  rw [← sum_filter_add_sum_filter_not _ (fun z => V04.size N z.2 < 0.15175),
      filter_filter,filter_filter]
  congr 1
  · refine sum_congr ?_ (fun _ _ => rfl)
    ext z
    simp only [mem_filter,not_lt]
  · refine sum_congr ?_ (fun _ _ => rfl)
    ext z
    simp only [mem_filter,not_lt]
    exact ⟨fun h => ⟨h.1,h.2.2⟩, fun h => ⟨h.1,by linarith only [h.2],h.2⟩⟩

theorem tail_upper (hn : threshold ≤ N) (he : Even N) :
    tailFrom N 0.1345 ≤ 0.030993933687 * H N + 505/1132 * totalErr N +
      tailFrom N 0.15175 := by
  rw [split]
  exact add_le_add (analytic hn he) le_rfl

theorem eventual : ∀ᶠ N : ℕ in atTop, Even N → mass N < 0.030993933687 * H N := by
  filter_upwards [Ux17.bv_l1,eventually_ge_atTop threshold] with N hu hn he
  change totalErr N ≤ H N / 10^149 at hu
  have hb : BE11.base N ≤ 12.902353 * H N := Integrated56.product hn he
  linarith only [shared hn he,hu,hb,P13.hpos (above hn)]

#print axioms shared
#print axioms analytic
#print axioms tail_upper
#print axioms eventual

/-- The lower prefix remains separate so it can be independently repriced. -/
theorem partition (N : ℕ) :
    (∑ z ∈ panel N, residue N z * BP03.orderedActual N z) =
      Side75A18.mass N + mass N + tailFrom N 0.15175 := by
  rw [← sum_filter_add_sum_filter_not (panel N) (fun z => V04.size N z.2 < 0.1345),
    Side75A18.erase_cut, add_assoc, ← split]
  rfl

def remaining (N : ℕ) :=
  R66A12.bill N (R70A04.price N) + Side75A18.mass N + tailFrom N 0.15175 - Panel74.surplus N

theorem debit (hn : threshold ≤ N) (he : Even N) :
    Rank70.debit N ≤ remaining N + 0.002402192351 * BE11.base N -
      0.000946797650831 * H N + (505/1132 + 589/2547) * totalErr N := by
  have hc := Panel74.common hn
  rw [partition] at hc
  unfold remaining
  linarith only [hc,Rank70.debit_le hn,shared hn he,Refund74.analytic hn he]

theorem count (hn : threshold ≤ N) (he : Even N) {b : ℝ} (hb : Band59.index ≤ b) :
    0.593976822932866 * H N + 0.62664536575309 * (H N / Real.log N) -
      (34.7307399 + 505/1132 + 589/2547) * totalErr N - remaining N < (D b N:ℝ) := by
  refine lt_of_lt_of_le ?_ (Nat.cast_le.mpr (Band59.lower_count hn hb))
  have hbase : BE11.base N ≤ 12.902353 * H N := Integrated56.product hn he
  linarith only [Sieve74.rank_floor hn he,debit hn he,hbase,P13.hpos (above hn)]

theorem eventual_count : ∀ᶠ N : ℕ in atTop, Even N →
    0.593976822932866 * H N - remaining N < (D b170 N:ℝ) := by
  filter_upwards [Ux17.bv_l1,eventually_ge_atTop threshold] with N hu hn he
  change totalErr N ≤ H N / 10^149 at hu
  refine lt_of_lt_of_le ?_ (Nat.cast_le.mpr (Band59.lower_count hn
    (by norm_num [Band59.index,b170])))
  have hp := P13.hpos (above hn)
  have hbase : BE11.base N ≤ 12.902353 * H N := Integrated56.product hn he
  linarith only [Sieve74.rank_floor hn he,debit hn he,hbase,hp,hu,
    div_nonneg hp.le (Real.log_natCast_nonneg N)]

theorem obstruction : ∀ᶠ N : ℕ in atTop, Even N →
    (D b170 N:ℝ) ≤ (3439258:ℝ)/10^12 * H N →
      0.593973383674866 * H N < remaining N := by
  filter_upwards [eventual_count] with N hc he hD
  linarith only [hc he,hD]

#print axioms count
#print axioms eventual_count
#print axioms obstruction
end Article169.Next75A18
