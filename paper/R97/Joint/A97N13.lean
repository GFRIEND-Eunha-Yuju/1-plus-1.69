import Narrow96
import A96N13

/-! Two orientations of the lower sieve on a strip of complementary prime
products. Separate the actual prime count from the exceptional products. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 1024
open scoped Classical
namespace Article169.A97N13
open Finset Real Annulus94
open A88N05 (PrimeBand region)
open A86N05 (primitive)
open A94N19 (screened back row live)
open A95N11 (rate net)
open A96N11 (extra adjusted)
open A96N13 (rect hits paid)
open A96N18 (rows box space fleet)
open C86N05 (rem)
open Square94 (part)
open A76N09 (z)
variable {N m : ℕ} {s : Finset ℕ} {t v : ℝ}

def stripe (N : ℕ) := rows N 0.37426 \ rows N 0.18
def stripFleet (N : ℕ) := fleet N 0.37426 \ fleet N 0.18
def primes (N : ℕ) := (stripFleet N).filter Nat.Prime
def exceptions (N : ℕ) := (stripFleet N).filter fun m ↦ ¬m.Prime

def rise (N : ℕ) (S T : Finset ℕ) :=
  ∑ p ∈ S, max 0 (Clip94.choose N T p - row N T (adjusted N) p)
def variation (N : ℕ) (S : Finset ℕ) :=
  max (rise N S (tall N)) (rise N (tall N) S)
def recovery (N : ℕ) (S : Finset ℕ) :=
  (∑ x ∈ rect N S, back N x) + variation N S
def massRate : ℝ := rate + (1/10^21 - 1/10^45)
def value (N : ℕ) (S : Finset ℕ) := CN N / log N * (rect N S).card
def outputs (N : ℕ) (S : Finset ℕ) :=
  ((rect N S).filter fun x ↦ screened N x ∨ (rem N x).Prime).image (rem N)

theorem recovery_nn (N : ℕ) (s : Finset ℕ) : 0 ≤ recovery N s :=
  add_nonneg (sum_nonneg fun _ _ ↦ le_max_left _ _)
    ((sum_nonneg fun _ _ ↦ le_max_left _ _).trans (le_max_left _ _))

theorem rows_mono (N : ℕ) {a b : ℝ} (h : a ≤ b) : rows N a ⊆ rows N b :=
  fun _ hp ↦ mem_filter.mpr ⟨(mem_filter.mp hp).1,(mem_filter.mp hp).2.trans h⟩

theorem stripe_sub (N : ℕ) : stripe N ⊆ small N :=
  sdiff_subset.trans (filter_subset _ _)

theorem stripe_spec {p : ℕ} (hp : p ∈ stripe N) :
    0.18 < z N p ∧ z N p ≤ 0.37426 := by
  obtain ⟨ha,hb⟩ := mem_sdiff.mp hp
  obtain ⟨ha,hu⟩ := mem_filter.mp ha
  exact ⟨lt_of_not_ge fun h ↦ hb (mem_filter.mpr ⟨ha,h⟩),hu⟩

theorem stripe_band (hn : threshold ≤ N) : PrimeBand (stripe N) N := by
  have ha := A96N18.band hn 0.37426
  refine ⟨fun _ hp ↦ ha.point _ (mem_sdiff.mp hp).1,?_⟩
  intro r hr q hq p hp hrp hpq
  have hh := ha.between r (mem_sdiff.mp hr).1 q (mem_sdiff.mp hq).1 p hp hrp hpq
  refine mem_sdiff.mpr ⟨hh,fun h ↦ (stripe_spec hr).1.not_ge (le_trans ?_ (mem_filter.mp h).2)⟩
  exact div_le_div_of_nonneg_right
    (log_le_log (Nat.cast_pos.mpr (ha.point _ (mem_sdiff.mp hr).1).1.pos)
      (Nat.cast_le.mpr hrp)) (log_natCast_nonneg N)

theorem box_sub (hs : s ⊆ small N) : rect N s ⊆ Extent94.box N :=
  filter_subset_filter _ (product_subset_product hs (Subset.refl _))

theorem rect_swap (N : ℕ) (s : Finset ℕ) :
    ((region (tall N) s N).card:ℝ) = (rect N s).card := by
  have h := A94N19.swapped N s (tall N) (fun _ ↦ (1:ℝ)) (fun _ ↦ rfl)
  simpa [rect] using h

theorem live_le (hn : threshold ≤ N) (hs : s ⊆ small N) :
    (∑ x ∈ rect N s, live N x) + (hits N s).card ≤ ((outputs N s).card:ℝ) + 2 := by
  have hi : ((rect N s).filter fun x ↦ rem N x ≤ 1).card ≤ (range 2).card := by
    apply card_le_card_of_injOn (rem N)
    · exact fun x hx ↦ mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hx).2)
    exact (Composite94.residue_injective hn).mono ((filter_subset _ _).trans (box_sub hs))
  rw [card_range] at hi
  have hc := Nat.cast_le (α:=ℝ) |>.mpr hi
  rw [Nat.cast_ofNat] at hc
  have hl : (∑ x ∈ rect N s, live N x) + (∑ x ∈ rect N s, if screened N x then (1:ℝ) else 0) ≤
      (∑ x ∈ rect N s, if screened N x ∨ (rem N x).Prime then (1:ℝ) else 0) +
        ∑ x ∈ rect N s, if rem N x ≤ 1 then (1:ℝ) else 0 := by
    rw [← sum_add_distrib,← sum_add_distrib]
    refine sum_le_sum fun x _ ↦ ?_
    unfold live
    by_cases hh : screened N x
    · simp [hh,hh.2.1,not_le.mpr hh.1]
    simp only [hh,false_or,ite_false,add_zero]
    by_cases hp : (rem N x).Prime
    · simp only [hp,true_or,ite_true]
      exact le_add_of_nonneg_right (by split <;> norm_num)
    simp [hp]
  rw [sum_boole,sum_boole,sum_boole] at hl
  have hj := (Composite94.residue_injective hn).mono
    (show (rect N s).filter (fun x ↦ screened N x ∨ (rem N x).Prime) ⊆ Extent94.box N from
      (filter_subset _ _).trans (box_sub hs))
  rw [outputs,card_image_of_injOn hj]
  unfold hits
  linarith only [hc,hl]

theorem applied (hn : threshold ≤ N) (he : Even N) (hs : s ⊆ small N)
    (hb : PrimeBand s N) :
    massRate * value N s + recovery N s ≤
      ((outputs N s).card:ℝ) + 2 + H N / 10^98 := by
  have h := A96N11.block_bound hn he (hs.trans (filter_subset _ _))
    ((Cover94.tall_sub hn).trans (outer_sub hn)) hb (A88N05.band_above hn (by norm_num))
  have eq : A96N11.score N (s,tall N) =
      extra N * (rect N s).card + variation N s := by
    change max (A96N11.offer N s (tall N)) (A96N11.offer N (tall N) s) = _
    rw [A96N11.offer_eq,A96N11.offer_eq,rect_swap,variation,add_max]
    rfl
  rw [eq] at h
  change (∑ x ∈ rect N s, net N x) + _ ≤ (∑ x ∈ rect N s, live N x) + _ at h
  unfold net at h
  rw [sum_sub_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,sum_boole] at h
  unfold recovery massRate value
  have hv := live_le hn hs
  unfold hits at hv
  linarith only [h,hv,mul_le_mul_of_nonneg_right (A96N11.extra_floor hn he)
    (Nat.cast_nonneg (α:=ℝ) (rect N s).card)]

#print axioms applied

theorem output_eq (hn : threshold ≤ N) :
    outputs N (stripe N) = space N 0.37426 \ space N 0.18 := by
  have hsub : rect N (stripe N) ⊆ box N 0.37426 :=
    filter_subset_filter _ (product_subset_product sdiff_subset (Subset.refl _))
  ext m
  constructor
  · intro h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    obtain ⟨hr,hw⟩ := mem_filter.mp hx
    have high := hsub hr
    refine mem_sdiff.mpr ⟨mem_image.mpr ⟨x,mem_filter.mpr ⟨high,hw⟩,rfl⟩,fun hm ↦ ?_⟩
    obtain ⟨y,hy,e⟩ := mem_image.mp hm
    have lo := (mem_filter.mp hy).1
    have he := Composite94.residue_injective hn (A96N18.box_sub _ _ lo)
      (A96N18.box_sub _ _ high) e
    subst y
    exact (mem_sdiff.mp (mem_product.mp (mem_filter.mp hr).1).1).2
      (mem_product.mp (mem_filter.mp lo).1).1
  intro hm
  obtain ⟨hh,hl⟩ := mem_sdiff.mp hm
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hh
  obtain ⟨ha,hb⟩ := mem_filter.mp hx
  obtain ⟨ha,he⟩ := mem_filter.mp ha
  obtain ⟨hr,hq⟩ := mem_product.mp ha
  have ho : x.1 ∉ rows N 0.18 := fun h ↦ hl (mem_image.mpr
    ⟨x,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨h,hq⟩,he⟩,hb⟩,rfl⟩)
  exact mem_image.mpr ⟨x,mem_filter.mpr ⟨mem_filter.mpr
    ⟨mem_product.mpr ⟨mem_sdiff.mpr ⟨hr,ho⟩,hq⟩,he⟩,hb⟩,rfl⟩

theorem membership (hn : threshold ≤ N) :
    m ∈ stripFleet N ↔ m ∈ Pair95.good N ∧ m ∈ outputs N (stripe N) ∧
      m ∉ Refined95.short N ∪ B95N17.bad N := by
  rw [output_eq hn]
  simp only [stripFleet,fleet,mem_sdiff,mem_inter]
  tauto

theorem exceptions_sub (hn : threshold ≤ N) :
    exceptions N ⊆ (hits N (stripe N)).image (rem N) := by
  intro m hm
  obtain ⟨hm,hp⟩ := mem_filter.mp hm
  obtain ⟨_,ho,_⟩ := (membership hn).mp hm
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ho
  obtain ⟨ha,hb⟩ := mem_filter.mp hx
  exact mem_image.mpr ⟨x,mem_filter.mpr ⟨ha,hb.resolve_right hp⟩,rfl⟩

theorem cover (hn : threshold ≤ N) :
    outputs N (stripe N) ⊆ (hits N (stripe N)).image (rem N) ∪ primes N ∪
      (Refined95.short N ∪ B95N17.bad N) ∪ (Distinct94.outputs N \ Distinct94.accepted N) := by
  intro m hm
  have ho := A96N18.space_sub N 0.37426 (mem_sdiff.mp ((output_eq hn) ▸ hm :
    m ∈ space N 0.37426 \ space N 0.18)).1
  by_cases ha : m ∈ Distinct94.accepted N
  · apply mem_union_left
    by_cases hb : m ∈ Refined95.short N ∪ B95N17.bad N
    · exact mem_union_right _ hb
    apply mem_union_left
    by_cases hp : m.Prime
    · have hg : m ∈ Pair95.good N :=
        mem_filter.mpr ⟨mem_filter.mpr ⟨ha,hp.squarefree⟩,Or.inl hp⟩
      exact mem_union_right _ (mem_filter.mpr ⟨(membership hn).mpr ⟨hg,hm,hb⟩,hp⟩)
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hm
    obtain ⟨hu,hv⟩ := mem_filter.mp hx
    exact mem_union_left _ (mem_image.mpr ⟨x,mem_filter.mpr ⟨hu,hv.resolve_right hp⟩,rfl⟩)
  exact mem_union_right _ (mem_sdiff.mpr ⟨ho,ha⟩)

theorem coverage (hn : threshold ≤ N) :
    ((outputs N (stripe N)).card:ℝ) ≤ (hits N (stripe N)).card +
      (primes N).card + 3 * (H N / 10^150) := by
  have h := (card_le_card (cover hn)).trans (card_union_le _ _)
  have hu := h.trans (Nat.add_le_add_right ((card_union_le _ _).trans (Nat.add_le_add
    ((card_union_le _ _).trans (Nat.add_le_add_right card_image_le _)) (card_union_le _ _))) _)
  have hc := Nat.cast_le (α:=ℝ) |>.mpr hu
  push_cast at hc
  linarith only [hc,Refined95.negligible hn,B95N17.bad_tiny hn,Distinct94.tail hn]

theorem endpoints :
    1.09545370612256634514 ≤ primitive 0.37426 - primitive (1/6) ∧
    primitive 0.37426 - primitive (1/6) ≤ 1.09545370612256634515 := by
  have h := Real.sum_range_sub_log_div_le
    (x:=((5*0.37426)-2*(1-0.37426))/(5*0.37426+2*(1-0.37426))) (by norm_num) 17
  have hh := Real.sum_range_sub_log_div_le (x:=(1:ℝ)/3) (by norm_num) 25
  rw [A96N11.log_eq (by norm_num) (by norm_num)]
  norm_num [sum_range_succ] at h hh ⊢
  constructor <;> linarith only [(abs_le.mp h).1,(abs_le.mp h).2,
    (abs_le.mp hh).1,(abs_le.mp hh).2]

theorem low_end :
    0.09309042306601195352 ≤ primitive 0.18 - primitive (1/6) ∧
    primitive 0.18 - primitive (1/6) ≤ 0.09309042306601195353 := by
  have h := Real.sum_range_sub_log_div_le (x:=(2:ℝ)/43) (by norm_num) 9
  rw [A96N11.log_eq (by norm_num) (by norm_num),← log_mul (by norm_num) (by norm_num)]
  norm_num [sum_range_succ] at h ⊢
  constructor <;> linarith only [(abs_le.mp h).1,(abs_le.mp h).2]

theorem vol_upper (hn : threshold ≤ N) :
    ((rect N (stripe N)).card:ℝ) ≤
      (1.00236328305655439164 + 1/10^33) * ((N:ℝ)/log N) := by
  refine A96N13.volume hn (stripe_sub N) (l:=0.18) (u:=0.37426)
    (by norm_num) (by norm_num) (by norm_num)
    (fun _ h ↦ (stripe_spec h).1) (fun _ h ↦ (stripe_spec h).2) (by norm_num) ?_
  linarith only [endpoints.2,low_end.1]

theorem vol_lower (hn : threshold ≤ N) :
    1.00236328305655439160 * H N < value N (stripe N) := by
  have hl := B95N13.volume hn (by norm_num) (by norm_num) (by norm_num) low_end.2
  have hu := A96N18.scale hn (t:=0.37426) (w:=1.095453706122566345139)
    (by norm_num) (by norm_num) (by linarith only [endpoints.1]) (by norm_num)
  have hc : 0 < CN N := by linarith only [Sector.cn N]
  have hL := A95N10.logpos hn
  have hv := mul_le_mul_of_nonneg_left hl (show 0 ≤ CN N/log N by positivity)
  rw [show CN N / log N * ((0.09309042306601195353 + 1/10^33) * ((N:ℝ)/log N)) =
      (0.09309042306601195353 + 1/10^33) * H N by unfold H; ring] at hv
  have eq : value N (stripe N) + CN N / log N * (B95N13.box N 0.18).card =
      CN N / log N * (box N 0.37426).card := by
    unfold value
    rw [← mul_add]
    apply congrArg
    change ((rect N (stripe N)).card:ℝ) + (rect N (rows N 0.18)).card =
      (rect N (rows N 0.37426)).card
    rw [A96N13.area,A96N13.area,A96N13.area]
    exact sum_sdiff (rows_mono N (by norm_num : (0.18:ℝ) ≤ 0.37426))
  linarith only [hu,hv,eq,P13.hpos (above hn)]

#print axioms vol_lower
#print axioms coverage

theorem prime_lower (hn : threshold ≤ N) (he : Even N) :
    5.55828226837968860573 * H N + recovery N (stripe N) -
      (hits N (stripe N)).card < ((primes N).card:ℝ) := by
  have h := applied hn he (stripe_sub _) (stripe_band hn)
  have hv := mul_lt_mul_of_pos_left (vol_lower hn) (show 0 < massRate by norm_num [massRate,rate])
  unfold massRate rate at h hv
  linarith only [h,hv,coverage hn,A92N20.four_small hn,P13.hpos (above hn)]

theorem prime_sub (hn : threshold ≤ N) : primes N ⊆ A93N10.fitsRows N := by
  intro m hm
  obtain ⟨hm,hp⟩ := mem_filter.mp hm
  obtain ⟨hg,_,_⟩ := (membership hn).mp hm
  obtain ⟨hl,hb⟩ := Refined95.data hn hg
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr hl,hp⟩,Or.inr hb⟩

/-- The row total is the larger of two scores. Write it in terms of the
absolute difference to expose cancellation lost by adding whole columns. -/
def balance (N : ℕ) :=
  ∑ p ∈ stripe N, |row N (tall N) (adjusted N) p - Clip94.choose N (tall N) p|

theorem row_identity (N : ℕ) :
    (∑ x ∈ rect N (stripe N), adjusted N x) + Clip94.kept N (stripe N) (tall N) +
      balance N = 2 * ((∑ x ∈ rect N (stripe N), net N x) +
        A96N11.offer N (stripe N) (tall N)) := by
  unfold rect balance Clip94.kept A96N11.offer
  rw [← A94N19.rows,← A94N19.rows,← sum_add_distrib,← sum_add_distrib,
    ← sum_add_distrib,mul_sum]
  refine sum_congr rfl fun p _ ↦ ?_
  unfold A96N11.bid
  rcases le_total (row N (tall N) (adjusted N) p) (Clip94.choose N (tall N) p) with h|h
  · rw [max_eq_right h,abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  rw [max_eq_left h,abs_of_nonneg (sub_nonneg.mpr h)]
  ring

theorem prime_variation (hn : threshold ≤ N) (he : Even N) :
    (∑ x ∈ rect N (stripe N), adjusted N x) + Clip94.kept N (stripe N) (tall N) +
      balance N ≤ 2 * ((primes N).card:ℝ) + H N / 10^96 := by
  have h := A96N11.offer_bound hn he ((stripe_sub N).trans (filter_subset _ _))
    ((Cover94.tall_sub hn).trans (outer_sub hn)) (A88N05.band_above hn (by norm_num))
  have hl := live_le hn (stripe_sub N)
  have ho := coverage hn
  rw [row_identity]
  unfold rect at hl ⊢
  linarith only [h,hl,ho,A92N20.four_small hn,P13.hpos (above hn)]

theorem exc_le (hn : threshold ≤ N) :
    ((exceptions N).card:ℝ) ≤ (hits N (stripe N)).card :=
  Nat.cast_le.mpr ((card_le_card (exceptions_sub hn)).trans card_image_le)

theorem screen_upper (hn : threshold ≤ N) (he : Even N) :
    ((hits N (stripe N)).card:ℝ) < 8.01890626445243515 * H N := by
  have hL := A95N10.logpos hn
  have hm := A90N09.Joint.mass_bound hn he
  have hcn : 0 < CN N := by linarith only [Sector.cn N]
  have hp := div_pos hcn hL
  have hb : A90N09.Joint.mass N + epsilon N ≤ 8.000000000000000016 * (CN N / log N) := by
    unfold epsilon
    rw [mul_div_assoc] at hm ⊢
    linarith only [hm,hp]
  have hf := (mul_le_mul_of_nonneg_right hb
    (Nat.cast_nonneg (α:=ℝ) (rect N (stripe N)).card)).trans
      (mul_le_mul_of_nonneg_left (vol_upper hn) (by positivity))
  rw [show 8.000000000000000016 * (CN N / log N) *
    ((1.00236328305655439164 + 1/10^33) * ((N:ℝ)/log N)) =
    8.000000000000000016 * (1.00236328305655439164 + 1/10^33) * H N by unfold H; ring] at hf
  have ha := (abs_le.mp (upper_approx (S:=stripe N) (T:=tall N) hn he
    ((stripe_sub N).trans (filter_subset _ _))
    ((Cover94.tall_sub hn).trans (outer_sub hn)) (A88N05.band_above hn (by norm_num)))).2
  have hh : ((hits N (stripe N)).card:ℝ) ≤ ∑ x ∈ rect N (stripe N), pay N true x := by
    unfold hits
    rw [← sum_boole]
    refine sum_le_sum fun x hx ↦ le_trans ?_ (test_bounds hn hx).2
    by_cases hs : screened N x
    · rw [ite_eq_left hs]
      exact le_of_eq (by symm; simp [B90N03.test,GoldbachBelowTwo.Lower170.siftInd]; exact hs.2.2)
    rw [ite_eq_right hs]
    exact B90N03.test_nn N x
  refine hh.trans_lt ?_
  unfold rect at hf ⊢
  linarith only [hf,ha,P13.hpos (above hn)]

theorem upper (hn : threshold ≤ N) (he : Even N) :
    ((exceptions N).card:ℝ) < 8.01890626445243515 * H N :=
  (exc_le hn).trans_lt (screen_upper hn he)

theorem reserve_ge (hn : threshold ≤ N) (he : Even N) :
    paid N (stripe N) + paid N (rows N 0.18) ≤ A96N13.reserve N := by
  have hs := rows_mono N (by norm_num : (0.18:ℝ) ≤ 0.37426)
  have hb : (∑ x ∈ rect N (stripe N), back N x) + ∑ x ∈ rect N (rows N 0.18), back N x =
      ∑ x ∈ rect N (rows N 0.37426), back N x := by
    unfold rect
    rw [← A94N19.rows,← A94N19.rows,← A94N19.rows]
    exact sum_sdiff hs
  have hr : A95N11.rebate N (stripe N) (tall N) + A95N11.rebate N (rows N 0.18) (tall N) =
      A95N11.rebate N (rows N 0.37426) (tall N) := sum_sdiff hs
  have hm : paid N (rows N 0.37426) ≤ A96N13.reserve N :=
    A96N13.paid_le hn he (by norm_num [Refined95.cut])
  unfold paid at hm ⊢
  linarith only [hm,hb,hr]

theorem net_upper (hn : threshold ≤ N) (he : Even N) :
    ((exceptions N).card:ℝ) + Clip94.kept N (stripe N) (tall N) + paid N (rows N 0.18) <
      5.55828226837968860596 * H N + A96N13.reserve N := by
  have h := A96N13.charge hn (vol_upper hn)
  unfold rate at h
  linarith only [h,reserve_ge hn he,exc_le hn,P13.hpos (above hn)]

#print axioms prime_lower
#print axioms prime_variation
#print axioms upper
#print axioms net_upper

/-! Use the exact same fleet, now with the larger finite lower mass and the
unspent higher-factor and row corrections. -/
def gain (N : ℕ) (t : ℝ) :=
  recovery N (rows N t) + B95N20.credit N + Risk96.premium N +
    (A96N18.many N \ space N t).card

theorem gain_nn (hn : threshold ≤ N) (he : Even N) (t : ℝ) : 0 ≤ gain N t :=
  add_nonneg (add_nonneg (add_nonneg (recovery_nn _ _) (B95N20.credit_nn hn he))
    (Risk96.premium_nn hn)) (Nat.cast_nonneg _)

theorem collected (hn : threshold ≤ N) (he : Even N) (t : ℝ) :
    massRate * (CN N / log N * (box N t).card) + gain N t <
      ((fleet N t).card:ℝ) + 6.07456157100827118399380434691 * H N := by
  have hl := Nat.cast_le (α:=ℝ) |>.mpr (A96N18.ledger N t)
  have hc := congrArg (Nat.cast (R:=ℝ)) (card_sdiff_add_card_eq_card
    (show part N 2 ⊆ Square94.rest N from filter_subset _ _))
  change (↑((A96N18.many N).card + (part N 2).card):ℝ) = _ at hc
  push_cast at hl hc
  have hs : massRate * (CN N / log N * (box N t).card) + recovery N (rows N t) ≤
      ((space N t).card:ℝ) + 2 + H N / 10^98 :=
    applied hn he (filter_subset _ _) (A96N18.band hn t)
  unfold gain
  linarith only [hl,hc,hs,Risk96.high hn he,Refined95.negligible hn,
    B95N17.bad_tiny hn,Square94.tiny hn,Distinct94.tail hn,A92N20.four_small hn,P13.hpos (above hn)]

theorem narrow (hn : threshold ≤ N) (he : Even N) (ha : 1/6 ≤ t) (hb : t ≤ 0.41175)
    (hv : v + 1/10^28 ≤ primitive t - primitive (1/6)) (hu : v ≤ 2) :
    (massRate*v - 6.07456157100827118399380434691) * H N + gain N t <
      ((fleet N t).card:ℝ) := by
  have h := mul_lt_mul_of_pos_left (A96N18.scale hn ha hb hv hu)
    (by norm_num [massRate,rate] : 0 < massRate)
  linarith only [h,collected hn he t]

def cut : ℝ := 0.37426337136491382899760
def vol : ℝ := 1.09546810198359556580106515

theorem area : vol + 1/10^28 ≤ primitive cut - primitive (1/6) := by
  have h := Real.sum_range_le_log_div
    (x:=((5*cut)-2*(1-cut))/(5*cut+2*(1-cut))) (by norm_num [cut]) (by norm_num [cut]) 21
  have hh := Real.sum_range_le_log_div (x:=(1:ℝ)/3) (by norm_num) (by norm_num) 30
  rw [A96N11.log_eq (by norm_num [cut]) (by norm_num [cut])]
  norm_num [vol,cut,sum_range_succ] at h hh ⊢
  linarith only [h,hh]

theorem improves : cut < Narrow96.paperCut := by norm_num [cut,Narrow96.paperCut]

theorem count (hn : threshold ≤ N) (he : Even N) :
    0.00000343925800000000005637 * H N + gain N cut < ((fleet N cut).card:ℝ) := by
  have h := narrow hn he (by norm_num [cut]) (by norm_num [cut]) area (by norm_num [vol])
  unfold massRate rate vol at h
  linarith only [h,P13.hpos (above hn)]

theorem margin (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N + 5.637e-23 * H N + gain N cut +
      (A96N18.primesOut N cut).card + (A93N10.hits N).card + (A95N18.supplement N).card <
        (D b170 N:ℝ) + (A96N18.risk N cut).card := by
  have h := Nat.cast_le (α:=ℝ) |>.mpr (A96N18.direct hn (by norm_num [cut] : cut ≤ 0.41175))
  push_cast at h
  linarith only [h,count hn he]

theorem explicit (N : ℕ) (he : Even N) (hn : GoldbachBelowTwo.E 7 14000 ≤ N) :
    ∃ T : Finset ℕ, (3439258:ℝ)/10^12 * GoldbachBelowTwo.H N < (T.card:ℝ) ∧
      ∀ m ∈ T, m < N ∧ ∃ r q : ℕ, r.Prime ∧ q.Prime ∧ r < q ∧ N-m = r*q ∧
        (r:ℝ) ≤ (q:ℝ)^(0.59811645065639076275505:ℝ) ∧
        (m.Prime ∨ ∃ a c : ℕ, a.Prime ∧ c.Prime ∧ a < c ∧ m = a*c ∧
          [a,c,r,q].Nodup ∧ (N:ℝ)^(0.16666666666666666666:ℝ) ≤ (a:ℝ)) := by
  rw [← Nero.e] at hn
  rw [← Nero.h]
  refine ⟨fleet N cut,?_,fun _ hm ↦ Narrow96.shape hn (by norm_num [cut]) (by norm_num)
    (by norm_num [cut]) hm⟩
  linarith only [count hn he,gain_nn hn he cut,P13.hpos (above hn)]

#print axioms count
#print axioms margin
#print axioms explicit

/-- Count only higher multiplicities actually represented in the strip. -/
def higher (N : ℕ) := A96N18.many N ∩ outputs N (stripe N)
def quads (N : ℕ) := A96N18.risk N 0.37426 \ A96N18.risk N 0.18

theorem risk_count (hn : threshold ≤ N) : (quads N).card = (exceptions N).card := by
  have hmono : A96N18.risk N 0.18 ⊆ A96N18.risk N 0.37426 := by
    intro x hx
    obtain ⟨h,hl,hu⟩ := mem_filter.mp hx
    have hN : (1:ℝ) ≤ N := by exact_mod_cast (show 1 < N from above hn).le
    exact mem_filter.mpr ⟨h,hl.trans (rpow_le_rpow_of_exponent_le hN (by norm_num)),hu⟩
  have fle : fleet N 0.18 ⊆ fleet N 0.37426 := by
    have hs : space N 0.18 ⊆ space N 0.37426 := by
      have hb : box N 0.18 ⊆ box N 0.37426 := filter_subset_filter _ (product_subset_product
        (rows_mono N (by norm_num : (0.18:ℝ) ≤ 0.37426)) (Subset.refl _))
      intro m hm
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hm
      obtain ⟨h,h'⟩ := mem_filter.mp hx
      exact mem_image.mpr ⟨x,mem_filter.mpr ⟨hb h,h'⟩,rfl⟩
    exact sdiff_subset_sdiff (inter_subset_inter (Subset.refl _) hs) (Subset.refl _)
  have hn' (t : ℝ) (ht : t ≤ 0.41175) : (A96N18.risk N t).card =
      ((fleet N t).filter fun m ↦ ¬ m.Prime).card := by
    have h := A96N18.exact_count hn ht
    have h' : ((fleet N t).filter Nat.Prime).card +
        ((fleet N t).filter fun m ↦ ¬ m.Prime).card = (fleet N t).card :=
      card_filter_add_card_filter_not Nat.Prime
    omega
  have hsub := filter_subset_filter (fun m : ℕ ↦ ¬m.Prime) fle
  have eq : exceptions N = ((fleet N 0.37426).filter fun m ↦ ¬m.Prime) \
      ((fleet N 0.18).filter fun m ↦ ¬m.Prime) := by
    ext m
    simp only [exceptions,stripFleet,mem_filter,mem_sdiff]
    tauto
  rw [quads,eq,card_sdiff_of_subset hmono,card_sdiff_of_subset hsub,
    hn' _ (by norm_num),hn' _ (by norm_num)]

theorem localized (hn : threshold ≤ N) :
    ((quads N).card:ℝ) + (higher N).card ≤ (hits N (stripe N)).card := by
  have hh : higher N ⊆ (hits N (stripe N)).image (rem N) := by
    intro m hm
    obtain ⟨ha,hb⟩ := mem_inter.mp hm
    have hp := (mem_filter.mp (mem_filter.mp (mem_sdiff.mp ha).1).1).2
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hb
    obtain ⟨hx,h⟩ := mem_filter.mp hx
    exact mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,h.resolve_right hp⟩,rfl⟩
  have hd : Disjoint (exceptions N) (higher N) := by
    refine disjoint_left.mpr fun m hm h ↦ ?_
    obtain ⟨hm,hp⟩ := mem_filter.mp hm
    have hk := (mem_filter.mp ((membership hn).mp hm).1).2
    obtain ⟨hr,hnot⟩ := mem_sdiff.mp (mem_inter.mp h).1
    exact hnot (mem_filter.mpr ⟨hr,Or.resolve_left hk hp⟩)
  have h := (card_le_card (union_subset (exceptions_sub hn) hh)).trans card_image_le
  rw [card_union_of_disjoint hd] at h
  rw [risk_count hn]
  exact_mod_cast h

theorem joint_upper (hn : threshold ≤ N) (he : Even N) :
    ((quads N).card:ℝ) + (higher N).card < 8.01890626445243515 * H N ∧
    ((quads N).card:ℝ) + (higher N).card + Clip94.kept N (stripe N) (tall N) +
      paid N (rows N 0.18) < 5.55828226837968860596 * H N + A96N13.reserve N := by
  have h := A96N13.charge hn (vol_upper hn)
  unfold rate at h
  refine ⟨(localized hn).trans_lt (screen_upper hn he),?_⟩
  linarith only [h,reserve_ge hn he,localized hn,P13.hpos (above hn)]

theorem split_bound (hn : threshold ≤ N) :
    ((outputs N (stripe N)).card:ℝ) ≤ (stripFleet N).card + (higher N).card + 4*(H N/10^150) := by
  have hs : outputs N (stripe N) ⊆ (stripFleet N ∪ higher N) ∪
      (Refined95.short N ∪ B95N17.bad N) ∪
        (Square94.repeated N ∪ (Distinct94.outputs N \ Distinct94.accepted N)) := by
    intro m hm
    have ho := A96N18.space_sub N 0.37426 (mem_sdiff.mp ((output_eq hn) ▸ hm :
      m ∈ space N 0.37426 \ space N 0.18)).1
    by_cases ha : m ∈ Distinct94.accepted N
    · by_cases hf : Squarefree m
      · apply mem_union_left
        by_cases hu : m ∈ Refined95.short N ∪ B95N17.bad N
        · exact mem_union_right _ hu
        apply mem_union_left
        by_cases hk : Pair95.keep m
        · exact mem_union_left _ ((membership hn).mpr
            ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨ha,hf⟩,hk⟩,hm,hu⟩)
        exact mem_union_right _ (mem_inter.mpr ⟨mem_sdiff.mpr ⟨mem_filter.mpr
          ⟨mem_filter.mpr ⟨ha,fun hp ↦ hk (Or.inl hp)⟩,hf⟩,
            fun h ↦ hk (Or.inr (mem_filter.mp h).2)⟩,hm⟩)
      exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨ha,hf⟩))
    exact mem_union_right _ (mem_union_right _ (mem_sdiff.mpr ⟨ho,ha⟩))
  have h := ((card_le_card hs).trans (card_union_le _ _)).trans
    (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add (card_union_le _ _)
      (card_union_le _ _))) (card_union_le _ _))
  have hc := Nat.cast_le (α:=ℝ) |>.mpr h
  push_cast at hc
  linarith only [hc,Refined95.negligible hn,B95N17.bad_tiny hn,Square94.tiny hn,Distinct94.tail hn]

theorem prime_sieve (hn : threshold ≤ N) (he : Even N) :
    5.55828226837968860573 * H N + recovery N (stripe N) -
      ((quads N).card + (higher N).card : ℝ) < ((primes N).card:ℝ) := by
  have h := applied hn he (stripe_sub _) (stripe_band hn)
  have hv := mul_lt_mul_of_pos_left (vol_lower hn) (show 0 < massRate by norm_num [massRate,rate])
  have hs : (primes N).card + (exceptions N).card = (stripFleet N).card :=
    card_filter_add_card_filter_not Nat.Prime
  have hc := congrArg (Nat.cast (R:=ℝ)) hs
  rw [Nat.cast_add] at hc
  rw [risk_count hn]
  unfold massRate rate at h hv
  linarith only [h,hv,split_bound hn,hc,A92N20.four_small hn,P13.hpos (above hn)]

#print axioms joint_upper
#print axioms prime_sieve

/-- Prime rows outside the strip and two independent prime contributions.
No row rebate from the strip is added a second time. -/
def outside (N : ℕ) : ℝ :=
  ((A95N18.primeRows N \ primes N).card:ℝ) + (A93N10.hits N).card +
    (A95N18.supplement N).card

theorem prime_book (hn : threshold ≤ N) :
    ((primes N).card:ℝ) + outside N ≤ D b170 N := by
  have hs : primes N ⊆ A95N18.primeRows N := by
    intro m hm
    obtain ⟨hm,hp⟩ := mem_filter.mp hm
    exact mem_filter.mpr ⟨(mem_filter.mp ((membership hn).mp hm).1).1,hp⟩
  have he : (Square94.simple N).filter (fun m ↦ ¬m.Prime) = Square94.rest N := by
    ext m
    simp only [Square94.rest,Square94.simple,Distinct94.composites,mem_filter]
    tauto
  have hr : (A95N18.primeRows N).card + (Square94.rest N).card = (Square94.simple N).card := by
    rw [← he]
    exact card_filter_add_card_filter_not _
  have h := A95N18.exact_split hn
  have ht := card_sdiff_add_card_eq_card hs
  unfold outside
  exact_mod_cast (show (primes N).card + ((A95N18.primeRows N \ primes N).card +
    (A93N10.hits N).card + (A95N18.supplement N).card) ≤ D b170 N by omega)

theorem band_margin (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N + 5.55827882912168860573 * H N +
      recovery N (stripe N) + outside N <
        (D b170 N:ℝ) + (quads N).card + (higher N).card := by
  linarith only [prime_sieve hn he,prime_book hn]

theorem variation_margin (hn : threshold ≤ N) (he : Even N) :
    (∑ x ∈ rect N (stripe N), adjusted N x) + Clip94.kept N (stripe N) (tall N) +
      balance N + 2 * outside N ≤ 2 * (D b170 N:ℝ) + H N / 10^96 := by
  linarith only [prime_variation hn he,prime_book hn]

#print axioms risk_count
#print axioms band_margin
#print axioms variation_margin

end Article169.A97N13
