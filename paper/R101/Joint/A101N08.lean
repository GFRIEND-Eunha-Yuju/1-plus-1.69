import A100N08
import A100N17
import Box100

/-! Parent-row AP variation and the charge for selecting unscreened partners. -/
noncomputable section
set_option autoImplicit false
set_option exponentiation.threshold 512
set_option maxRecDepth 65536
set_option maxHeartbeats 6500000
open scoped Classical
namespace Article169.A101N08
open Real Finset
open Annulus94 (small tall support)
open A88N05 (region PrimeBand)
open A94N19 (back screened)
open A95N11 (rate)
open A96N11 (cell)
open A96N13 (hits rect)
open A97N11 (cuts award)
open A99N08 (survivors demand)
open A100N08 (free gap)
open Centered100 (kept debit score)
open Variation100 (drift)
open C86N05 (rem)
variable {N r : ℕ} {S : Finset ℕ}

def vol (N : ℕ) (S : Finset ℕ) := CN N / log N * (rect N S).card
def price (N : ℕ) := rate * (CN N / log N)
def charge (N r : ℕ) := (1 - price N) * (hits N {r}).card
def room (N r : ℕ) :=
  gap N (free N r) - award N (free N r) - |drift N (tall N) r| - 2

theorem valid (hn : threshold ≤ N) (hr : r ∈ small N) : free N r ∈ cuts N := by
  refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_powerset.mpr
    (singleton_subset_iff.mpr hr),mem_powerset.mpr (filter_subset _ _)⟩,Or.inl ?_⟩
  change PrimeBand {r} N
  constructor
  · intro t ht
    rw [mem_singleton.mp ht]
    exact (A95N11.small_band hn).point r hr
  intro a ha b hb p _ h1 h2
  rw [mem_singleton.mp ha] at h1
  rw [mem_singleton.mp hb] at h2
  exact mem_singleton.mpr (le_antisymm h2 h1)

theorem partition (N r : ℕ) :
    ((cell N (free N r)).card:ℝ) + (hits N {r}).card = (rect N {r}).card := by
  rw [A100N08.free_cell,add_comm,← Nat.cast_add]
  exact congrArg (Nat.cast (R:=ℝ)) (card_filter_add_card_filter_not (screened N))

theorem raw (N r : ℕ) :
    room N r = price N * (cell N (free N r)).card +
      (∑ x ∈ cell N (free N r), back N x) - |drift N (tall N) r| - 2 := by
  rw [room,gap,A100N08.empty_survivors,card_empty,Nat.cast_zero,sub_zero,demand,
    add_sub_cancel_right,price]

theorem screen_cap (hn : threshold ≤ N) (he : Even N) (hs : S ⊆ small N) :
    ((hits N S).card:ℝ) ≤ 8.000000000000000016 * vol N S + H N / 10^241 := by
  have ha := (abs_le.mp (Annulus94.upper_approx hn he (hs.trans (Box100.hs N))
    (Box100.ht hn) (Box100.hb hn))).2
  have hh : ((hits N S).card:ℝ) ≤ ∑ x ∈ rect N S, Annulus94.pay N true x := by
    unfold hits
    rw [← sum_boole]
    refine sum_le_sum fun x hx ↦ le_trans ?_ (Annulus94.test_bounds hn hx).2
    by_cases h : screened N x
    · rw [ite_eq_left h]
      exact le_of_eq (by symm; simp [B90N03.test,GoldbachBelowTwo.Lower170.siftInd]; exact h.2.2)
    rw [ite_eq_right h]
    exact B90N03.test_nn N x
  have hm := A90N09.Joint.mass_bound hn he
  have hc : 0 < CN N := by linarith only [Sector.cn N]
  have hp := div_pos hc (A95N10.logpos hn)
  have hb : A90N09.Joint.mass N + Annulus94.epsilon N ≤
      8.000000000000000016 * (CN N / log N) := by
    unfold Annulus94.epsilon
    rw [mul_div_assoc] at hm ⊢
    linarith only [hm,hp]
  have h := mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg (α:=ℝ) (rect N S).card)
  unfold vol
  unfold rect at hh h ⊢
  linarith only [hh,h,ha]

lemma row_card (N : ℕ) (S : Finset ℕ) :
    (∑ r ∈ S, ((rect N {r}).card:ℝ)) = ((rect N S).card:ℝ) := by
  simpa [rect] using Variation100.fibers N S (tall N) (fun _ ↦ (1:ℝ))

lemma volume_add (N : ℕ) (S : Finset ℕ) :
    ∑ r ∈ S, vol N {r} = vol N S := by
  unfold vol
  rw [← mul_sum,row_card]

lemma sparse (hn : threshold ≤ N) (hs : S ⊆ small N) : (S.card:ℝ) ≤ H N / 10^300 := by
  have hp : 0 < (N:ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt (above hn))
  have h : S ⊆ Ioc 0 ⌊(N:ℝ)^(0.41175:ℝ)⌋₊ := by
    intro p h
    obtain ⟨hpr,_,hu⟩ := Wide94.facts hn (hs h)
    refine mem_Ioc.mpr ⟨hpr.pos,Nat.le_floor ?_⟩
    rw [← log_le_log_iff (Nat.cast_pos.mpr hpr.pos) (rpow_pos_of_pos hp _),log_rpow hp]
    exact (div_le_iff₀ (A95N10.logpos hn)).mp hu
  have hu := card_le_card h
  rw [Nat.card_Ioc,Nat.sub_zero] at hu
  exact ((Nat.cast_le.mpr hu).trans (Nat.floor_le (by positivity))).trans
    (A100N17.power_cap hn (by norm_num))

/-- Any set of rows pays the absolute parent AP drift just once in aggregate. -/
theorem room_sum (hn : threshold ≤ N) (he : Even N) (hs : S ⊆ small N) :
    2.106 * vol N S - 3 * (H N / 10^241) ≤ ∑ r ∈ S, room N r := by
  have h := Variation100.total hn he (hs.trans (Box100.hs N)) (Box100.ht hn) (Box100.hb hn)
  have hr (r : ℕ) : price N * (cell N (free N r)).card - |drift N (tall N) r| - 2 ≤
      room N r := by
    rw [raw]
    exact sub_le_sub (sub_le_sub (le_add_of_nonneg_right (sum_nonneg fun _ _ ↦ le_max_left _ _)) le_rfl) le_rfl
  refine le_trans ?_ (sum_le_sum fun r _ ↦ hr r)
  rw [sum_sub_distrib,sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul]
  have hf : (∑ r ∈ S, ((cell N (free N r)).card:ℝ)) =
      ((rect N S).card:ℝ) - (hits N S).card := by
    have ha := Clip94.fibers N S (tall N) (fun x ↦ ¬ screened N x) (fun _ ↦ 1)
    simp only [sum_const,nsmul_eq_mul,mul_one] at ha
    simp_rw [A100N08.free_cell]
    rw [ha,eq_sub_iff_add_eq,add_comm,← Nat.cast_add]
    exact congrArg (Nat.cast (R:=ℝ)) (card_filter_add_card_filter_not (screened N))
  rw [hf,price,mul_assoc,mul_sub]
  have hu := mul_le_mul_of_nonneg_right (A100N08.density_cap hn he)
    (Nat.cast_nonneg (α:=ℝ) (hits N S).card)
  have hc : 0 ≤ CN N := by linarith only [Sector.cn N]
  have hv : 0 ≤ vol N S := mul_nonneg (div_nonneg hc (log_natCast_nonneg _)) (Nat.cast_nonneg _)
  have ht := screen_cap hn he hs
  unfold vol at hv ht ⊢
  unfold rate
  linarith only [h,hu,hv,ht,sparse hn hs,P13.hpos (above hn)]


/-- The free filter removes every screened site, hence every such site's
back payment is zero. -/
lemma back_free (hn : threshold ≤ N) (r : ℕ) :
    (∑ x ∈ cell N (free N r), back N x) = ∑ x ∈ rect N {r}, back N x := by
  rw [A100N08.free_cell,sum_filter]
  refine sum_congr rfl fun x hx ↦ ?_
  by_cases h : screened N x
  · have hp := Centered100.clean_pay hn hx h.2.2
    rw [ite_eq_right (not_not.mpr h),back,hp]
    norm_num
  rw [ite_eq_left h]

lemma debit_cap (hn : threshold ≤ N) (hr : r ∈ small N) :
    ((debit N {r} (tall N)).card:ℝ) ≤ (hits N {r}).card + (2:ℝ) := by
  let F := (rect N {r}).filter fun x ↦ rem N x ≤ 1
  have hsub : rect N {r} ⊆ Extent94.box N :=
    filter_subset_filter _ (product_subset_product (singleton_subset_iff.mpr hr) (Subset.refl _))
  have hf : F.card ≤ (range 2).card := by
    apply card_le_card_of_injOn (rem N)
    · exact fun _ hx ↦ mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hx).2)
    exact (Composite94.residue_injective hn).mono ((filter_subset _ _).trans hsub)
  rw [card_range] at hf
  have hd : debit N {r} (tall N) ⊆ hits N {r} ∪ F := by
    intro x hx
    obtain ⟨hc,ho⟩ := mem_filter.mp hx
    obtain ⟨hx,hc⟩ := mem_filter.mp hc
    by_cases h : rem N x ≤ 1
    · exact mem_union_right _ (mem_filter.mpr ⟨hx,h⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨hx,lt_of_not_ge h,
      fun hp ↦ (Centered100.obstruction _).mpr hp ho,hc⟩)
  exact_mod_cast ((card_le_card hd).trans (card_union_le _ _)).trans (Nat.add_le_add_left hf _)

lemma credit_floor (hn : threshold ≤ N) (he : Even N) (r : ℕ) :
    price N * (rect N {r}).card + (∑ x ∈ cell N (free N r), back N x) ≤
      Centered100.credit N {r} (tall N) := by
  rw [back_free hn]
  refine add_le_add ?_ le_rfl
  have h := mul_le_mul_of_nonneg_right (A96N11.extra_pos hn he).le
    (Nat.cast_nonneg (α:=ℝ) (region {r} (tall N) N).card)
  have hc := (abs_le.mp (A94N11.exceptional_cost {r} (tall N) hn he)).1
  unfold A96N11.extra at h
  unfold price rect Centered100.base
  linarith only [h,hc]

/-- Deduct the missing charge from the free selection. The remaining lower
bound uses only the parent rows' AP error, with no independent block fee. -/
theorem after_charge (hn : threshold ≤ N) (he : Even N) (hr : r ∈ small N) :
    room N r - charge N r ≤ ((kept N {r} (tall N)).card:ℝ) := by
  have h := neg_le_abs (drift N (tall N) r)
  rw [raw,charge]
  unfold drift score at h ⊢
  have hmul := congrArg (fun x : ℝ ↦ price N * x) (partition N r)
  linarith only [h,credit_floor hn he r,debit_cap hn hr,hmul]

theorem paid_sum (hn : threshold ≤ N) (he : Even N) (hs : S ⊆ small N) :
    (∑ r ∈ S, (room N r - charge N r)) ≤ (D b170 N:ℝ) := by
  refine (sum_le_sum fun r hr ↦ after_charge hn he (hs hr)).trans ?_
  rw [Variation100.kept_add]
  have h : kept N S (tall N) ⊆ kept N (small N) (tall N) :=
    filter_subset_filter _ (filter_subset_filter _ (filter_subset_filter _
      (product_subset_product hs (Subset.refl _))))
  exact Nat.cast_le.mpr ((card_le_card (h.trans (Box100.sub N))).trans (Box100.box_le hn))

def weak (N : ℕ) := (small N).filter fun r ↦ room N r ≤ 2.105 * vol N {r}

theorem weak_volume (hn : threshold ≤ N) (he : Even N) :
    vol N (weak N) ≤ 3e-238 * H N := by
  have h : (∑ r ∈ weak N, room N r) ≤ ∑ r ∈ weak N, 2.105 * vol N {r} :=
    sum_le_sum fun r hr ↦ (mem_filter.mp hr).2
  rw [← mul_sum,volume_add] at h
  have hs : weak N ⊆ small N := filter_subset _ _
  linarith only [h,room_sum hn he hs]

theorem joint_lower (hn : threshold ≤ N) (he : Even N) (hs : S ⊆ small N) :
    2.106 * vol N S - 3 * (H N / 10^241) ≤
      (D b170 N:ℝ) + ∑ r ∈ S, charge N r := by
  have h := paid_sum hn he hs
  rw [sum_sub_distrib] at h
  linarith only [h,room_sum hn he hs]


open A76N09 (z)
open A86N05 (kernel)
open private Article169.BE13.w from Route56.E13
open private Article169.Wide94.prefix_lower from Wide94
local notation "ω" => Article169.BE13.w

lemma row_lower (hn : threshold ≤ N) (hr : r ∈ small N) :
    1.199 * H N / r ≤ vol N {r} := by
  obtain ⟨hp,hl,hu⟩ := Wide94.facts hn hr
  have hc : 0 < CN N := by linarith only [Sector.cn N]
  have hL := A95N10.logpos hn
  have hr0 : 0 < (r:ℝ) := Nat.cast_pos.mpr hp.pos
  have hz : 0 < z N r := by linarith only [hl]
  have hk : 0 < 1 - z N r := by linarith only [hu]
  have hx : ω N r = z N r / r := by
    unfold Article169.BE13.w z
    ring
  have h : (1 - 2/log N) * (ω N r * kernel (z N r)) =
      ((1 - 2/log N) / (1 - z N r)) / r := by
    rw [hx,kernel]
    field_simp
  have hcut : 1.199 ≤ (1 - 2/log N) / (1 - z N r) := by
    rw [le_div_iff₀ hk]
    have hv : (2:ℝ)/log N ≤ 2/10^40 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (Grid80.tall hn)
    linarith only [hv,hl]
  rw [vol,A96N13.area,sum_singleton]
  have hh := Extent94.row_lower hn hr (hu.trans (by norm_num))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hh (div_pos hc hL).le)
  rw [mul_right_comm (1 - 2/log N),h]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right hcut hr0.le) (div_nonneg (Nat.cast_nonneg _) hL.le))
    (div_pos hc hL).le)
  exact le_of_eq (by unfold H; ring)

theorem weak_harmonic (hn : threshold ≤ N) (he : Even N) :
    ∑ r ∈ weak N, (1:ℝ)/r ≤ 2.503e-238 := by
  have h := sum_le_sum (s:=weak N) fun r hr ↦ row_lower hn (mem_filter.mp hr).1
  rw [volume_add] at h
  have h1 : 1.199 * H N * (∑ r ∈ weak N, (1:ℝ)/r) ≤ 3e-238 * H N := by
    rw [mul_sum]
    simp only [← mul_div_assoc,mul_one]
    exact h.trans (weak_volume hn he)
  apply le_of_mul_le_mul_left _ (P13.hpos (above hn))
  linarith only [h1,P13.hpos (above hn)]

def edge : ℝ := 1/6 + 1e-38

def noisy (N : ℕ) := (small N).filter fun r ↦
  1e-201 * vol N {r} < |drift N (tall N) r|

theorem noisy_harmonic (hn : threshold ≤ N) (he : Even N) :
    ∑ r ∈ noisy N, (1:ℝ)/r ≤ 1.669e-40 := by
  have hs : noisy N ⊆ small N := filter_subset _ _
  have hu := Variation100.total hn he (hs.trans (Box100.hs N)) (Box100.ht hn) (Box100.hb hn)
  have hm : 1e-201 * (1.199 * H N) * (∑ r ∈ noisy N, (1:ℝ)/r) ≤ 2 * (H N / 10^241) := by
    rw [mul_sum]
    refine le_trans ?_ hu
    refine sum_le_sum fun r hr ↦ ?_
    rw [← mul_div_assoc,mul_one,mul_div_assoc]
    exact (mul_le_mul_of_nonneg_left (row_lower hn (hs hr)) (by norm_num)).trans
      (mem_filter.mp hr).2.le
  apply le_of_mul_le_mul_left _ (P13.hpos (above hn))
  linarith only [hm,P13.hpos (above hn)]

theorem simultaneous (hn : threshold ≤ N) (he : Even N) :
    ∃ r ∈ small N, z N r < edge ∧ 2.105 * vol N {r} < room N r ∧
      |drift N (tall N) r| ≤ 1e-201 * vol N {r} := by
  by_contra! h
  have hsub : (small N).filter (fun r ↦ z N r < edge) ⊆ weak N ∪ noisy N := by
    intro r hr
    obtain ⟨hr,hz⟩ := mem_filter.mp hr
    rcases le_or_gt (room N r) (2.105 * vol N {r}) with hh|hh
    · exact mem_union_left _ (mem_filter.mpr ⟨hr,hh⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨hr,h r hr hz hh⟩)
  have hh := Article169.Wide94.prefix_lower hn (t:=edge) (by norm_num [edge]) (by norm_num [edge])
  have hle : (∑ p ∈ small N with z N p < edge, ω N p) ≤
      ∑ p ∈ weak N ∪ noisy N, (1:ℝ)/p := by
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub
      (fun p _ _ ↦ div_nonneg zero_le_one (Nat.cast_nonneg _)))
    refine sum_le_sum fun p hp ↦ ?_
    rw [show ω N p = z N p / p by unfold Article169.BE13.w z; ring]
    exact div_le_div_of_nonneg_right ((mem_filter.mp hp).2.le.trans
      (by norm_num [edge])) (Nat.cast_nonneg _)
  have hv : (11:ℝ)/log N ≤ 11/10^40 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (Grid80.tall hn)
  have hi : 0 ≤ ∑ p ∈ weak N ∩ noisy N, (1:ℝ)/p := sum_nonneg fun _ _ ↦ by positivity
  unfold edge at hh hle
  have hiu : (∑ p ∈ weak N ∪ noisy N, (1:ℝ)/p) + (∑ p ∈ weak N ∩ noisy N, (1:ℝ)/p) =
      (∑ p ∈ weak N, (1:ℝ)/p) + (∑ p ∈ noisy N, (1:ℝ)/p) := sum_union_inter
  linarith only [hh,hle,hv,hi,weak_harmonic hn he,noisy_harmonic hn he,hiu]

theorem near_row (hn : threshold ≤ N) (he : Even N) :
    ∃ r ∈ small N, z N r < edge ∧ 2.105 * vol N {r} < room N r := by
  obtain ⟨r,hr,hz,hm,_⟩ := simultaneous hn he
  exact ⟨r,hr,hz,hm⟩

def scale (N : ℕ) := 2.523 * H N / (N:ℝ)^edge

lemma scale_large (hn : threshold ≤ N) : (10:ℝ)^300 < scale N := by
  have hN : 0 < (N:ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt (above hn))
  rw [scale,lt_div_iff₀ (rpow_pos_of_pos hN _)]
  linarith only [A100N17.power_cap hn (a:=edge) (by norm_num [edge]),P13.hpos (above hn)]

lemma scale_lt_room (hn : threshold ≤ N) (hr : r ∈ small N)
    (hz : z N r < edge) (hm : 2.105 * vol N {r} < room N r) :
    scale N < room N r := by
  · have hp := Nat.cast_pos (α:=ℝ) |>.mpr (Wide94.facts hn hr).1.pos
    have hN : 0 < (N:ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt (above hn))
    have hu : (r:ℝ) ≤ (N:ℝ)^edge := by
      rw [← log_le_log_iff hp (rpow_pos_of_pos hN _),log_rpow hN]
      exact (div_le_iff₀ (A95N10.logpos hn)).mp hz.le
    have hH := P13.hpos (above hn)
    refine lt_of_le_of_lt (div_le_div_of_nonneg_left (by positivity : 0 ≤ 2.523 * H N) hp hu) ?_
    have hl := row_lower hn hr
    rw [mul_div_assoc] at hl ⊢
    linarith only [hl,hm,div_pos hH hp]

theorem improved_power (hn : threshold ≤ N) (he : Even N) :
    ∃ r ∈ small N, z N r < edge ∧ free N r ∈ cuts N ∧ survivors N (free N r) = ∅ ∧
      scale N < room N r ∧ room N r ≤ gap N (free N r) ∧
      room N r - charge N r ≤ ((kept N {r} (tall N)).card:ℝ) := by
  obtain ⟨r,hr,hz,hm⟩ := near_row hn he
  refine ⟨r,hr,hz,valid hn hr,A100N08.empty_survivors N r,?_,?_,after_charge hn he hr⟩
  · exact scale_lt_room hn hr hz hm
  unfold room
  linarith only [A100N08.award_nn hn he (free N r),abs_nonneg (drift N (tall N) r)]

/-- Quantitative selection charge forced on the very same row if the count vanishes. -/
theorem forced_charge (hn : threshold ≤ N) (he : Even N) (hz : D b170 N = 0) :
    ∃ r ∈ small N, z N r < edge ∧ survivors N (free N r) = ∅ ∧
      scale N < room N r ∧ room N r ≤ charge N r ∧ (10:ℕ)^300 < (hits N {r}).card := by
  obtain ⟨r,hr,hz',_,hs,hg,_,_⟩ := improved_power hn he
  have h := paid_sum hn he (singleton_subset_iff.mpr hr)
  rw [sum_singleton,hz,Nat.cast_zero] at h
  have hu := sub_nonpos.mp h
  refine ⟨r,hr,hz',hs,hg,hu,?_⟩
  have hc : 0 ≤ CN N := by linarith only [Sector.cn N]
  have hp : 0 ≤ price N := mul_nonneg (by norm_num [rate]) (div_nonneg hc (log_natCast_nonneg _))
  have hh : charge N r ≤ ((hits N {r}).card:ℝ) :=
    mul_le_of_le_one_left (Nat.cast_nonneg _) (sub_le_self _ hp)
  exact_mod_cast (((scale_large hn).trans hg).trans_le hu).trans_le hh

/-- The actual debit of a parent row, net of the refunded negative payments. -/
def bill (N r : ℕ) : ℝ :=
  ((debit N {r} (tall N)).card:ℝ) - ∑ x ∈ cell N (free N r), back N x

def unitRate : ℝ := rate + (1/10^21 - 1/10^45)

lemma score_floor (hn : threshold ≤ N) (he : Even N) (r : ℕ) :
    unitRate * vol N {r} - bill N r ≤ score N {r} (tall N) := by
  have h1 := A96N11.extra_floor hn he
  unfold A96N11.extra at h1
  have hm := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg (α:=ℝ) (rect N {r}).card)
  have hc := (abs_le.mp (A94N11.exceptional_cost {r} (tall N) hn he)).1
  rw [bill,back_free hn,score,Centered100.credit,Centered100.base]
  unfold unitRate vol
  unfold rect at hm ⊢
  linarith only [hm,hc]

/-- For any set of rows deduct the complete composite and endpoint debit.
No multiplier for the number of rows occurs in the AP error. -/
theorem full_charge (hn : threshold ≤ N) (he : Even N) (hs : S ⊆ small N) :
    (∑ r ∈ S, (unitRate * vol N {r} - bill N r)) ≤
      (D b170 N:ℝ) + H N / 10^241 := by
  refine (sum_le_sum fun r _ ↦ score_floor hn he r).trans ?_
  rw [Variation100.row_add]
  have hv := (abs_le.mp (Centered100.close hn he (hs.trans (Box100.hs N))
    (Box100.ht hn) (Box100.hb hn))).1
  have h : kept N S (tall N) ⊆ kept N (small N) (tall N) :=
    filter_subset_filter _ (filter_subset_filter _ (filter_subset_filter _
      (product_subset_product hs (Subset.refl _))))
  have hu := Nat.cast_le (α:=ℝ) |>.mpr
    ((card_le_card (h.trans (Box100.sub N))).trans (Box100.box_le hn))
  linarith only [hv,hu]

def light (N : ℕ) (δ : ℝ) := (small N).filter fun r ↦
  bill N r ≤ (unitRate - δ) * vol N {r}

theorem harmonic_count (hn : threshold ≤ N) (he : Even N) {δ : ℝ} (hd : 0 ≤ δ) :
    1.199 * δ * H N * (∑ r ∈ light N δ, (1:ℝ)/r) ≤
      (D b170 N:ℝ) + H N / 10^241 := by
  have hs : light N δ ⊆ small N := filter_subset _ _
  rw [mul_sum]
  refine le_trans ?_ (full_charge hn he hs)
  refine sum_le_sum fun r hr ↦ ?_
  have ht := mul_le_mul_of_nonneg_left (row_lower hn (hs hr)) hd
  have hb := (mem_filter.mp hr).2
  rw [mul_div_assoc] at ht
  rw [← mul_div_assoc,mul_one,mul_div_assoc]
  linarith only [ht,hb]

theorem forced_harmonic (hn : threshold ≤ N) (he : Even N) (hz : D b170 N = 0) :
    ∑ r ∈ light N 1e-21, (1:ℝ)/r ≤ 8.341e-221 := by
  have h := harmonic_count hn he (δ:=1e-21) (by norm_num)
  rw [hz,Nat.cast_zero] at h
  apply le_of_mul_le_mul_left _ (P13.hpos (above hn))
  linarith only [h,P13.hpos (above hn)]


/-- The strong nominal row gain and a small relative AP drift hold together.
The centered score here already includes the full actual debit. -/
theorem paid_row (hn : threshold ≤ N) (he : Even N) :
    ∃ r ∈ small N, z N r < edge ∧ free N r ∈ cuts N ∧ survivors N (free N r) = ∅ ∧
      scale N < room N r ∧
      |((kept N {r} (tall N)).card:ℝ) - score N {r} (tall N)| ≤ 1e-201 * vol N {r} ∧
      -(1e-201 * vol N {r}) ≤ score N {r} (tall N) ∧
      score N {r} (tall N) - 1e-201 * vol N {r} ≤ (D b170 N:ℝ) := by
  obtain ⟨r,hr,hz,hm,ha⟩ := simultaneous hn he
  have h : kept N {r} (tall N) ⊆ kept N (small N) (tall N) :=
    filter_subset_filter _ (filter_subset_filter _ (filter_subset_filter _
      (product_subset_product (singleton_subset_iff.mpr hr) (Subset.refl _))))
  have hu := Nat.cast_le (α:=ℝ) |>.mpr
    ((card_le_card (h.trans (Box100.sub N))).trans (Box100.box_le hn))
  refine ⟨r,hr,hz,valid hn hr,A100N08.empty_survivors N r,?_,ha,?_,?_⟩
  · exact scale_lt_room hn hr hz hm
  · unfold drift at ha
    linarith only [(abs_le.mp ha).2,Nat.cast_nonneg (α:=ℝ) (kept N {r} (tall N)).card]
  unfold drift at ha
  linarith only [(abs_le.mp ha).1,hu]

theorem reserve (hn : threshold ≤ N) (he : Even N) (hr : r ∈ small N) :
    room N r - charge N r + (1/10^21 - 1/10^45) * vol N {r} ≤
      ((kept N {r} (tall N)).card:ℝ) := by
  have hs := score_floor hn he r
  unfold unitRate bill at hs
  have hd := neg_le_abs (drift N (tall N) r)
  rw [raw,charge]
  unfold drift at hd ⊢
  have hm := congrArg (fun x : ℝ ↦ rate * (CN N / log N) * x) (partition N r)
  unfold price vol at *
  linarith only [hs,hd,hm,debit_cap hn hr]


/-- Even nonnegative net room after the selection charge forces a large
integer count. This quantifies the obstruction to deducing positivity from
the strictly positive pre-charge row alone. -/
theorem integer_test (hn : threshold ≤ N) (he : Even N) (hr : r ∈ small N)
    (h : charge N r ≤ room N r) : 10^279 < D b170 N := by
  have hp := Nat.cast_pos (α:=ℝ) |>.mpr (Wide94.facts hn hr).1.pos
  have hN : 0 < (N:ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt (above hn))
  have hu : (r:ℝ) ≤ (N:ℝ)^(0.41175:ℝ) := by
    rw [← log_le_log_iff hp (rpow_pos_of_pos hN _),log_rpow hN]
    exact (div_le_iff₀ (A95N10.logpos hn)).mp (Wide94.facts hn hr).2.2
  have hvol : (1.199:ℝ) * 10^300 ≤ vol N {r} := by
    refine le_trans ?_ (row_lower hn hr)
    rw [le_div_iff₀ hp]
    linarith only [hu,A100N17.power_cap hn (a:=0.41175) (by norm_num)]
  have hk : kept N {r} (tall N) ⊆ kept N (small N) (tall N) :=
    filter_subset_filter _ (filter_subset_filter _ (filter_subset_filter _
      (product_subset_product (singleton_subset_iff.mpr hr) (Subset.refl _))))
  have hcount := Nat.cast_le (α:=ℝ) |>.mpr
    ((card_le_card (hk.trans (Box100.sub N))).trans (Box100.box_le hn))
  have hfinal : (10:ℝ)^279 < D b170 N := by
    linarith only [hcount,hvol,reserve hn he hr,h]
  exact_mod_cast hfinal


/-- A small count forces a strict shortfall on the same row on which
the pre-selection bound is large and the relative AP error is tiny. -/
theorem barrier (hn : threshold ≤ N) (he : Even N) (hd : D b170 N ≤ 10^279) :
    ∃ r ∈ small N, z N r < edge ∧ free N r ∈ cuts N ∧ survivors N (free N r) = ∅ ∧
      scale N < room N r ∧ room N r < charge N r ∧
      |((kept N {r} (tall N)).card:ℝ) - score N {r} (tall N)| ≤ 1e-201 * vol N {r} := by
  obtain ⟨r,hr,hz,hf,hs,hm,ha,_⟩ := paid_row hn he
  exact ⟨r,hr,hz,hf,hs,hm,lt_of_not_ge (fun h ↦ (not_lt.mpr hd) (integer_test hn he hr h)),ha⟩

#print axioms scale_lt_room
#print axioms barrier
#print axioms valid
#print axioms partition
#print axioms raw
#print axioms screen_cap
#print axioms row_card
#print axioms volume_add
#print axioms sparse
#print axioms room_sum
#print axioms back_free
#print axioms debit_cap
#print axioms credit_floor
#print axioms after_charge
#print axioms paid_sum
#print axioms weak_volume
#print axioms joint_lower
#print axioms row_lower
#print axioms weak_harmonic
#print axioms near_row
#print axioms scale_large
#print axioms improved_power
#print axioms forced_charge
#print axioms score_floor
#print axioms full_charge
#print axioms harmonic_count
#print axioms forced_harmonic
#print axioms noisy_harmonic
#print axioms simultaneous
#print axioms paid_row
#print axioms reserve
#print axioms integer_test
end Article169.A101N08
