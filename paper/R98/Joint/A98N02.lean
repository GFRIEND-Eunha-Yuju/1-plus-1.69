import A97N02

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 65536
open scoped Classical
namespace Article169.A98N02
open Real Finset A97N02
open Square94 (rest part)
open A96N12 (bin unused)
open B95N17 (left)
open private Article169.B95N16.least from B95N16
open private Article169.A94N20.eps from A94N20
variable {N : ℕ} {l t : ℝ}

def insideRest (N : ℕ) (l t : ℝ) := rest N ∩ space N l t
def higher (N : ℕ) (l t : ℝ) := (rest N \ part N 2) ∩ space N l t
def missed (N : ℕ) (l t : ℝ) :=
  bin N l t \ (insideRest N l t).image (fun m => N-m)

theorem inclusion (hn : threshold ≤ N) (l t : ℝ) :
    (insideRest N l t).image (fun m => N-m) ⊆ bin N l t := by
  intro y hy
  obtain ⟨m,hm,rfl⟩ := mem_image.mp hy
  obtain ⟨hr,hs⟩ := mem_inter.mp hm
  refine mem_filter.mpr ⟨mem_union_right _ (mem_image.mpr ⟨m,hr,rfl⟩),?_⟩
  obtain ⟨⟨p,q⟩,hx,e⟩ := mem_image.mp hs
  obtain ⟨h,hb⟩ := mem_filter.mp (mem_filter.mp hx).1
  obtain ⟨hp,hq⟩ := mem_product.mp h
  obtain ⟨hs,hl,hu⟩ := mem_filter.mp hp
  have he := (Cover94.fits hn hs hq).1
  change p*q ≤ N at hb
  change N-p*q = m at e
  unfold A96N12.exponent
  rw [← e,Nat.sub_sub_self hb,Article169.B95N16.least (Wide94.facts hn hs).1
    (mem_filter.mp hq).2.1 he.le]
  exact ⟨hl.le,hu⟩

theorem count (hn : threshold ≤ N) (hl : 1/6 ≤ l) (hlt : l ≤ t) (ht : t ≤ 0.41175) :
    (core N l t).card + (higher N l t).card + (missed N l t).card +
      (tracked N l t \ clean N l t).card ≤ (bin N l t).card := by
  have hi : (tracked N l t).image left ⊆ part N 2 ∩ space N l t := by
    intro m hm
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hm
    obtain ⟨hx,hs⟩ := mem_filter.mp hx
    have hg := B95N17.of_four (mem_filter.mp (mem_filter.mp hx).1).2 (mem_filter.mp hx).2
    exact mem_inter.mpr ⟨(mem_filter.mp hg).1,hs⟩
  have hd : Disjoint ((tracked N l t).image left) (higher N l t) :=
    disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp (mem_inter.mp hy).1).2 (mem_inter.mp (hi hx)).1
  have hu : (tracked N l t).image left ∪ higher N l t ⊆ insideRest N l t :=
    union_subset (hi.trans (inter_subset_inter (filter_subset _ _) (Subset.refl _)))
      (inter_subset_inter sdiff_subset (Subset.refl _))
  have h := card_le_card hu
  rw [card_union_of_disjoint hd,card_image_of_injOn ((inj N).mono (show tracked N l t ⊆ B95N17.actual N from filter_subset _ _))] at h
  have he := card_sdiff_add_card_eq_card (inclusion hn l t)
  have hinj : Set.InjOn (fun m => N-m) (insideRest N l t : Set ℕ) := by
    intro m hm n hn' e
    have hm1 := A96N12.rest_lt hn (mem_inter.mp hm).1
    have := A96N12.rest_lt hn (mem_inter.mp hn').1
    change N-m = N-n at e
    omega
  rw [card_image_of_injOn hinj] at he
  have hc := card_sdiff_add_card_eq_card (show clean N l t ⊆ tracked N l t from filter_subset _ _)
  rw [← bijection hn hl hlt ht,oriented,card_image_of_injOn (unique_orientation hn)]
  unfold missed
  omega

theorem price : B95N02.price 0.18 0.4 < 8.88706 := by
  have h := Real.sum_range_sub_log_div_le (x:=(82-27:ℝ)/(82+27)) (by norm_num) 13
  have e : A86N05.primitive 0.4 - A86N05.primitive 0.18 = log (82/27) := by
    unfold A86N05.primitive
    rw [← log_div (by norm_num : (0.4:ℝ) ≠ 0) (by norm_num),
      ← log_div (by norm_num : (0.18:ℝ) ≠ 0) (by norm_num),← log_div (by norm_num) (by norm_num)]
    norm_num
  rw [B95N02.price,e]
  norm_num [sum_range_succ,A86N05.kernel,Transfer95.coeff,Article169.A94N20.eps] at h ⊢
  linarith only [(abs_le.mp h).1,(abs_le.mp h).2]

theorem upper (hn : threshold ≤ N) (he : Even N) :
    ((core N 0.18 0.4).card:ℝ) + (higher N 0.18 0.4).card +
      (missed N 0.18 0.4).card + (tracked N 0.18 0.4 \ clean N 0.18 0.4).card +
      (unused N 0.18 0.4).card < 8.88706 * H N := by
  have h := Nat.cast_le (α:=ℝ) |>.mpr (count hn (l:=0.18) (t:=0.4) (by norm_num)
    (by norm_num) (by norm_num))
  push_cast at h
  linarith only [h,A96N12.joint_bin (l:=0.18) (t:=0.4) hn he (by norm_num [Transfer95.a])
    (by norm_num) (by norm_num),mul_lt_mul_of_pos_right price (P13.hpos (above hn))]

open Distinct94 (outputs accepted)
open A95N11 (rate)
open A86N05 (primitive)
variable {w : ℝ}

def slack (N : ℕ) := 6.074561571008271183993804346909 * H N -
  (((rest N).card:ℝ) - (part N 2).card + B95N20.credit N + Risk96.premium N)

theorem slack_pos (hn : threshold ≤ N) (he : Even N) : 0 < slack N :=
  sub_pos.mpr (Risk96.high hn he)

theorem away (N : ℕ) (l t : ℝ) :
    (rest N).card ≤ (part N 2).card + (higher N l t).card + (outside N l t).card := by
  have h : rest N ⊆ (part N 2 ∪ higher N l t) ∪ outside N l t := by
    intro m hm
    by_cases hp : m ∈ part N 2
    · exact mem_union_left _ (mem_union_left _ hp)
    by_cases hs : m ∈ space N l t
    · exact mem_union_left _ (mem_union_right _ (mem_inter.mpr ⟨mem_sdiff.mpr ⟨hm,hp⟩,hs⟩))
    refine mem_union_right _ (mem_sdiff.mpr
      ⟨(mem_filter.mp (mem_filter.mp (mem_filter.mp hm).1).1).1,?_⟩)
    intro hu
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ((mem_union.mp hu).resolve_left hs)
    exact hp (mem_filter.mp (B95N17.of_four (mem_filter.mp (mem_filter.mp hx).1).2
      (mem_filter.mp hx).2)).1
  exact ((card_le_card h).trans (card_union_le _ _)).trans (Nat.add_le_add (card_union_le _ _) le_rfl)

def limit (N : ℕ) := 0.08547491376600540280 * H N + allowance N 0.18 0.4 + slack N

theorem gap (hn : threshold ≤ N) (he : Even N) :
    ((core N 0.18 0.4).card:ℝ) - limit N +
      (missed N 0.18 0.4).card + (unused N 0.18 0.4).card +
      (tracked N 0.18 0.4 \ clean N 0.18 0.4).card < 2.727024 * H N := by
  have h := Nat.cast_le (α:=ℝ) |>.mpr (away N 0.18 0.4)
  push_cast at h
  unfold limit allowance credit slack
  have hr : 0 ≤ rounding N := B95N02.refund_nn hn
  linarith only [h,upper hn he,hr,saved_nn N 0.18 0.4,
    Nat.cast_nonneg (α:=ℝ) (A93N10.hits N).card,Nat.cast_nonneg (α:=ℝ) (A95N18.supplement N).card,
    P13.hpos (above hn)]
theorem signed_full (hn : threshold ≤ N) (he : Even N) (hl : 1/6 ≤ l) (hl' : l ≤ t)
    (ht : t ≤ 0.41175) (hw : w + 1/10^28 ≤ primitive t - primitive l) (hu : w ≤ 2) :
    rate * w * H N + credit N l t + slack N <
      (D b170 N:ℝ) + (tracked N l t).card + 6.07456157100827118399380434691 * H N := by
  have hs := congrArg (Nat.cast (R:=ℝ)) (ledger N l t)
  have h := congrArg (Nat.cast (R:=ℝ)) (card_sdiff_add_card_eq_card
    (show accepted N ⊆ outputs N from filter_subset _ _))
  have h' := congrArg (Nat.cast (R:=ℝ)) (show (Square94.simple N).card +
      (Square94.repeated N).card = (accepted N).card from card_filter_add_card_filter_not Squarefree)
  have hd := Nat.cast_le (α:=ℝ) |>.mpr (A95N18.exact_split hn)
  have hh : ((rest N).card:ℝ) - (part N 2).card + B95N20.credit N + Risk96.premium N + slack N = 6.074561571008271183993804346909 * H N := by unfold slack; ring
  rw [B95N17.exact_count hn] at hh
  push_cast at hs h h' hd hh
  have hv := mul_lt_mul_of_pos_left (scale hn hl hl' ht hw hu) (by norm_num [rate] : 0 < rate)
  unfold credit
  linarith only [hs,h,h',hd,hh,hv,signed_space hn he l t,Distinct94.tail hn,
    Square94.tiny hn,B95N17.bad_tiny hn,A92N20.four_small hn,P13.hpos (above hn)]

theorem improved (hn : threshold ≤ N) (he : Even N) (hl : 1/6 ≤ l) (hlt : l ≤ t)
    (ht : t ≤ 0.41175) (hw : w + 1/10^28 ≤ primitive t - primitive l) (hu : w ≤ 2) :
    (3439258:ℝ)/10^12 * H N + (rate*w - cost) * H N + allowance N l t + slack N <
    (D b170 N:ℝ) + (oriented N l t).card := by
  unfold oriented cost allowance
  rw [card_image_of_injOn (unique_orientation hn)]
  linarith only [signed_full hn he hl hlt ht hw hu,lost hn he l t]

theorem final_margin (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N + limit N < (D b170 N:ℝ) + (core N 0.18 0.4).card := by
  have hh := price400
  unfold available at hh
  have h := improved hn he (l:=0.18) (t:=0.4) (w:=primitive 0.4 - primitive 0.18 - 1/10^28)
    (by norm_num) (by norm_num) (by norm_num) (by linarith only)
    (by
      have hm : primitive 0.4 ≤ primitive B95N14.top := by
        unfold primitive
        exact sub_le_sub (Real.log_le_log (by norm_num) (by norm_num [B95N14.top]))
          (Real.log_le_log (by norm_num [B95N14.top]) (by norm_num [B95N14.top]))
      linarith only [hm, B95N14.integral_le (a:=0.18) (by norm_num) (by norm_num [B95N14.top])])
  rw [bijection hn (by norm_num) (by norm_num) (by norm_num)] at h
  unfold limit
  linarith only [h,mul_le_mul_of_nonneg_right hh (P13.hpos (above hn)).le]

#print axioms upper
#print axioms gap
#print axioms final_margin
end Article169.A98N02
