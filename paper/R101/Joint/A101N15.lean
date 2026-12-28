import Gap100
import A94N01
import A100N09

/-! Exact angular cut, local two-sieve payments, and the unchanged middle window. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 10000000
set_option maxRecDepth 65536
open scoped Classical
namespace Article169.A101N15
open Finset Real
open A90N09.Joint (payment weight)
open A92N01 (cut)
open A93N10 (live)
open A94N20 (densitySave coeff)
open B95N01 (bill)
open A100N15 (window shell unused width)
variable {N : ℕ}

abbrev Rows := Finset (ℕ × ℕ)
abbrev full (N : ℕ) := B95N01.box N cut
abbrev mid (N : ℕ) := shell N 0.423 0.488
def rest (N : ℕ) := full N \ mid N
def credit (N : ℕ) (S : Rows) :=
  (∑ x ∈ S \ live N, payment N (weight N) x) / 2
def volume : ℝ := 0.35667780108567116219739783942031628

theorem log_cut : log ((1-cut)/cut) ≤ 0.3566778010856711621973978394203162797 := by
  have h := Real.sum_range_sub_log_div_le (x:=1-2*cut) (by norm_num [cut]) 26
  norm_num [cut,sum_range_succ] at h ⊢
  linarith only [(abs_le.mp h).2]

theorem area (hn : threshold ≤ N) :
    ((full N).card:ℝ) ≤ (2*volume) * ((N:ℝ)/log N) := by
  have hv : 90/log N ≤ 90/10^80 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith only [K15.huge hn])
  refine (C89N05.region_card hn (a:=cut) (by norm_num [cut]) (by norm_num [cut])).trans
    (mul_le_mul_of_nonneg_right ?_ (div_nonneg (Nat.cast_nonneg _) (log_natCast_nonneg _)))
  unfold volume
  linarith only [hv,log_cut]

theorem full_price (hn : threshold ≤ N) (he : Even N) :
    bill N cut / 2 + volume * densitySave N <
      2.853422408685369297693319611709945027 * H N := by
  have h := (abs_le.mp (B95N01.approx hn he (b:=cut) (by norm_num [cut]))).2
  have h₁ := A95N20.High.price hn he (area hn)
  unfold full at h₁
  unfold coeff A94N20.massCap A94N20.excCap volume at *
  linarith only [h,h₁,P13.hpos (above hn)]

theorem mid_sub (hn : threshold ≤ N) : mid N ⊆ full N :=
  sdiff_subset.trans (A100N15.nested hn (by norm_num [cut]))

theorem credit_nn (hn : threshold ≤ N) {S : Rows} (hs : S ⊆ full N) :
    0 ≤ credit N S :=
  div_nonneg (sum_nonneg fun _ hx ↦ A90N09.pay_nn hn (hs (mem_sdiff.mp hx).1)) (by norm_num)

theorem credit_split (hn : threshold ≤ N) :
    credit N (rest N) + unused N 0.423 0.488 = credit N (full N) := by
  have hs : mid N \ live N ⊆ full N \ live N := sdiff_subset_sdiff (mid_sub hn) (Subset.refl _)
  have heq : (full N \ live N) \ (mid N \ live N) = rest N \ live N := by
    ext x
    simp only [rest,mem_sdiff]
    tauto
  have h := sum_sdiff (f:=payment N (weight N)) hs
  rw [heq] at h
  unfold credit
  change _ + (∑ x ∈ mid N \ live N, payment N (weight N) x)/2 = _
  rw [← add_div,h]

theorem exact (hn : threshold ≤ N) :
    A94N01.innerMass N / 2 + credit N (full N) = bill N cut / 2 := by
  have hu : (∑ x ∈ full N ∩ live N, payment N (weight N) x) = A94N01.innerMass N := by
    rw [inter_comm]
    calc
      _ = ∑ _x ∈ live N ∩ full N, (1:ℝ) := by
        refine sum_congr rfl fun x hx ↦ ?_
        obtain ⟨hg,hr⟩ := mem_filter.mp (mem_inter.mp hx).1
        exact (A95N08.prime_equal hn hg).trans hr
      _ = _ := by rw [sum_const,nsmul_eq_mul,mul_one]; rfl
  have h := A97N01.add_pay N (full N) (live N)
  unfold A97N01.pay at h
  rw [hu] at h
  change _ + _ = bill N cut at h
  unfold credit
  linarith only [h]

theorem joint (hn : threshold ≤ N) (he : Even N) :
    (B b170 N:ℝ) + unused N 0.423 0.488 + credit N (rest N) + volume * densitySave N <
      2.853422408685369297693319611709945028 * H N := by
  linarith only [exact hn,credit_split hn,(A94N01.inner_approx hn he).2,
    full_price hn he,P13.hpos (above hn)]

theorem bad_bound (hn : threshold ≤ N) (he : Even N) :
    (B b170 N:ℝ) < 2.853422408685369297693319611709945028 * H N := by
  have h := A94N20.densitySave_nn hn he
  have hv : 0 ≤ volume := by norm_num [volume]
  linarith only [joint hn he,A100N15.unused_nn hn 0.423 0.488,
    credit_nn hn (show rest N ⊆ full N from sdiff_subset),mul_nonneg hv h]

#print axioms joint
#print axioms bad_bound


open A90N09 (edge)
open A90N09.Joint (radius)
open B90N03 (test)
open B90N03.Lower (lw)
open B95N08 (returns)
open A94N08 (tickets)
open A99N09 (singles)
open A93N08 (factors)

def lowBill (N : ℕ) (S : Rows) := ∑ x ∈ S, payment N (lw N) x
def highBill (N : ℕ) (S : Rows) := ∑ x ∈ S, payment N (weight N) x

theorem lower_rate (hn : threshold ≤ N) (he : Even N) :
    B90N03.Lower.mass N ≤ 6.737514120000000001 * CN N / log N := by
  rw [B90N03.Lower.mass_eq hn]
  refine (BL05.lower_density hn he (by norm_num : (0:ℝ) < 0.16666666666666666666)
    (radius N)).2.trans ?_
  apply (le_div_iff₀ (log_pos (B95N01.large hn))).mpr
  have h := BD10.density_upper hn he (by norm_num : (0.01:ℝ) ≤ 0.16666666666666666666)
    (by norm_num)
  linarith only [h,Sector.cn N]

theorem mid_width : width 0.423 0.488 ≤ 0.262460868275460985 := by
  have hl : log ((1-0.423)/0.423) ≤ 0.310470087461821592 := by
    have h := Real.sum_range_sub_log_div_le (x:=1-2*0.423) (by norm_num) 13
    norm_num [sum_range_succ] at h ⊢
    linarith only [(abs_le.mp h).2]
  have hu : 0.048009219186360607 ≤ log ((1-0.488)/0.488) := by
    have h := Real.sum_range_sub_log_div_le (x:=1-2*0.488) (by norm_num) 7
    norm_num [sum_range_succ] at h ⊢
    linarith only [(abs_le.mp h).1]
  unfold width
  linarith only [hl,hu]

lemma low_ap (hn : threshold ≤ N) (he : Even N) {a : ℝ} (ha : edge ≤ a) :
    |lowBill N (B95N01.box N a) - B90N03.Lower.mass N * (B95N01.box N a).card| ≤
      1e-12 * H N := by
  have ht : 0.166633 ≤ a := le_trans (by norm_num [edge]) ha
  have hs := Annulus94.support_sub hn (show 1/6 ≤ a from le_trans (by norm_num [edge]) ha)
  refine (Annulus94.lower_approx hn he hs hs (A88N05.band_above hn ht)).trans ?_
  have hc : 0 < CN N := by linarith only [Sector.cn N]
  have hl := log_pos (B95N01.large hn)
  have hv := (Nat.cast_le.mpr (card_le_card (A100N15.nested hn ha))).trans (B95N09.volume hn)
  have hp := mul_le_mul_of_nonneg_left hv
    (show 0 ≤ (1:ℝ)/10^12 * CN N / log N by positivity)
  rw [show (1:ℝ)/10^12 * CN N / log N * (B95N09.vol * ((N:ℝ)/log N)) =
      1/10^12 * B95N09.vol * H N by unfold H; ring] at hp
  unfold B95N09.vol at hp
  change (1:ℝ)/10^12 * CN N / log N * (B95N01.box N a).card + H N / 10^241 ≤ _
  linarith only [hp,P13.hpos (above hn)]

theorem mid_area (hn : threshold ≤ N) :
    ((mid N).card:ℝ) ≤ 0.524921736550921971 * ((N:ℝ)/log N) := by
  have h := A100N15.area_diff hn (a:=0.423) (b:=0.488)
    (by norm_num [edge]) (by norm_num) (by norm_num)
  have hs := congrArg (Nat.cast (R:=ℝ)) (card_sdiff_add_card_eq_card
    (A100N15.nested hn (a:=0.423) (b:=0.488) (by norm_num)))
  rw [Nat.cast_add] at hs
  change ((mid N).card:ℝ) + _ = _ at hs
  have ht : 0 ≤ (N:ℝ)/log N := div_nonneg (Nat.cast_nonneg _) (log_natCast_nonneg _)
  linarith only [hs,h,mul_le_mul_of_nonneg_right mid_width ht,ht]

theorem mid_low (hn : threshold ≤ N) (he : Even N) :
    lowBill N (mid N) / 2 < 1.768333805954379 * H N := by
  have h₁ := (abs_le.mp (low_ap hn he (a:=0.423) (by norm_num [edge]))).2
  have h₂ := (abs_le.mp (low_ap hn he (a:=0.488) (by norm_num [edge]))).1
  have hs := A100N15.nested hn (a:=0.423) (b:=0.488) (by norm_num)
  have h₃ := sum_sdiff (f:=payment N (lw N)) hs
  change lowBill N (mid N) + lowBill N (B95N01.box N 0.488) =
    lowBill N (B95N01.box N 0.423) at h₃
  have hc := congrArg (Nat.cast (R:=ℝ)) (card_sdiff_add_card_eq_card hs)
  rw [Nat.cast_add] at hc
  change ((mid N).card:ℝ) + _ = _ at hc
  rw [← hc] at h₁
  have hc' : 0 < CN N := by linarith only [Sector.cn N]
  have hl := log_pos (B95N01.large hn)
  have hm := mul_le_mul (lower_rate hn he) (mid_area hn) (Nat.cast_nonneg _) (by positivity)
  rw [show (6.737514120000000001:ℝ) * CN N / log N *
      (0.524921736550921971 * ((N:ℝ)/log N)) =
      6.737514120000000001 * 0.524921736550921971 * H N by unfold H; ring] at hm
  linarith only [hm,h₁,h₂,h₃,P13.hpos (above hn)]

theorem mid_high (hn : threshold ≤ N) (he : Even N) :
    highBill N (mid N) / 2 + width 0.423 0.488 * densitySave N <
      2.09968694620368789 * H N := by
  have h := A100N15.price_diff hn he (a:=0.423) (b:=0.488)
    (by norm_num [edge]) (by norm_num) (by norm_num)
  have hs := sum_sdiff (f:=payment N (weight N))
    (A100N15.nested hn (a:=0.423) (b:=0.488) (by norm_num))
  change highBill N (mid N) + bill N 0.488 = bill N 0.423 at hs
  unfold coeff A94N20.massCap A94N20.excCap at h
  have hp := P13.hpos (above hn)
  linarith only [h,hs,hp,mul_le_mul_of_nonneg_right mid_width hp.le]

#print axioms mid_low
#print axioms mid_high


open A94N08 (short)
attribute [local irreducible] Mertens52.start Mertens52.eps

/-- Only these two configurations may leave a singleton stop unmatched. -/
def isolated (k s : ℕ) : ℕ :=
  if (k = 2 ∧ s = 1) ∨ (k = 3 ∧ s = 2) then 1 else 0

theorem singles_bound (N : ℕ) (x : ℕ × ℕ) :
    (singles N x).card ≤ (factors N x).card - 1 := by
  by_cases h : (factors N x).Nonempty
  · let p := (factors N x).min' h
    simp only [singles,returns,dite_eq_left h]
    by_cases hw : Mertens52.start ≤ (factors N x).min' h
    case neg => simp [hw]
    simp only [ite_eq_left hw]
    let S := (factors N x).filter fun q ↦ ({q} : Finset ℕ) ∈ B95N08.stops (radius N) (factors N x) p
    have hs : S ⊆ (factors N x).erase p := by
      intro q hq
      obtain ⟨ht,_,_,_⟩ := mem_filter.mp (mem_filter.mp hq).2
      exact singleton_subset_iff.mp (mem_powerset.mp ht)
    exact (card_le_card hs).trans_eq (card_erase_of_mem (min'_mem _ h))
  · simp [singles,not_nonempty_iff_eq_empty.mp h]

lemma match_count (k s t : ℕ) (hs : s ≤ k-1)
    (hi : s*(k-2) + s*(k-1-s) ≤ 2*t) : s ≤ t + isolated k s := by
  by_cases h : 4 ≤ k
  · have hx := Nat.mul_le_mul_left s (show 2 ≤ k-2 by omega)
    omega
  have : k ≤ 3 := by omega
  interval_cases k <;> norm_num [isolated] at hs hi ⊢
  all_goals first | omega | (interval_cases s <;> norm_num at hi ⊢ <;> omega)

theorem match_singletons (N : ℕ) (x : ℕ × ℕ) :
    (singles N x).card ≤ (short N x).card +
      isolated (factors N x).card (singles N x).card :=
  match_count _ _ _ (singles_bound N x) (A100N09.incidence N x)

/-- Non-singleton lower stops, plus at most one isolated singleton. -/
def unmatched (N : ℕ) (x : ℕ × ℕ) : ℕ :=
  ((returns N x).card - (singles N x).card) +
    isolated (factors N x).card (singles N x).card

def longer (N : ℕ) (x : ℕ × ℕ) : ℕ := (tickets N x).card - (short N x).card

theorem row (hn : threshold ≤ N) {x : ℕ × ℕ} (hx : x ∈ B90N09.box N) :
    2 * test N x + longer N x ≤
      payment N (weight N) x + payment N (lw N) x + unmatched N x := by
  have ht : (short N x).card ≤ (tickets N x).card := by
    rw [A94N08.short_eq hn]
    exact card_le_card (filter_subset _ _)
  have h : (returns N x).card + longer N x ≤ (tickets N x).card + unmatched N x := by
    have := match_singletons N x
    unfold longer unmatched
    omega
  have hu := Nat.cast_le (α:=ℝ) |>.mpr h
  rw [Nat.cast_add,Nat.cast_add] at hu
  linarith only [hu,A99N09.low_exact hn hx,A94N08.pointwise hn hx]

def debt (N : ℕ) (S : Rows) := ∑ x ∈ S, (unmatched N x:ℝ)
def rebate (N : ℕ) (S : Rows) := ∑ x ∈ S, (longer N x:ℝ)
def roughRest (N : ℕ) (S : Rows) := ∑ x ∈ S \ live N, test N x

theorem tested (N : ℕ) (S : Rows) :
    roughRest N S + ((S ∩ live N).card:ℝ) = ∑ x ∈ S, test N x := by
  have h : (∑ x ∈ S ∩ live N, test N x) = ((S ∩ live N).card:ℝ) := by
    calc
      _ = ∑ _x ∈ S ∩ live N, (1:ℝ) := sum_congr rfl fun x hx ↦
        (mem_filter.mp (mem_inter.mp hx).2).2
      _ = _ := by simp
  have he : S \ (S ∩ live N) = S \ live N := by
    ext x
    simp only [mem_sdiff,mem_inter]
    tauto
  unfold roughRest
  rw [← h,← he,sum_sdiff (inter_subset_left : S ∩ live N ⊆ S)]

theorem double (hn : threshold ≤ N) {S : Rows} (hs : S ⊆ full N) :
    2 * (roughRest N S + ((S ∩ live N).card:ℝ)) + rebate N S ≤
      highBill N S + lowBill N S + debt N S := by
  have h := sum_le_sum (s:=S) fun x hx ↦ row hn (A94N01.inner_sub hn (hs hx))
  rw [sum_add_distrib,← mul_sum,sum_add_distrib,sum_add_distrib] at h
  rw [tested N S]
  exact h

theorem mid_transfer (hn : threshold ≤ N) :
    ((window N 0.423 0.488).card:ℝ) ≤ ((mid N ∩ live N).card:ℝ)/2 + A93N10.defect N := by
  have h := A100N15.local_charge hn (a:=0.423) (b:=0.488) (by norm_num)
  have hs := sum_sdiff (f:=payment N (weight N))
    (A100N15.nested hn (a:=0.423) (b:=0.488) (by norm_num))
  change highBill N (mid N) + bill N 0.488 = bill N 0.423 at hs
  have ht := A97N01.add_pay N (mid N) (live N)
  have hu : A97N01.pay N (mid N ∩ live N) = ((mid N ∩ live N).card:ℝ) := by
    unfold A97N01.pay
    calc
      _ = ∑ _x ∈ mid N ∩ live N, (1:ℝ) := by
        refine sum_congr rfl fun x hx ↦ ?_
        obtain ⟨hg,hr⟩ := mem_filter.mp (mem_inter.mp hx).2
        exact (A95N08.prime_equal hn hg).trans hr
      _ = _ := by simp
  rw [hu] at ht
  change highBill N (mid N \ live N) + _ = highBill N (mid N) at ht
  change _ + highBill N (mid N \ live N)/2 ≤ _ at h
  linarith only [hs,h,ht]

theorem middle_double (hn : threshold ≤ N) (he : Even N) :
    ((window N 0.423 0.488).card:ℝ) + roughRest N (mid N)/2 +
      rebate N (mid N)/4 + width 0.423 0.488 * densitySave N / 2 <
      1.934010376079034 * H N + debt N (mid N)/4 := by
  linarith only [mid_low hn he,mid_high hn he,double hn (mid_sub hn),mid_transfer hn,
    (A93N10.defect_bounds hn).2,P13.hpos (above hn)]

#print axioms match_singletons
#print axioms middle_double


open A100N15 (wings span returned covered)
open A90N13 (badRows)

/-- Re-evaluate the two original wings, retaining exactly the old refund. -/
theorem span_bound : span wings ≤ 0.094216932810210178084668 := by
  have hl : 0.310470087461821591865134 ≤ log ((1-0.423)/0.423) := by
    have h := Real.sum_range_sub_log_div_le (x:=1-2*0.423) (by norm_num) 16
    norm_num [sum_range_succ] at h ⊢
    linarith only [(abs_le.mp h).1]
  have hu : log ((1-0.488)/0.488) ≤ 0.048009219186360607752004 := by
    have h := Real.sum_range_sub_log_div_le (x:=1-2*0.488) (by norm_num) 9
    norm_num [sum_range_succ] at h ⊢
    linarith only [(abs_le.mp h).2]
  have h₀ : log ((1-0.5)/0.5) = 0 := by norm_num
  have hn : (edge,(0.423:ℝ)) ∉ ({(0.488,0.5)} : A100N15.Family) := by norm_num [edge]
  rw [span,wings,sum_insert hn,sum_singleton]
  unfold width
  dsimp only
  linarith only [hl,hu,h₀,A93N08.edge_log]

theorem two_wings (hn : threshold ≤ N) (he : Even N) :
    (B b170 N:ℝ) - (window N 0.423 0.488).card + returned N wings +
      span wings * densitySave N < 0.75373546248168142471 * H N := by
  have h := Nat.cast_le (α:=ℝ) |>.mpr
    ((card_le_card (A100N15.wings_sub N)).trans (card_union_le _ _))
  rw [Nat.cast_add] at h
  have hs := congrArg (Nat.cast (R:=ℝ)) (card_sdiff_add_card_eq_card
    (show window N 0.423 0.488 ⊆ badRows N from filter_subset _ _))
  rw [Nat.cast_add] at hs
  change _ + _ = (B b170 N:ℝ) at hs
  have hc := A100N15.cover_bound hn he wings A100N15.legal
  have hk : wings.card = 2 := by norm_num [wings,edge]
  rw [hk,Nat.cast_ofNat] at hc
  unfold coeff A94N20.massCap A94N20.excCap at hc
  have hp := P13.hpos (above hn)
  linarith only [h,hs,hc,hp,A100N15.off_range hn,mul_le_mul_of_nonneg_right span_bound hp.le]

theorem forced_middle (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N + 0.01312096814894172322598 * H N + Gap100.reward N <
      (D b170 N:ℝ) + (window N 0.423 0.488).card := by
  have h := A100N20.chen hn he
  rw [P01.split b170,Nat.cast_add] at h
  unfold Gap100.reward
  linarith only [h,two_wings hn he]

theorem joint_middle (hn : threshold ≤ N) (he : Even N) :
    (B b170 N:ℝ) + returned N wings + roughRest N (mid N)/2 +
      rebate N (mid N)/4 + (span wings + width 0.423 0.488/2) * densitySave N <
      2.68774583856071542471 * H N + debt N (mid N)/4 := by
  linarith only [middle_double hn he,two_wings hn he]

theorem full_low (hn : threshold ≤ N) (he : Even N) :
    lowBill N (full N)/2 < 2.403121721105761 * H N := by
  have h := (abs_le.mp (low_ap hn he (a:=cut) (by norm_num [edge,cut]))).2
  have hc : 0 < CN N := by linarith only [Sector.cn N]
  have hl := log_pos (B95N01.large hn)
  have hm := mul_le_mul (lower_rate hn he) (area hn) (Nat.cast_nonneg _) (by positivity)
  rw [show (6.737514120000000001:ℝ) * CN N / log N *
      (2*volume * ((N:ℝ)/log N)) =
      6.737514120000000001 * 2 * volume * H N by unfold H; ring] at hm
  unfold volume full at hm
  unfold full
  linarith only [hm,h,P13.hpos (above hn)]

theorem full_double (hn : threshold ≤ N) (he : Even N) :
    (B b170 N:ℝ) + roughRest N (full N)/2 + rebate N (full N)/4 +
      volume * densitySave N/2 <
      2.62827206489556515 * H N + debt N (full N)/4 := by
  have h := double hn (S:=full N) (Subset.refl _)
  rw [inter_comm] at h
  change 2 * (roughRest N (full N) + A94N01.innerMass N) + rebate N (full N) ≤
    bill N cut + lowBill N (full N) + debt N (full N) at h
  linarith only [h,(A94N01.inner_approx hn he).2,full_low hn he,full_price hn he,
    P13.hpos (above hn)]

#print axioms two_wings
#print axioms forced_middle
#print axioms joint_middle
#print axioms full_double


/-- Each matched singleton occupies a lower stop and a separate upper ticket. -/
def matched (N : ℕ) (x : ℕ × ℕ) :=
  (singles N x).card - isolated (factors N x).card (singles N x).card

theorem occupation (hn : threshold ≤ N) (x : ℕ × ℕ) :
    unmatched N x + longer N x + 2 * matched N x ≤
      (returns N x).card + (tickets N x).card := by
  have hs : (singles N x).card ≤ (returns N x).card := by
    apply card_le_card_of_injOn (fun q ↦ ({q} : Finset ℕ))
    · exact fun _ h ↦ (mem_filter.mp h).2
    intro a _ b _ hab
    simpa using hab
  have ht : (short N x).card ≤ (tickets N x).card := by
    rw [A94N08.short_eq hn]
    exact card_le_card (filter_subset _ _)
  have hi : isolated (factors N x).card (singles N x).card ≤ (singles N x).card := by
    unfold isolated
    split <;> omega
  have hm := match_singletons N x
  unfold unmatched longer matched
  omega

def pairs (N : ℕ) (S : Rows) := ∑ x ∈ S, (matched N x:ℝ)

theorem capacity (hn : threshold ≤ N) {S : Rows} (hs : S ⊆ full N) :
    debt N S + rebate N S + 2 * pairs N S ≤ highBill N S - lowBill N S := by
  have h := sum_le_sum (s:=S) (fun x hx ↦ show
      (unmatched N x:ℝ) + longer N x + 2 * matched N x ≤
        payment N (weight N) x - payment N (lw N) x from by
    have ht := Nat.cast_le (α:=ℝ) |>.mpr (occupation hn x)
    push_cast at ht
    have hh := A94N01.inner_sub hn (hs hx)
    linarith only [ht,A99N09.low_exact hn hh,A94N08.pointwise hn hh])
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,sum_sub_distrib] at h
  exact h

theorem mid_gap (hn : threshold ≤ N) (he : Even N) :
    highBill N (mid N) - lowBill N (mid N) < 1.288590477009 * H N := by
  have h₁ := (abs_le.mp (low_ap hn he (a:=0.423) (by norm_num [edge]))).1
  have h₂ := (abs_le.mp (low_ap hn he (a:=0.488) (by norm_num [edge]))).2
  have hs := A100N15.nested hn (a:=0.423) (b:=0.488) (by norm_num)
  have h₃ := sum_sdiff (f:=payment N (lw N)) hs
  change lowBill N (mid N) + lowBill N (B95N01.box N 0.488) =
    lowBill N (B95N01.box N 0.423) at h₃
  have hc := congrArg (Nat.cast (R:=ℝ)) (card_sdiff_add_card_eq_card hs)
  rw [Nat.cast_add] at hc
  change ((mid N).card:ℝ) + _ = _ at hc
  rw [← hc] at h₁
  have hu : highBill N (mid N) ≤
      B95N20.rate N * (mid N).card + 1e-36 * H N := by
    have h₄ := (abs_le.mp (B95N01.approx hn he (b:=0.423) (by norm_num))).2
    have h₅ := (abs_le.mp (B95N01.approx hn he (b:=0.488) (by norm_num))).1
    rw [← hc] at h₄
    have hb := sum_sdiff (f:=payment N (weight N)) hs
    change highBill N (mid N) + bill N 0.488 = bill N 0.423 at hb
    have hcn : 0 < CN N := by linarith only [Sector.cn N]
    have hln := log_pos (B95N01.large hn)
    have heps : 0 ≤ Annulus94.epsilon N := by unfold Annulus94.epsilon; positivity
    have hex := mul_le_mul_of_nonneg_left
      ((Nat.cast_le.mpr (card_le_card (A100N15.nested hn (a:=edge) (b:=0.488)
        (by norm_num [edge])))).trans (B95N09.volume hn)) heps
    rw [show Annulus94.epsilon N * (B95N09.vol * ((N:ℝ)/log N)) =
      8.000000000000000015 * (1/10^40) * B95N09.vol * H N by
        unfold Annulus94.epsilon H; ring] at hex
    unfold B95N09.vol at hex
    unfold B95N20.rate
    linarith only [h₄,h₅,hb,hex,P13.hpos (above hn)]
  have hcn : 0 < CN N := by linarith only [Sector.cn N]
  have hl := log_pos (B95N01.large hn)
  have hr : B95N20.rate N - B90N03.Lower.mass N ≤
      2.454824000000000001 * CN N / log N := by
    unfold B95N20.rate Annulus94.epsilon
    have h := A93N08.density_bound hn he
    have h' := B90N03.Lower.mass_floor hn he
    simp only [mul_div_assoc] at h h' ⊢
    linarith only [h,h',div_nonneg hcn.le hl.le]
  have h₆ := mul_le_mul hr (mid_area hn) (Nat.cast_nonneg _) (by positivity)
  rw [show (2.454824000000000001:ℝ) * CN N / log N *
      (0.524921736550921971 * ((N:ℝ)/log N)) =
      2.454824000000000001 * 0.524921736550921971 * H N by unfold H; ring] at h₆
  linarith only [hu,h₁,h₂,h₃,h₆,P13.hpos (above hn)]

theorem mid_capacity (hn : threshold ≤ N) (he : Even N) :
    debt N (mid N) + rebate N (mid N) + 2 * pairs N (mid N) <
      1.288590477009 * H N :=
  (capacity hn (mid_sub hn)).trans_lt (mid_gap hn he)

#print axioms mid_capacity


theorem matched_credit (hn : threshold ≤ N) :
    (roughRest N (mid N) + pairs N (mid N) + rebate N (mid N))/2 ≤
      unused N 0.423 0.488 := by
  have h := sum_le_sum (s:=mid N) (fun x hx ↦ show
      test N x + matched N x + longer N x ≤ payment N (weight N) x from by
    have ht : (short N x).card ≤ (tickets N x).card := by
      rw [A94N08.short_eq hn]
      exact card_le_card (filter_subset _ _)
    have hm := match_singletons N x
    have h₀ : matched N x + longer N x ≤ (tickets N x).card := by
      unfold matched longer
      omega
    have h₁ := Nat.cast_le (α:=ℝ) |>.mpr h₀
    rw [Nat.cast_add] at h₁
    linarith only [h₁,A94N08.pointwise hn (A94N01.inner_sub hn (mid_sub hn hx))])
  rw [sum_add_distrib,sum_add_distrib,← tested] at h
  have ht := A97N01.add_pay N (mid N) (live N)
  have hu : A97N01.pay N (mid N ∩ live N) = ((mid N ∩ live N).card:ℝ) := by
    unfold A97N01.pay
    calc
      _ = ∑ _x ∈ mid N ∩ live N, (1:ℝ) := by
        refine sum_congr rfl fun x hx ↦ ?_
        obtain ⟨hg,hr⟩ := mem_filter.mp (mem_inter.mp hx).2
        exact (A95N08.prime_equal hn hg).trans hr
      _ = _ := by simp
  rw [hu] at ht
  unfold A97N01.pay at ht
  unfold pairs rebate
  change _ ≤ (∑ x ∈ mid N \ live N, payment N (weight N) x)/2
  linarith only [h,ht]

theorem direct (hn : threshold ≤ N) (he : Even N) :
    (B b170 N:ℝ) + (roughRest N (mid N) + pairs N (mid N) + rebate N (mid N))/2 +
      credit N (rest N) + volume * densitySave N <
      2.853422408685369297693319611709945028 * H N := by
  linarith only [matched_credit hn,joint hn he]

#print axioms direct
end Article169.A101N15
