import A92N10

/-! Prefix cells meeting the lower endpoint for the second factor have
triangular support. Keep the resulting saving in the pointwise debit. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 6500000
open scoped Classical
namespace Article169.A93N05
open Finset Real
open V04 (size)
open C86N05 (strip W strip_mass mulPair partners)
open A88N15 (products mem_products area accumulate unit unit_eq unit_nonneg volume)
open A90N04.Ordered.Grid (X Z x z cell price)
open B90N10.Prefix (billW quote grid_cover no_cell)
open private Article169.A90N04.Ordered.Grid.x_bounds
  Article169.A90N04.Ordered.Grid.z_bounds
  Article169.A90N04.Ordered.Grid.rounded
  Article169.A90N04.Ordered.Grid.partner_scaled from A90N04
open private Article169.B90N10.Prefix.unit_scaled from B90N10
open private Article169.A88N04.falling Article169.A88N04.rising from A88N04
open private Article169.A88N15.sum_acc from A88N15
open private Article169.C86N05.image_le from C86N05
variable {N i j m : ℕ}

def diagonal := accumulate (fun i => quote i (i+6)) 236

theorem diag_value : diagonal = 13103960 := by decide +kernel

private theorem triangle (hn : threshold ≤ N) (hi : i < 236) :
    x i * (z (i+6)-x i) * (∑ m ∈ cell N i (i+6), (m:ℝ)⁻¹) ≤
      0.500000001 * area (x i) (x (i+1)) (z (i+6)) (z (i+6+1)) := by
  obtain ⟨hl,hlu,hu⟩ := Article169.A90N04.Ordered.Grid.x_bounds hi
  have ha : z (i+6) = x i + 0.16675 := by unfold x z X Z; push_cast; ring
  have hb : z (i+6+1) = x (i+1) + 0.16675 := by unfold x z X Z; push_cast; ring
  have hx : x (i+1) - x i = 0.000125 := by unfold x X; push_cast; ring
  have hpos : 0 ≤ x i * (z (i+6)-x i) := mul_nonneg (by linarith) (by linarith)
  refine le_trans (mul_le_mul_of_nonneg_left
    (Article169.C86N05.image_le (A88N15.box N (x i) (x (i+1)) (z (i+6)) (z (i+6+1))) mulPair) hpos) ?_
  rw [mul_sum]
  refine le_trans (b := ∑ t ∈ A88N15.box N (x i) (x (i+1)) (z (i+6)) (z (i+6+1)),
    W N t.1 * W N t.2) (sum_le_sum ?_) ?_
  · intro t ht
    obtain ⟨hr,hs⟩ := mem_sigma.mp ht
    have h := mul_le_mul (mem_filter.mp hr).2.1 (mem_filter.mp hs).2.1
      (by norm_num) (by linarith [(mem_filter.mp hr).2.1])
    rw [ha,add_sub_cancel_left,mulPair,Nat.cast_mul,W,W,div_mul_div_comm,← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right h (by positivity)
  rw [A88N15.box,sum_sigma]
  have hm := Article169.A88N04.falling hn (by linarith : 0.1 ≤ x i) hlu
    (Subset.refl (strip N (x i) (x (i+1))))
  have hw := strip_mass hn (by linarith : 0.10 ≤ x i) hlu
  refine le_trans (b := ∑ r ∈ strip N (x i) (x (i+1)),
    (W N r * (x (i+1)-size N r) + W N r * (1/10^14))) (sum_le_sum ?_) ?_
  · intro r hr
    simp only [← mul_sum,← mul_add]
    obtain ⟨_,hrl,hru⟩ := mem_filter.mp hr
    apply mul_le_mul_of_nonneg_left _ (show 0 ≤ W N r from
      div_nonneg (by linarith) (Nat.cast_nonneg _))
    have sub : A88N15.side N (z (i+6)) (z (i+6+1)) r ⊆
        strip N 0.16675 (z (i+6+1)-size N r) := by
      intro s hs
      obtain ⟨hs,hlo,_⟩ := mem_filter.mp hs
      exact mem_filter.mpr ⟨(mem_filter.mp hs).1,hlo,(mem_filter.mp hs).2.2⟩
    refine (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => A88N10.W_nn _ _)).trans ?_
    refine (strip_mass hn (by norm_num : (0.10:ℝ) ≤ 0.16675)
      (by linarith : 0.16675 ≤ z (i+6+1)-size N r)).trans_eq ?_
    rw [hb]; ring
  rw [sum_add_distrib,← sum_mul]
  unfold A88N04.eps at hm
  rw [area,ha,hb,show x (i+1) + 0.16675 - (x i + 0.16675) = x (i+1)-x i by ring,hx]
  rw [hx] at hm hw
  linarith only [hm,hw]

#print axioms triangle
#print axioms diag_value

open Prefix88 (active)
open B89N07 (rate coeff)
open Cut87 (bill)
open A88N04 (three)
open Reduce88 (survivor)
open A90N14 (prefixCredit)
open Close86 (gap)
open A92N10 (floorThree removed debit)

private theorem image_weight (u : Finset (Σ _ : ℕ, ℕ)) (f : ℕ → ℝ) (hf : ∀ m, 0 ≤ f m) :
    (∑ m ∈ u.image mulPair, f m) ≤ ∑ t ∈ u, f (mulPair t) := by
  induction u using Finset.induction_on with
  | empty => simp
  | @insert t u ht ih =>
    rw [image_insert,sum_insert ht]
    by_cases h : mulPair t ∈ u.image mulPair
    · rw [insert_eq_of_mem h]
      exact ih.trans (le_add_of_nonneg_left (hf _))
    rw [sum_insert h]
    exact add_le_add le_rfl ih

private theorem weighted (hn : threshold ≤ N) (hi : i < 236) (hj : j < 632)
    (_hc : ¬ j < i+6) :
    x i * (z j-x i) * (∑ m ∈ cell N i j, unit N m * (m:ℝ)⁻¹) ≤
      (z (j+1)-x i-0.1165-0.00012499999999) *
        area (x i) (x (i+1)) (z j) (z (j+1)) := by
  obtain ⟨hl,hlu,hu⟩ := Article169.A90N04.Ordered.Grid.x_bounds hi
  obtain ⟨ha,hab,_⟩ := Article169.A90N04.Ordered.Grid.z_bounds (show j < 2372 by omega)
  have hx : x (i+1) - x i = 0.000125 := by unfold x X; push_cast; ring
  have hz : z (j+1) - z j = 0.000125 := by unfold z Z; push_cast; ring
  have hpos : 0 ≤ x i * (z j-x i) := mul_nonneg (by linarith) (by linarith)
  let B := A88N15.box N (x i) (x (i+1)) (z j) (z (j+1))
  refine le_trans (mul_le_mul_of_nonneg_left
    (image_weight B (fun m => unit N m * (m:ℝ)⁻¹)
      (fun m => mul_nonneg (unit_nonneg N m) (by positivity))) hpos) ?_
  rw [mul_sum]
  refine le_trans (b := ∑ t ∈ B,
    W N t.1 * (W N t.2 * (size N t.2 - 0.1165))) (sum_le_sum ?_) ?_
  · intro t ht
    obtain ⟨hr,hs⟩ := mem_sigma.mp ht
    have h1 := (mem_filter.mp hr).2.1
    have h2 := (mem_filter.mp hs).2.1
    have h3 := (mem_filter.mp (mem_filter.mp hs).1).2.1
    have pr := (mem_filter.mp (mem_filter.mp hr).1).2
    have ps := (mem_filter.mp (mem_filter.mp (mem_filter.mp hs).1).1).2
    have hrs : t.1 < t.2 := by
      by_contra! h
      have hh := div_le_div_of_nonneg_right (log_le_log (Nat.cast_pos.mpr ps.pos)
        (Nat.cast_le.mpr h)) (log_natCast_nonneg N)
      change size N t.2 ≤ size N t.1 at hh
      linarith only [hh,h2,(mem_filter.mp hr).2.2,hu]
    have h : x i * (z j-x i) ≤ size N t.1 * size N t.2 := by
      have h4 : x i ≤ size N t.2 := by linarith only [h2,hlu,hu]
      have h5 : 0 ≤ x i := by linarith
      linarith only [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h4),
        mul_le_mul_of_nonneg_left h3 h5]
    have hU : unit N (mulPair t) ≤ size N t.2 - 0.1165 := by
      rw [mulPair,unit_eq pr ps hrs]
      exact min_le_of_right_le (max_le (by linarith) le_rfl)
    have hm : x i * (z j-x i) * ((mulPair t):ℝ)⁻¹ ≤ W N t.1 * W N t.2 := by
      rw [mulPair,Nat.cast_mul,W,W,div_mul_div_comm,← div_eq_mul_inv]
      exact div_le_div_of_nonneg_right h (by positivity)
    rw [mul_left_comm, mul_comm (W N t.2),mul_left_comm (W N t.1)]
    exact mul_le_mul hU hm (by positivity) (by linarith)
  let d : ℝ := 0.00012500000001
  unfold B
  rw [A88N15.box,sum_sigma]
  refine le_trans (b := ∑ r ∈ strip N (x i) (x (i+1)),
      (W N r * ((z j - x (i+1) - 0.1165) * d + d^2/2) +
      W N r * (x (i+1)-size N r) * d)) (sum_le_sum ?_) ?_
  · intro r hr
    obtain ⟨_,hrl,hru⟩ := mem_filter.mp hr
    let S := A88N15.side N (z j) (z (j+1)) r
    have hs : S ⊆ strip N (z j-size N r) (z (j+1)-size N r) := filter_subset _ _
    have ht : 0.1 ≤ z j-size N r := by linarith
    have hl' := sub_le_sub_right hab (size N r)
    have hm := Article169.A88N04.rising hn ht hl' hs
    have hw := (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => A88N10.W_nn _ _)).trans
      (strip_mass hn (by linarith : 0.10 ≤ z j-size N r) hl')
    have eq : z (j+1)-size N r-(z j-size N r)+1/10^14 = d := by unfold d; linarith
    unfold A88N04.eps at hm
    rw [eq] at hw hm
    have h : (∑ s ∈ S, W N s * (size N s - 0.1165)) ≤
        d^2/2 + d * (z j-size N r-0.1165) := by
      refine le_trans ?_ (add_le_add hm (mul_le_mul_of_nonneg_right hw (by linarith : 0 ≤ z j-size N r-0.1165)))
      rw [sum_mul,← sum_add_distrib]
      exact le_of_eq (sum_congr rfl fun _ _ => by ring)
    simp only [← mul_sum]
    refine (mul_le_mul_of_nonneg_left h (A88N10.W_nn N r)).trans_eq ?_
    ring
  have hm := Article169.A88N04.falling hn (by linarith : 0.1 ≤ x i) hlu
    (Subset.refl (strip N (x i) (x (i+1))))
  have hw := strip_mass hn (by linarith : 0.10 ≤ x i) hlu
  unfold A88N04.eps at hm
  have eq : x (i+1)-x i+1/10^14 = d := by unfold d; linarith
  rw [eq] at hm hw
  rw [sum_add_distrib,← sum_mul,← sum_mul,area,eq,hz]
  have hd : 0 ≤ d := by unfold d; norm_num
  refine (add_le_add (mul_le_mul_of_nonneg_right hw
    (add_nonneg (mul_nonneg (by linarith : 0 ≤ z j - x (i+1) - 0.1165) hd) (by positivity : 0 ≤ d^2/2))) (mul_le_mul_of_nonneg_right hm hd)).trans_eq ?_
  unfold d
  linarith only [hx,hz]

private theorem scale_weight (hi : i < 236) (hj : j < 632) (hc : ¬ j < i+6) :
    1.00002 * (z (j+1)-x i-0.1165-0.00012499999999) ≤
      0.999028 * ((billW i j:ℝ)/1000000) := by
  have hw : (Z (j+1)-X i-116500) * 1000020 ≤ 1000000 * billW i j := by
    unfold billW
    rw [min_eq_left (by unfold Z X; omega)]
    exact (Nat.lt_mul_div_succ _ (by decide : 0 < 1000000)).le
  have h := (Nat.cast_le (α:=ℝ)).mpr hw
  rw [Nat.cast_mul,Nat.cast_sub (by unfold Z X; omega : 116500 ≤ Z (j+1)-X i),
    Nat.cast_sub (by unfold Z X; omega : X i ≤ Z (j+1))] at h
  push_cast at h
  have hh : (Z (j+1):ℝ) ≤ (X i:ℝ) + 245000 := by
    exact_mod_cast (show Z (j+1) ≤ X i + 245000 by unfold X Z; omega)
  unfold z x
  linarith only [h,hh]

def factor (i j : ℕ) : ℝ := if j = i+6 then 0.500000001 else 0.999028

private theorem local_bound (hn : threshold ≤ N) (hi : i < 236) (hj : j < 632)
    (hc : ¬ j < i+6) :
    ∑ m ∈ cell N i j, unit N m * ((partners N m).card:ℝ) ≤
      factor i j * (price billW i j:ℝ) / 10^12 * ((N:ℝ)/log N) := by
  have hd : 0 ≤ (N:ℝ)/log N := div_nonneg (Nat.cast_nonneg _) (log_natCast_nonneg _)
  have hj' : j < 2372 := by omega
  obtain ⟨hl,hlu,hu⟩ := Article169.A90N04.Ordered.Grid.x_bounds hi
  obtain ⟨ha,hab,hb⟩ := Article169.A90N04.Ordered.Grid.z_bounds hj'
  have hM : x i * (z j-x i) * (∑ m ∈ cell N i j, unit N m * (m:ℝ)⁻¹) * 1.00002 ≤
      factor i j * ((billW i j:ℝ)/1000000) * area (x i) (x (i+1)) (z j) (z (j+1)) := by
    unfold factor
    split
    · subst j
      have ht := triangle hn hi
      have hq := sum_le_sum (s:=cell N i (i+6)) (fun m hm =>
        mul_le_mul_of_nonneg_right (Article169.B90N10.Prefix.unit_scaled hi hm)
          (show 0 ≤ (m:ℝ)⁻¹ by positivity))
      simp only [mul_right_comm _ (1.00002:ℝ) _,← sum_mul,← mul_sum] at hq
      have hpos : 0 ≤ x i * (z (i+6)-x i) := mul_nonneg (by linarith) (by linarith)
      linarith only [mul_le_mul_of_nonneg_left hq hpos,
        mul_le_mul_of_nonneg_right ht (show 0 ≤ (billW i (i+6):ℝ)/1000000 by positivity)]
    have har : 0 ≤ area (x i) (x (i+1)) (z j) (z (j+1)) := by
      unfold area
      exact mul_nonneg (by linarith) (by linarith)
    linarith only [weighted hn hi hj hc,mul_le_mul_of_nonneg_right (scale_weight hi hj hc) har]
  have hq := sum_le_sum (s:=cell N i j) (fun m hm =>
    show (1-z (j+1)) * (unit N m * ((partners N m).card:ℝ)) ≤
      (1.00002 * ((N:ℝ)/log N)) * (unit N m * (m:ℝ)⁻¹) from by
      linarith only [mul_le_mul_of_nonneg_left
        (Article169.A90N04.Ordered.Grid.partner_scaled hn hj' hm) (unit_nonneg N m)])
  rw [← mul_sum,← mul_sum] at hq
  have hr := Article169.A90N04.Ordered.Grid.rounded (w:=billW) hi hj'
    (by unfold X Z; omega)
  have hx : 0 < x i * (z j-x i) := mul_pos (by linarith) (by linarith)
  have hz : 0 < 1-z (j+1) := by linarith
  have hf : 0 ≤ factor i j := by unfold factor; split <;> norm_num
  apply le_of_mul_le_mul_left _ (mul_pos hx hz)
  linarith only [mul_le_mul_of_nonneg_left hq hx.le,
    mul_le_mul_of_nonneg_right hr (mul_nonneg hf hd),
    mul_le_mul_of_nonneg_right hM hd]

private theorem grid_sum :
    (∑ i ∈ range 236, ∑ j ∈ range 632, factor i j * (quote i j:ℝ)) =
      9589771891.377295960 := by
  have h (i : ℕ) (hi : i ∈ range 236) :
      (∑ j ∈ range 632, factor i j * (quote i j:ℝ)) =
        0.999028 * (accumulate (quote i) 632:ℝ) - (0.999028 - 0.500000001) * (quote i (i+6):ℝ) := by
    have hm : i+6 ∈ range 632 := mem_range.mpr (by have := mem_range.mp hi; omega)
    have eq : (∑ j ∈ range 632, if j = i+6 then
        (0.999028 - 0.500000001) * (quote i j:ℝ) else 0) =
        (0.999028 - 0.500000001) * (quote i (i+6):ℝ) := by
      rw [sum_eq_single_of_mem (i+6) hm (by intro j _ hj; simp only [ite_eq_right hj]),ite_eq_left rfl]
    rw [← Article169.A88N15.sum_acc, mul_sum,← eq,← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    unfold factor
    split <;> ring
  rw [sum_congr rfl h,sum_sub_distrib,← mul_sum,← mul_sum,
    Article169.A88N15.sum_acc,Article169.A88N15.sum_acc]
  change 0.999028 * (B90N10.Prefix.total:ℝ) - (0.999028 - 0.500000001) * (diagonal:ℝ) = _
  rw [B90N10.Prefix.numeric,diag_value]
  norm_num

theorem mass (hn : threshold ≤ N) (he : Even N) :
    volume N (active N 350000) ≤ 0.009589771891377295960 * ((N:ℝ)/log N) := by
  let f := fun m => unit N m * ((partners N m).card:ℝ)
  have h : ∀ i ∈ range 236, ∀ j ∈ range 632,
      ∑ m ∈ cell N i j, f m ≤ factor i j * (quote i j:ℝ)/10^12 * ((N:ℝ)/log N) := by
    intro i hi j hj
    by_cases hc : j < i+6
    · rw [no_cell hn he hc,quote,ite_eq_left hc,sum_empty]
      simp
    rw [quote,ite_eq_right hc]
    exact local_bound hn (mem_range.mp hi) (mem_range.mp hj) hc
  rw [A88N15.volume_eq]
  refine (grid_cover (N:=N) (f:=f) (fun m => mul_nonneg (unit_nonneg N m) (Nat.cast_nonneg _))).trans ?_
  have ha := sum_le_sum fun i hi => sum_le_sum (h i hi)
  simp only [← sum_mul,← sum_div] at ha
  rw [grid_sum] at ha
  exact ha.trans_eq (by norm_num)

#print axioms mass

theorem prepaid (hn : threshold ≤ N) (he : Even N) :
    bill N (Prefix88.cut N 350000) + B89N07.surplus N (active N 350000) ≤
      0.076733675333435722 * H N := by
  have hnn : 0 ≤ rate N := div_nonneg
    (mul_nonneg (by norm_num [coeff]) (by linarith only [Sector.cn N])) (log_natCast_nonneg N)
  have h := mul_le_mul_of_nonneg_left (mass hn he) hnn
  have hid (a : ℝ) : rate N * (a * ((N:ℝ)/log N)) = coeff * a * H N := by
    unfold rate H
    ring
  rw [hid] at h
  have ha : active N 350000 ⊆ A88N15.full N := filter_subset _ _
  unfold Prefix88.cut
  unfold coeff at h
  linarith only [h,B89N07.bill_surplus hn he (Band88.admissible hn ha),P13.hpos (above hn)]

theorem prefix_cut (hn : threshold ≤ N) (he : Even N) :
    bill N (A88N04.three N) + prefixCredit N ≤
      bill N (survivor N) + 0.076733675333435722 * H N := by
  have hs : Prefix88.cut N 350000 ⊆ B86N11.thin N :=
    Subset.trans (filter_subset _ _) (filter_subset _ _)
  have h : bill N (A88N04.three N) ≤ bill N (survivor N) + bill N (Prefix88.cut N 350000) :=
    Cut87.cut N _ _ hs
  unfold A90N14.prefixCredit
  linarith only [h,prepaid hn he]

def debit93 (N : ℕ) := min (0.076733675333435722 * H N - prefixCredit N)
    (0.1285 * (removed N).card)

theorem price_bound (hn : threshold ≤ N) (he : Even N) :
    bill N (removed N) ≤ debit93 N := by
  refine le_min ?_ (A92N10.prefix_cap hn)
  have h := (A92N10.exact_split N).1
  unfold Bill88.net at h
  linarith only [h,prefix_cut hn he]

theorem dominates (hn : threshold ≤ N) : debit93 N ≤ debit N :=
  min_le_min (by linarith only [P13.hpos (above hn)]) le_rfl

theorem sharp (hn : threshold ≤ N) (he : Even N) :
    floorThree N - debit93 N < Bill88.net N (survivor N) + 0.178 * gap N := by
  linarith only [A92N10.lower_three hn he,price_bound hn he,(A92N10.exact_split N).1]

/-- Strict improvement of the uniform branch, even when the count cap binds. -/
theorem gain (hn : threshold ≤ N) :
    0.097513355905906729 * H N + A90N12.bonus N + prefixCredit N <
      0.097513355905906729 * H N + A90N12.bonus N + prefixCredit N +
        0.000127033121672210 * H N ∧
    0.097513355905906729 * H N + A90N12.bonus N + prefixCredit N +
        0.000127033121672210 * H N ≤ floorThree N - debit93 N := by
  have h : 0.174374064361014661 * H N + A90N12.bonus N ≤ floorThree N := le_max_left _ _
  have d : debit93 N ≤ 0.076733675333435722 * H N - prefixCredit N := min_le_left _ _
  exact ⟨by linarith only [P13.hpos (above hn)],by linarith only [h,d]⟩

theorem improved (hn : threshold ≤ N) (he : Even N) :
    0.097640389027578939 * H N + A90N12.bonus N + prefixCredit N <
      Bill88.net N (survivor N) + 0.178 * gap N := by
  linarith only [(gain hn).2,sharp hn he]

theorem forced (hn : threshold ≤ N) (he : Even N)
    (hd : (D b170 N:ℝ) ≤ (3439258:ℝ)/10^12 * H N) :
    0.097640389027578939 * H N + A90N12.bonus N + prefixCredit N <
      Bill88.net N (survivor N) := by
  have hg : gap N ≤ 0 := sub_nonpos.mpr hd
  linarith only [hg,improved hn he]

/-- The two supports share the same signed debit. -/
theorem margin (hn : threshold ≤ N) (he : Even N) :
    floorThree N - debit93 N + Bill88.reserve N +
        28/69 * max (debit93 N - 0.109 * (removed N).card) 0 -
        (0.15 * (survivor N).card + 0.06515 * H N) <
      0.178 * ((D b170 N:ℝ) - (3439258:ℝ)/10^12 * H N) := by
  change _ < 0.178 * gap N
  have h1 := (le_max_left _ _).trans (A92N10.paid_lower N)
  have h2 := (le_max_right _ _).trans (A92N10.paid_lower N)
  rcases max_choice (debit93 N - 0.109 * (removed N).card) 0 with h|h <;>
    rw [h] <;> linarith only [A92N10.signed hn he,A92N10.lower_three hn he,
      (A92N10.exact_split N).1,price_bound hn he,h1,h2]

#print axioms price_bound
#print axioms dominates
#print axioms sharp
#print axioms gain
#print axioms improved
#print axioms forced
#print axioms margin
end Article169.A93N05
