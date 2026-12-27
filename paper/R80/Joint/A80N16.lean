import Close79

/-! Localize the adaptive strip to the unused orientation. Then change
the relative weights of the third and fourth moments on the fixed-price
branch only. All costs and all branches of the R79 maxima are retained. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 4200000
open scoped Classical
namespace Article169.A80N16
open Finset Sift Charge55 GoldbachBelowTwo.Sieve
open A79N16 (fee fee_nn orient orient_nn)
variable {N : ℕ}

section Strips
open Anchor57 (bag pairs)
open A79N08
open A78N03 (refund credit)
open A77N08 (jointFee)
open private Article169.BM15.discrepancy from Route57.M15
open private Article169.R70A13.bag_label from R70A13
open private Article169.A76N03.err from A76N03
open private Article169.A79N08.through216 Article169.A79N08.early_price
  Article169.A79N08.right_error from A79N08
open private Article169.A79N16.bag_card Article169.A79N16.strip_error from A79N16
variable {t : ℝ}

private abbrev lossAt (N i : ℕ) := Article169.A76N03.err N i

/-- The whole right strip, including the optional unused suffix, has
at most the discrepancy of the unused orientations. -/
theorem labels (hn : threshold ≤ N) (ht : Valid 0.1953125 t) :
    early N + err N 0.1953125 t ≤ orient N := by
  unfold early
  let S : Finset ℕ := {3,4,5,6,7,8,9,10,11}
  have hi (i : ℕ) (h : i ∈ S) : i < 16 ∧ i ≠ 0 := by
    simp only [S,mem_insert,mem_singleton] at h
    omega
  have h : (∑ i ∈ S, ∑ t ∈ bag N i, Article169.BM15.discrepancy N t) ≤ orient N := by
    unfold orient
    refine le_trans (b := ∑ i ∈ S, if i = 0 then (0:ℝ) else
      ∑ t ∈ bag N i, Article169.BM15.discrepancy N t) ?_ ?_
    · exact le_of_eq (sum_congr rfl fun i hj => (ite_eq_right (hi i hj).2).symm)
    · refine sum_le_sum_of_subset_of_nonneg (fun i h => mem_range.mpr (hi i h).1) ?_
      intro i _ _
      split
      · exact le_rfl
      · exact sum_nonneg fun _ _ => abs_nonneg _
  have heq (i : ℕ) (h : i ∈ S) :
      (∑ t ∈ bag N i, Article169.BM15.discrepancy N t) = lossAt N i := by
    rw [bag,sum_image (R70A01.pair_inj (hi i h).2)]
    rfl
  have h6 : A76N11.bandError N = lossAt N 6 := heq 6 (by simp [S])
  have h7 : B76N03.bandError N = lossAt N 7 := heq 7 (by simp [S])
  rw [sum_congr rfl heq] at h
  simp [S] at h
  rw [h6,h7]
  unfold lossAt at h
  have hr := Article169.A79N08.right_error hn ht
  linarith only [h,hr]

theorem orient_le (hn : threshold ≤ N) (he : Even N) :
    orient N ≤ 1.00000000000001 * A79N16.fee N 2 := by
  have hd : (↑(range 16) : Set ℕ).PairwiseDisjoint (bag N) := by
    intro i hi j hj hij
    refine disjoint_left.mpr fun t ht ht' ↦ hij ?_
    have a := Article169.R70A13.bag_label hn (mem_range.mp hi) ht
    have b := Article169.R70A13.bag_label hn (mem_range.mp hj) ht'
    simpa using a.symm.trans b
  have h : (∑ t ∈ (range 16).biUnion (bag N), Article169.BM15.discrepancy N t) ≤
      1.00000000000001 * A79N16.fee N 2 := by
    refine A79N16.localized (D := BE07.radius N) hn he (by norm_num [ordinary]) le_rfl ?_ ?_ ?_ true
    · intro t ht
      obtain ⟨i,hi,ht⟩ := mem_biUnion.mp ht
      exact ⟨[0,i],BM06.eligible hn (mem_range.mp hi) ht⟩
    · intro t ht
      obtain ⟨i,hi,ht⟩ := mem_biUnion.mp ht
      exact Article169.A79N16.bag_card hn (mem_range.mp hi) ht
    · intro t ht
      obtain ⟨i,hi,ht⟩ := mem_biUnion.mp ht
      exact BM15.support hn (mem_range.mp hi) ht
  rw [sum_biUnion hd] at h
  refine le_trans ?_ h
  unfold orient
  refine sum_le_sum fun i _ => ?_
  split
  · exact sum_nonneg fun _ _ => abs_nonneg _
  · exact le_rfl

open Next75A18 (tailFrom)
open Middle76 (charge region)
theorem reduced (hn : threshold ≤ N) (he : Even N) :
    Short76.cost N + refund N (B76N08.strip N) +
      max 0 (A77N03.Left.base N - 0.076584186333421 * H N) ≤
       Middle76.charge N + 0.46288820800873 * H N + 0.123 * A79N16.fee N 2 +
       earlyPrice N + 409/566 * B76N08.error N := by
  have h : Panel74.tail N = Next75A01.joint N 0.1345 + Next75A18.tailFrom N 0.1345 := by
    unfold Panel74.tail
    rw [← sum_filter_add_sum_filter_not _ (fun x => V04.size N x.2 < 0.1345),
      filter_filter,filter_filter]
    refine congrArg (fun t : ℝ ↦ Next75A01.joint N 0.1345 + t) ?_
    refine sum_congr ?_ (fun _ _ => rfl)
    ext x
    simp only [mem_filter]
    exact ⟨fun h => ⟨h.1,h.2.2⟩, fun h => ⟨h.1,by linarith only [h.2],h.2⟩⟩
  have hx : Next75A18.tailFrom N 0.216 ≤
      (∑ x ∈ region N, Panel74.residue N x * BP03.orderedActual N x) +
        Side75A05.highTail N 0.55249 := by
    unfold Next75A18.tailFrom region
    rw [← sum_filter_add_sum_filter_not _ (fun x => R70A01.level N x < 0.55249),
      filter_filter]
    refine add_le_add le_rfl ?_
    unfold Side75A05.highTail
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ =>
      mul_nonneg (le_max_left _ _) (Nat.cast_nonneg _))
    intro x hx
    obtain ⟨ha,hb⟩ := mem_filter.mp hx
    obtain ⟨hc,hd⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hc,by linarith only [hd]⟩,hb⟩
  unfold Short76.cost Count75.cost Reduction74.cost Middle76.charge
  linarith only [h,hx,A79N16.inner_price hn he,Article169.A79N08.through216 hn he,B76N05.corner hn he,fee_nn N 2]


/-- Keep the signed adjustment in returned. Its common total-error
term is exactly 0.679000000000679, independent of the endpoint. -/
def stripBill (N : ℕ) := 0.123 * A79N16.fee N 2 + 0.7663 * orient N +
  0.679000000000679 * totalErr N

private theorem adaptive (hn : threshold ≤ N) (he : Even N) (hl : 0.216 ≤ t) (hu : t ≤ 0.22821) {c : ℝ}
    (hp : bill N 0.216 t ≤ c * H N + jointFee t * err N 0.216 t) :
    Short76.cost N + returned N + extra N t ≤ net N t + (0.46288820800873 + c) * H N +
      stripBill N := by
  have hs := labels hn (show Valid 0.1953125 0.22975 by norm_num [Valid])
  rw [A79N08.err,split_sum (by norm_num : (0.1953125:ℝ) ≤ 0.216) (by norm_num) N,
    split_sum hl (hu.trans (by norm_num)) N] at hs
  change early N + (B76N08.error N + (err N 0.216 t + err N t 0.22975)) ≤ _ at hs
  have hw : jointFee t ≤ 0.766 := by
    rw [jointFee,div_le_iff₀ (by norm_num)]
    linarith only [hu]
  have hn' := err_nn N 0.216 t
  have hm := mul_le_mul_of_nonneg_right hw hn'
  have hb : 0 ≤ B76N08.error N := sum_nonneg fun _ _ => abs_nonneg _
  unfold net returned stripBill
  linarith only [reduced hn he,hp,hm,hs,Article169.A79N08.early_price N,hb,early_nn N,hn',Band55.total_nonneg N,
    extra_bound hn he hl hu,err_nn N t 0.22975]

theorem adaptive_pair (hn : threshold ≤ N) (he : Even N) :
    Short76.cost N + credit N 0.222 + returned N + choice N ≤
      Pair77.rest N + 0.54340661260073 * H N + stripBill N := by
  have applyCut {t c : ℝ} (hl : 0.222 ≤ t) (hu : t ≤ 0.22821)
      (hp : bill N 0.216 t ≤ c * H N + jointFee t * err N 0.216 t) :
      increment N t c + extra N t ≤ Pair77.rest N + 0.54340661260073 * H N + stripBill N -
        (Short76.cost N + credit N 0.222 + returned N) := by
    have h := adaptive hn he (le_trans (by norm_num) hl) hu hp
    rw [net_split N (by norm_num : (0.216:ℝ) ≤ 0.222) hl,net_pair hn] at h
    unfold increment
    linarith only [h]
  rw [add_comm _ (choice N),← le_sub_iff_add_le]
  refine max_le ?_ (max_le (applyCut (by norm_num) (by norm_num) (bill_2235 hn he))
    (max_le (applyCut (by norm_num) (by norm_num) (bill_223612 hn he))
      (max_le (applyCut (by norm_num) (by norm_num) (bill_225 hn he))
        (max_le (applyCut (by norm_num) (by norm_num) (bill_22808 hn he))
          (applyCut (by norm_num) (by norm_num) (bill_22821 hn he))))))
  have h := adaptive hn he (by norm_num) (by norm_num) (bill_222 hn he)
  rw [net_pair hn] at h
  linarith only [h]

theorem adaptive_short (hn : threshold ≤ N) (he : Even N) :
    Short76.cost N + credit N 0.22808 + returned N + shortChoice N ≤
      Strip77.rest N + 0.62799290267073 * H N + stripBill N := by
  have h := net_split N (by norm_num : (0.216:ℝ) ≤ 0.222) (by norm_num : (0.222:ℝ) ≤ 0.22808)
  rw [net_pair hn,net_short hn] at h
  unfold shortChoice increment
  linarith only [h,adaptive_pair hn he]


theorem fixed_bill (hn : threshold ≤ N) (he : Even N) :
    stripBill N + 0.277 * orient N + 0.5 * A78N15.pairBudget N ≤
    0.846 * A79N16.fee N 2 + orient N + returned N := by
  have h := Article169.A79N16.strip_error hn he
    (show A77N08.Valid 0.222 by norm_num [A77N08.Valid])
  have ht : 0 ≤ A77N08.error N 0.222 := sum_nonneg fun _ _ => abs_nonneg _
  unfold stripBill returned
  linarith only [h,ht,orient_le hn he,A78N15.pairBudget_nn N,early_nn N,fee_nn N 2]

theorem moving_bill (hn : threshold ≤ N) (he : Even N) :
    stripBill N ≤ 0.89 * A79N16.fee N 2 + 0.679000000000679 * totalErr N := by
  unfold stripBill
  linarith only [orient_le hn he,fee_nn N 2]

end Strips

#print axioms labels
#print axioms adaptive_pair
#print axioms adaptive_short
#print axioms fixed_bill

section Tilt
open Anchor57 Base59 Duo55 R70A15
open Base60 (b off)
open BQ16 (countAt)
open B76N16 (demand)
open A78N16 (refund rebate)
open A77N16 (mixed incidence incidence_eq gap gap_bounds)
open Side75A15 (collisions)
open private Article169.A78N16.cover from A78N16
open private Article169.B76N16.sides Article169.B76N16.Y Article169.B76N16.d5
  Article169.B76N16.js Article169.B76N16.limits Article169.B76N16.paid
  Article169.B76N16.panel Article169.B76N16.actual Article169.B76N16.bounds
  Article169.B76N16.mass Article169.B76N16.revenue from B76N16
open private Article169.A76N16.pair11 Article169.A76N16.kept11
  Article169.A76N16.choose_cap from A76N16
open private Article169.R66A12.row Article169.R66A12.row_nonneg from R66A12
open private Article169.Incidence75.cap Article169.Incidence75.kept
  Article169.Incidence75.bound Article169.Incidence75.separate Article169.Incidence75.item
  Article169.Incidence75.price from Incidence75
open private Article169.R70A15.budget from R70A15
open private Article169.A77N16.margin Article169.A77N16.bonus_cap Article169.A77N16.w_max from A77N16
variable {p : ℕ}
local notation "sideSet" => Article169.B76N16.sides

/-- At k=4 the change vanishes for zero side hits. At k=5 four
side hits pay for the whole increment, including the dense exception. -/
def adjusted (k j v w u z : ℕ) : ℝ :=
  demand k j v w u z + 0.1007*(k.choose 4:ℝ) - 0.025175*(k.choose 3:ℝ)
    - 0.00629375*(k.choose 2:ℝ)*j

set_option maxHeartbeats 12000000 in
theorem finite {k j v w u z : ℕ} (hk : 2 ≤ k) (hb : 100*k+120*j ≤ 1148)
    (hc : v+w+u+z ≤ j) (he : ¬ (k = 5 ∧ 4 ≤ j)) :
    0.283 * (adjusted k j v w u z + refund k j v) ≤ (k:ℝ) *
      (589/1500*j - (0.1345*j - 0.015*v + 0.00825*w + 0.01725*u + 0.03225*z)) := by
  have hk' : k ≤ 11 := by omega
  have hu : 100 * (k:ℝ) + 120 * j ≤ 1148 := by exact_mod_cast hb
  have hv : (v:ℝ) + w + u + z ≤ j := by exact_mod_cast hc
  have h0 := Nat.cast_nonneg (α := ℝ) v
  have h3 := Nat.cast_nonneg (α := ℝ) w
  have h4 := Nat.cast_nonneg (α := ℝ) u
  have h5 := Nat.cast_nonneg (α := ℝ) z
  have hf : k = 5 → (j:ℝ) ≤ 3 := fun _ ↦ by exact_mod_cast (show j ≤ 3 by omega)
  have h6 : k = 6 → (j:ℝ) ≤ 4 := fun _ ↦ by exact_mod_cast (show j ≤ 4 by omega)
  have ht := Article169.A76N16.choose_cap (show v ≤ 11 by omega)
  interval_cases k <;> norm_num [adjusted,demand,refund,Nat.choose] at hu ⊢ <;>
    (first | linarith only [hu,hv,h0,h3,h4,h5,ht] | linarith only [h6 rfl,hv,h0,h3,h4,h5,ht] | linarith only [hf rfl,hv,h0,h3,h4,h5,ht])

private theorem cover (hn : threshold ≤ N) (hp : p ∈ V20.survivors N)
    (hk : 2 ≤ (start N p).card) :
    adjusted (start N p).card (sideSet N p).card (countAt N p 1) (countAt N p 3) (countAt N p 4) (countAt N p 5) +
      0.38 * ((start N p).card.choose 2:ℝ) * gap N p +
      refund (start N p).card (sideSet N p).card (countAt N p 1) ≤
      Article169.B76N16.revenue N p := by
  obtain ⟨hb,hy,hm⟩ := Article169.B76N16.bounds hn hp
  have hv := Next75A15.one_le_side hp
  have hc : countAt N p 1 + countAt N p 3 + countAt N p 4 + countAt N p 5 ≤ (sideSet N p).card := by
    rw [Article169.B76N16.js hp]; omega
  have hf := Article169.A77N16.margin hp
  obtain ⟨hd,hg⟩ := gap_bounds hp
  by_cases he : (start N p).card = 5 ∧ 4 ≤ (sideSet N p).card
  · have hh := Article169.A78N16.cover hn hp hk
    have hj : (4:ℝ) ≤ (sideSet N p).card := by exact_mod_cast he.2
    unfold adjusted
    rw [he.1] at hh ⊢
    norm_num [Nat.choose] at hh ⊢
    linarith only [hh,hj]
  · have hm0 : 0 ≤ Article169.B76N16.mass N p := le_trans (by positivity) hm
    have h := sum_le_sum (s := start N p) fun r hr ↦
      div_le_div_of_nonneg_left hm0
        (show 0 < 0.178 + V04.size N r by
          have hh := (BM19.start_size hr).1
          unfold ordinary at hh
          linarith only [hh])
        (show 0.178 + V04.size N r ≤ 0.283 by linarith only [(BM19.start_size hr).2])
    rw [sum_const,nsmul_eq_mul,← mul_div_assoc] at h
    refine le_trans ((le_div_iff₀ (by norm_num : (0:ℝ) < 0.283)).mpr ?_) h
    rw [mul_comm _ (0.283:ℝ)]
    have h1 := mul_le_mul_of_nonneg_left hf (Nat.cast_nonneg (α:=ℝ) (start N p).card)
    have h2 := mul_le_mul_of_nonneg_right (Article169.A77N16.bonus_cap (show (start N p).card ≤ 11 by omega)) hd
    unfold Article169.B76N16.mass
    linarith only [h1,h2,finite hk hb hc he]

local notation "pair11" => Article169.A76N16.pair11
private def bill (N p : ℕ) : ℝ := Article169.Incidence75.price N p
local notation "item" => Article169.Incidence75.item

private theorem row_price (hn : threshold ≤ N) (hp : p ∈ Base57.clean N \ single N) :
    (1-0.00629375*16224/9773) * incidence N p + (2999/5094-0.00629375) * item N p 3 +
      (2891/5094-0.00629375) * item N p 4 + (2711/5094-0.00629375) * item N p 5 + 0.00003 * pair11 N p +
      2.374825 * ((start N p).card.choose 3:ℝ) - 3.8993 * ((start N p).card.choose 4:ℝ) +
      refund (start N p).card (sideSet N p).card (countAt N p 1) ≤
        Recovery67.extra N p + bill N p := by
  obtain ⟨hc,hs⟩ := mem_sdiff.mp hp
  have hv := (mem_inter.mp hc).1
  rw [incidence_eq hv,Article169.B76N16.js hv]
  unfold Article169.Incidence75.item Article169.A76N16.pair11 bill Article169.Incidence75.price
  by_cases hk : 2 ≤ (start N p).card
  · have hr := cover hn hv hk
    rw [Article169.B76N16.js hv,adjusted,demand,Article169.B76N16.revenue] at hr
    push_cast at hr
    simp only [← Article169.B76N16.actual,sum_add_distrib] at hr
    have h := sum_le_sum (s := start N p) fun r hq ↦ sub_le_sub_left (Article169.B76N16.paid hq) (1:ℝ)
    rw [← R66A11.net,sum_sub_distrib,sum_add_distrib,sum_const,sum_const,
      nsmul_eq_mul,nsmul_eq_mul] at h
    have hi : (0:ℝ) ≤ (if p ∈ BQ19.positive N then 1 else 0) := by split <;> norm_num
    rw [Recovery67.extra,R66A11.slack]
    have hg := mul_nonneg (Nat.cast_nonneg (α:=ℝ) ((start N p).card.choose 2)) (gap_bounds hv).1
    have hv1 := mul_nonneg (Nat.cast_nonneg (α:=ℝ) ((start N p).card.choose 2))
      (Nat.cast_nonneg (α:=ℝ) (countAt N p 1))
    linarith only [hr,hi,h,Article169.B76N16.panel hv,hg,hv1]
  · have hn1 : (start N p).card ≠ 1 := fun he ↦ hs (mem_filter.mpr ⟨hc,he⟩)
    have hz : (start N p).card = 0 := by omega
    norm_num [hz,Nat.choose,refund]
    exact add_nonneg (Recovery67.nonnegative hn hc) (Article169.R66A12.row_nonneg _ _ _)

/-- A single charge on each of 001, 002, 003, 004, 005 and 011. The 011 coefficient
on a singleton is 0.106, of which 0.00003 funds the unrestricted moment. -/
theorem aggregate (hn : threshold ≤ N) :
    (1-0.00629375*16224/9773) * (mixed N - 1210 * (H N / 10^150)) +
      (2999/5094-0.00629375) * (Side75A13.missed003 N - 1210 * (H N / 10^150)) +
      (2891/5094-0.00629375) * (Next75A02.missed004 N - 1210 * (H N / 10^150)) +
      (2711/5094-0.00629375) * (A76N13.missed005 N - 1210 * (H N / 10^150)) +
      0.00003 * (Fine66.tri N 0 1 - 1210 * (H N / 10^150)) +
      2.374825 * (Base58.triples N - 330 * (H N / 10^150)) -
      3.8993 * Quartic70.fourth N + 0.10597 * Next75A15.singlePairs N +
      0.13074 * ((collisions N).card:ℝ) + (589/1698) * Side75A15.unusedHits N + rebate N ≤
      Finish67.spill N + Panel74.unused N := by
  have hw : mixed N - 1210 * (H N / 10^150) ≤
      ∑ p ∈ Base57.clean N \ single N, incidence N p := by
    refine Article169.Incidence75.kept hn (incidence N) (fun p hp ↦ ?_) (fun p hp ↦ ?_)
    · have hc := Article169.R70A15.budget hp
      refine le_trans ?_ (Article169.Incidence75.bound hp (show b N p ≤ 11 by omega))
      unfold incidence
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      have h := sum_le_sum (s := off N p) fun q hq =>
        (Article169.A77N16.w_max (mem_filter.mp hq).1).2.trans (show (0.6142:ℝ) ≤ 1 by norm_num)
      simpa only [sum_const,nsmul_eq_mul,mul_one,← BQ01.card hp] using h
    · simp [incidence,(mem_filter.mp hp).2]
  have hi (i : ℕ) (hi : i < 16) := Article169.Incidence75.kept hn (fun p ↦ item N p i)
    (fun p hp ↦ Article169.Incidence75.bound hp (Article169.Incidence75.cap hp i hi))
    (fun p hp ↦ by simp [Article169.Incidence75.item,(mem_filter.mp hp).2])
  have h3 := hi 3 (by decide)
  have h04 := hi 4 (by decide)
  have h05 := hi 5 (by decide)
  change A76N13.missed005 N - _ ≤ _ at h05
  change Next75A02.missed004 N - _ ≤ _ at h04
  change Side75A13.missed003 N - _ ≤ _ at h3
  have hh : (∑ p ∈ single N, ((start N p).card.choose 3:ℝ)) = 0 := by
    refine sum_eq_zero fun p hp ↦ ?_
    simp [(mem_filter.mp hp).2,Nat.choose]
  have ht := Coupled69.clean hn
  rw [BP14.cleanTriples,← sub_zero (∑ p ∈ Base57.clean N, ((start N p).card.choose 3:ℝ)),
    ← hh,← sum_sdiff_eq_sub (show single N ⊆ Base57.clean N from filter_subset _ _)] at ht
  have h4 : (∑ p ∈ Base57.clean N \ single N, ((start N p).card.choose 4:ℝ)) ≤
      Quartic70.fourth N := sum_le_sum_of_subset_of_nonneg
    (sdiff_subset.trans (show Base57.clean N ⊆ V20.survivors N from inter_subset_left))
    (fun _ _ _ ↦ Nat.cast_nonneg _)
  have hs : Base57.clean N \ single N ⊆ V20.survivors N \ R66A13.both N := by
    intro p hp
    refine mem_sdiff.mpr ⟨(mem_inter.mp (mem_sdiff.mp hp).1).1,fun hb ↦ ?_⟩
    have hv : p ∈ BQ19.positive N :=
      (mem_union.mp hb).elim R64A06.active_positive R64A06.active_positive
    exact (mem_sdiff.mp hp).2 (mem_filter.mp hv).1
  have hp := Article169.Incidence75.separate N hs
  have hv := sum_le_sum (s := Base57.clean N \ single N) fun p hp ↦
    row_price hn hp
  simp only [sum_sub_distrib,sum_add_distrib,← mul_sum] at hv
  unfold bill at hv
  unfold rebate
  have hs' := A76N16.single_refund hn
  unfold outside at hs'
  linarith only [hw,h3,h04,h05,ht,h4,hp,hv,Article169.A76N16.kept11 hn,hs']



/-- In this estimate no four-mark test occurs. The triple coefficient
is negative, so the clean triple sum can be enlarged to all survivors.
The rank-eleven row exhausts the available amount. -/
private def inverseDemand (k j v w u z : ℕ) :=
  demand k j v w u z + 4*(k.choose 4:ℝ) - 3.6*(k.choose 3:ℝ)

set_option maxHeartbeats 12000000 in
theorem reverse_finite {k j v w u z : ℕ} (hk : 2 ≤ k) (hb : 100*k+120*j ≤ 1148)
    (hc : v+w+u+z ≤ j) :
    0.283 * (inverseDemand k j v w u z + refund k j v) ≤ (k:ℝ) *
      (589/1500*j - (0.1345*j - 0.015*v + 0.00825*w + 0.01725*u + 0.03225*z)) := by
  have hk' : k ≤ 11 := by omega
  have hu : 100 * (k:ℝ) + 120 * j ≤ 1148 := by exact_mod_cast hb
  have hv : (v:ℝ) + w + u + z ≤ j := by exact_mod_cast hc
  have h0 := Nat.cast_nonneg (α := ℝ) v
  have h3 := Nat.cast_nonneg (α := ℝ) w
  have h4 := Nat.cast_nonneg (α := ℝ) u
  have h5 := Nat.cast_nonneg (α := ℝ) z
  have hz : j ≤ (1148-100*k)/120 := by omega
  have ht := Article169.A76N16.choose_cap (show v ≤ 11 by omega)
  interval_cases k <;> norm_num [inverseDemand,demand,refund,Nat.choose] at hz ⊢ <;>
    (first
    | (have hy := (Nat.cast_le (α := ℝ)).2 hz; push_cast at hy; linarith only [hy,hv,h0,h3,h4,h5,ht])
    | (have hy : (j:ℝ) ≤ 0 := by simp [hz]
       linarith only [hy,hv,h0,h3,h4,h5,ht]))

private theorem rev_cover (hn : threshold ≤ N) (hp : p ∈ V20.survivors N)
    (hk : 2 ≤ (start N p).card) :
    inverseDemand (start N p).card (sideSet N p).card (countAt N p 1) (countAt N p 3) (countAt N p 4) (countAt N p 5) +
      0.38 * ((start N p).card.choose 2:ℝ) * gap N p +
      refund (start N p).card (sideSet N p).card (countAt N p 1) ≤
      Article169.B76N16.revenue N p := by
  obtain ⟨hb,hy,hm⟩ := Article169.B76N16.bounds hn hp
  have hv := Next75A15.one_le_side hp
  have hc : countAt N p 1 + countAt N p 3 + countAt N p 4 + countAt N p 5 ≤ (sideSet N p).card := by
    rw [Article169.B76N16.js hp]; omega
  have hf := Article169.A77N16.margin hp
  obtain ⟨hd,hg⟩ := gap_bounds hp
  have hm0 : 0 ≤ Article169.B76N16.mass N p := le_trans (by positivity) hm
  have h := sum_le_sum (s := start N p) fun r hr ↦
    div_le_div_of_nonneg_left hm0
      (show 0 < 0.178 + V04.size N r by
        have hh := (BM19.start_size hr).1
        unfold ordinary at hh
        linarith only [hh])
      (show 0.178 + V04.size N r ≤ 0.283 by linarith only [(BM19.start_size hr).2])
  rw [sum_const,nsmul_eq_mul,← mul_div_assoc] at h
  refine le_trans ((le_div_iff₀ (by norm_num : (0:ℝ) < 0.283)).mpr ?_) h
  rw [mul_comm _ (0.283:ℝ)]
  have h1 := mul_le_mul_of_nonneg_left hf (Nat.cast_nonneg (α:=ℝ) (start N p).card)
  have h2 := mul_le_mul_of_nonneg_right (Article169.A77N16.bonus_cap (show (start N p).card ≤ 11 by omega)) hd
  unfold Article169.B76N16.mass
  linarith only [h1,h2,reverse_finite hk hb hc]

private theorem rev_row (hn : threshold ≤ N) (hp : p ∈ Base57.clean N \ single N) :
    incidence N p + (2999/5094) * item N p 3 +
      (2891/5094) * item N p 4 + (2711/5094) * item N p 5 + 0.00003 * pair11 N p +
      (-1.2) * ((start N p).card.choose 3:ℝ) +
      refund (start N p).card (sideSet N p).card (countAt N p 1) ≤
        Recovery67.extra N p + bill N p := by
  obtain ⟨hc,hs⟩ := mem_sdiff.mp hp
  have hv := (mem_inter.mp hc).1
  rw [incidence_eq hv,Article169.B76N16.js hv]
  unfold Article169.Incidence75.item Article169.A76N16.pair11 bill Article169.Incidence75.price
  by_cases hk : 2 ≤ (start N p).card
  · have hr := rev_cover hn hv hk
    rw [Article169.B76N16.js hv,inverseDemand,demand,Article169.B76N16.revenue] at hr
    push_cast at hr
    simp only [← Article169.B76N16.actual,sum_add_distrib] at hr
    have h := sum_le_sum (s := start N p) fun r hq ↦ sub_le_sub_left (Article169.B76N16.paid hq) (1:ℝ)
    rw [← R66A11.net,sum_sub_distrib,sum_add_distrib,sum_const,sum_const,
      nsmul_eq_mul,nsmul_eq_mul] at h
    have hi : (0:ℝ) ≤ (if p ∈ BQ19.positive N then 1 else 0) := by split <;> norm_num
    rw [Recovery67.extra,R66A11.slack]
    linarith only [hr,hi,h,Article169.B76N16.panel hv]
  · have hn1 : (start N p).card ≠ 1 := fun he ↦ hs (mem_filter.mpr ⟨hc,he⟩)
    have hz : (start N p).card = 0 := by omega
    norm_num [hz,Nat.choose,refund]
    exact add_nonneg (Recovery67.nonnegative hn hc) (Article169.R66A12.row_nonneg _ _ _)

theorem reverse_aggregate (hn : threshold ≤ N) :
    mixed N - 1210 * (H N / 10^150) +
      (2999/5094) * (Side75A13.missed003 N - 1210 * (H N / 10^150)) +
      (2891/5094) * (Next75A02.missed004 N - 1210 * (H N / 10^150)) +
      (2711/5094) * (A76N13.missed005 N - 1210 * (H N / 10^150)) +
      0.00003 * (Fine66.tri N 0 1 - 1210 * (H N / 10^150)) +
      (-1.2) * Base58.triples N + 0.10597 * Next75A15.singlePairs N +
      0.13074 * ((collisions N).card:ℝ) + (589/1698) * Side75A15.unusedHits N + rebate N ≤
      Finish67.spill N + Panel74.unused N := by
  have hw : mixed N - 1210 * (H N / 10^150) ≤
      ∑ p ∈ Base57.clean N \ single N, incidence N p := by
    refine Article169.Incidence75.kept hn (incidence N) (fun p hp ↦ ?_) (fun p hp ↦ ?_)
    · have hc := Article169.R70A15.budget hp
      refine le_trans ?_ (Article169.Incidence75.bound hp (show b N p ≤ 11 by omega))
      unfold incidence
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      have h := sum_le_sum (s := off N p) fun q hq =>
        (Article169.A77N16.w_max (mem_filter.mp hq).1).2.trans (show (0.6142:ℝ) ≤ 1 by norm_num)
      simpa only [sum_const,nsmul_eq_mul,mul_one,← BQ01.card hp] using h
    · simp [incidence,(mem_filter.mp hp).2]
  have hi (i : ℕ) (hi : i < 16) := Article169.Incidence75.kept hn (fun p ↦ item N p i)
    (fun p hp ↦ Article169.Incidence75.bound hp (Article169.Incidence75.cap hp i hi))
    (fun p hp ↦ by simp [Article169.Incidence75.item,(mem_filter.mp hp).2])
  have h3 := hi 3 (by decide)
  have h04 := hi 4 (by decide)
  have h05 := hi 5 (by decide)
  change A76N13.missed005 N - _ ≤ _ at h05
  change Next75A02.missed004 N - _ ≤ _ at h04
  change Side75A13.missed003 N - _ ≤ _ at h3
  have ht : (∑ p ∈ Base57.clean N \ single N, ((start N p).card.choose 3:ℝ)) ≤
      Base58.triples N := sum_le_sum_of_subset_of_nonneg
    (sdiff_subset.trans (show Base57.clean N ⊆ V20.survivors N from inter_subset_left))
    (fun _ _ _ ↦ Nat.cast_nonneg _)
  have hs : Base57.clean N \ single N ⊆ V20.survivors N \ R66A13.both N := by
    intro p hp
    refine mem_sdiff.mpr ⟨(mem_inter.mp (mem_sdiff.mp hp).1).1,fun hb ↦ ?_⟩
    have hv : p ∈ BQ19.positive N :=
      (mem_union.mp hb).elim R64A06.active_positive R64A06.active_positive
    exact (mem_sdiff.mp hp).2 (mem_filter.mp hv).1
  have hp := Article169.Incidence75.separate N hs
  have hv := sum_le_sum (s := Base57.clean N \ single N) fun p hp ↦
    rev_row hn hp
  simp only [sum_add_distrib,← mul_sum] at hv
  unfold bill at hv
  unfold rebate
  have hs' := A76N16.single_refund hn
  unfold outside at hs'
  linarith only [hw,h3,h04,h05,ht,hp,hv,Article169.A76N16.kept11 hn,hs']


#print axioms reverse_aggregate
end Tilt

#print axioms finite
#print axioms aggregate

open A79N16 (debit lower_error)
open private Article169.A77N16.loss Article169.A77N16.loss_nn
  Article169.A77N16.shared Article169.A77N16.shared_nn Article169.A77N16.exact0 from A77N16
open private Article169.A77N13.third Article169.A77N13.fourth Article169.A77N13.fifth from A77N13
open private Article169.A78N16.mixed_exact from A78N16
open private Article169.R71A12.family from R71A12
open private Article169.A76N13.family from A76N13

private theorem qsmall (hn : threshold ≤ N) :
    H N / Real.log N ≤ H N / 10^16 :=
  div_le_div_of_nonneg_left (P13.hpos (above hn)).le (by norm_num) (Sector.at_tower hn)

/-- Keep one triple for the balance identity. -/
private def floor (N : ℕ) :=
    0.60745515064932234 * H N + 0.61495043238485576 * (H N / Real.log N) +
      Base58.triples N + 2 * (0.00749985724539 * (H N + 0.99999999999 * (H N / Real.log N)) -
        Article169.A77N16.loss N (Triple67.window N)) -
      debit N - 0.6142 * Article169.A77N16.shared N - Short76.cost N +
      A78N16.rebate N + orient N

/-- This alternative trades the entire four-mark layer for an observed
triple count. The positive part avoids paying for it twice. -/
def reverseCredit (N : ℕ) :=
    4.00000000000004 * A79N16.fee N 4 + 0.00725090093457658 * H N -
    1.6 * Base58.triples N - 0.01499971449078 * (H N + 0.99999999999 * (H N / Real.log N))

/-- Only the two triples not used in the balance can be refunded here. -/
def tripleCredit (N : ℕ) :=
  2 * (Base58.triples N - (0.00749985724539 * (H N + 0.99999999999 * (H N / Real.log N)) -
    Article169.A77N16.loss N (Triple67.window N)))

def correction (N : ℕ) :=
  max (reverseCredit N) (max (max 0 (tripleCredit N))
    (0.100700000000001007 * A79N16.fee N 4 - 0.00009949454 * H N))

private theorem tilted (hn : threshold ≤ N) (he : Even N) :
    floor N + (0.100700000000001007 * A79N16.fee N 4 - 0.00009949454 * H N) <
      ((Band59.short N).card:ℝ) := by
  unfold floor
  have ha := A79N16.short_raw hn he
  unfold Finish67.charge at ha
  unfold Short76.cost Count75.cost Rank75.credit
  have hq := div_nonneg (P13.hpos (above hn)).le (Real.log_natCast_nonneg N)
  have h3 := Article169.A77N13.third hn he
  have h4 := Article169.A77N13.fourth hn he
  have h5 := Article169.A77N13.fifth hn he
  change _ ≤ _ + Article169.A77N16.loss N (Article169.A76N13.family N 3) at h3
  change _ ≤ _ + Article169.A77N16.loss N (Article169.A76N13.family N 4) at h4
  change _ ≤ _ + Article169.A77N16.loss N (Article169.A76N13.family N 5) at h5
  unfold debit Article169.A77N16.shared
  linarith only [ha,aggregate hn,Article169.A78N16.mixed_exact hn he,h3,h4,h5,
    Article169.A77N16.loss_nn N (Article169.A76N13.family N 3),
    Article169.A77N16.loss_nn N (Article169.A76N13.family N 4),
    Article169.A77N16.loss_nn N (Article169.A76N13.family N 5),A79N16.lower011 hn he,
    A79N16.fourth hn he,A79N16.priced hn he,P13.hpos (above hn),hq,qsmall hn,
    Article169.A77N16.loss_nn N (Article169.R71A12.family N),
    Article169.A77N16.loss_nn N (Triple67.window N),Article169.A77N16.exact0 hn he]

private theorem observed (hn : threshold ≤ N) (he : Even N) :
    floor N + reverseCredit N <
      ((Band59.short N).card:ℝ) := by
  unfold floor reverseCredit
  have ha := A79N16.short_raw hn he
  unfold Finish67.charge at ha
  unfold Short76.cost Count75.cost Rank75.credit
  have hq := div_nonneg (P13.hpos (above hn)).le (Real.log_natCast_nonneg N)
  have h3 := Article169.A77N13.third hn he
  have h4 := Article169.A77N13.fourth hn he
  have h5 := Article169.A77N13.fifth hn he
  change _ ≤ _ + Article169.A77N16.loss N (Article169.A76N13.family N 3) at h3
  change _ ≤ _ + Article169.A77N16.loss N (Article169.A76N13.family N 4) at h4
  change _ ≤ _ + Article169.A77N16.loss N (Article169.A76N13.family N 5) at h5
  unfold debit Article169.A77N16.shared
  linarith only [ha,reverse_aggregate hn,Article169.A78N16.mixed_exact hn he,h3,h4,h5,
    Article169.A77N16.loss_nn N (Article169.A76N13.family N 3),
    Article169.A77N16.loss_nn N (Article169.A76N13.family N 4),
    Article169.A77N16.loss_nn N (Article169.A76N13.family N 5),A79N16.lower011 hn he,
    A79N16.priced hn he,P13.hpos (above hn),hq,qsmall hn,
    Article169.A77N16.loss_nn N (Article169.R71A12.family N),
    Article169.A77N16.loss_nn N (Triple67.window N)]

private theorem before (hn : threshold ≤ N) (he : Even N) :
    floor N + correction N < ((Band59.short N).card:ℝ) := by
  rw [correction,add_max,add_max]
  refine max_lt (observed hn he) ?_
  refine max_lt ?_ (tilted hn he)
  rw [add_max]
  unfold floor tripleCredit
  apply max_lt <;> linarith only [A79N16.raw_split hn he,Article169.A77N16.exact0 hn he]

open Window78 (cost credit shortNet shortCredit)
open Window79 (pairGain shortGain offGain extra)


section Root
open Real Kernel53 Ideal53 Ux17 R70A12
open A78N17 (radius)
open private Article169.A78N17.root_tail Article169.A78N17.root_factor from A78N17

/-- Modulus one is unmarked. Include even the normalizing error in
the unmarked budget so no fourth-layer term survives the alternative. -/
theorem root_unmarked (hn : threshold ≤ N) (he : Even N) :
    0.99977892596719 * (T09.X N * Q11.density (small N ordinary)) -
      1.00000000000001 * (totalErr N - markedErr N) ≤ Book52.sift N ordinary := by
  have hN : (1:ℝ) ≤ N := by exact_mod_cast (show 1 < N from above hn).le
  have hi : 1 ∈ Wider51.slice N := by
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,Nat.le_floor ?_⟩,Nat.coprime_one_left _⟩
    rw [Nat.cast_one]
    exact one_le_rpow hN (by norm_num)
  have hj : |T04.err (realAP N) (T09.X N) 1| ≤ totalErr N - markedErr N := by
    rw [totalErr, markedErr, ← sum_sdiff_eq_sub
      (show marked N ⊆ Wider51.slice N from filter_subset _ _)]
    exact single_le_sum (f := fun q ↦ |Ux17.E N q|) (fun _ _ ↦ abs_nonneg _)
      (mem_sdiff.mpr ⟨hi,fun h ↦ (mem_filter.mp h).2 (one_dvd _)⟩)
  have hb : |T04.beta false N ordinary (radius N)| ≤ 1 / 10^14 := by
    refine (Ux04.beta_small hn he le_rfl _).trans ?_
    exact (div_le_div_of_nonneg_left (by norm_num) (by positivity : (0:ℝ) < 10^15)
      (pow_le_pow_right₀ (by norm_num) (by decide : 15 ≤ 10000))).trans (by norm_num)
  have hk := mul_le_mul hb hj (abs_nonneg _) (by positivity)
  rw [← abs_mul] at hk
  have h := (abs_le.mp (Article169.A78N17.root_tail hn)).1
  rw [Ux17.center,T04.center,price,Nat.totient_one,Nat.cast_one,div_one] at h
  have hm := mul_le_mul_of_nonneg_right (Article169.A78N17.root_factor hn)
    (mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le)
  linarith only [h,hm,(abs_le.mp hk).1,
    Test53.root hn he (by norm_num [ordinary] : 0 < ordinary) (radius N)]


end Root

section Balance
open Base57 Anchor57
open A78N17 (plus00)
open A79N04.Estimate (newFee signedPick)
open private Article169.A79N04.Estimate.signed_rows from A79N04
open private Article169.A77N04.tailFee Article169.A77N04.early_pairs from A77N04
open private Article169.Next75A17.fee from Next75A17
open private Article169.A79N13.pure00 Article169.A79N13.price00 from A79N13
private theorem net_unmarked (hn : threshold ≤ N) (he : Even N) :
    0.9892769601484378766 * (H N + 0.999999999999 * (H N / Real.log N)) +
      0.356 * plus00 N + 0.178 * A79N13.sideErr N + 0.178 * Next75A17.tripleErr N + 0.018 * Article169.A77N04.tailFee N + 0.0788125 * newFee N -
      0.17800000000000178 * (totalErr N - R70A12.markedErr N + (A79N16.fee N 1 + A79N16.fee N 2 + A79N16.fee N 3)) - 0.178 * Base58.triples N ≤ Exact78.total N + signedPick N := by
  rw [Exact78.identity,Unified77.identity,BG01.transpose hn,← J11a.rough_eq hn]
  rw [show sumAP N (small N ordinary) (fun _ ↦ 1) = Book52.sift N ordinary from rfl]
  have h0 : 0.01651472386280223624 * (T09.X N * Q11.density (small N ordinary)) +
      2 * plus00 N - Article169.A79N13.pure00 N ≤
      ∑ p ∈ V20.survivors N, ((start N p).card.choose 2:ℝ) := Article169.A79N13.price00 hn he
  have hfee (i : ℕ) : 0 ≤ Article169.Next75A17.fee N i := sum_nonneg fun _ _ ↦ abs_nonneg _
  have hp := P13.hpos (above hn)
  linarith only [h0,A78N17.net_eq N,Net78.price hn he,hp,div_nonneg hp.le (Real.log_natCast_nonneg N),
    hfee 1,hfee 2,hfee 4,hfee 5,hfee 8,Article169.A77N04.early_pairs N,
    Layers79.joint hn he,Article169.A79N04.Estimate.signed_rows hn he,A77N04.gain_rows hn he,root_unmarked hn he,
    R70A12.marked_le N,R71A08.base_tight hn he,Band55.total_nonneg N]

theorem balance_unmarked (hn : threshold ≤ N) (he : Even N) :
    0.9560909138388689906 * H N + 0.98927696014744859963 * (H N / Real.log N) +
      0.356 * A78N17.plus00 N + 0.178 * extra N -
      0.17800000000000178 * (totalErr N - R70A12.markedErr N + (A79N16.fee N 1 + A79N16.fee N 2 + A79N16.fee N 3)) - 0.178 * Base58.triples N ≤
      Exact78.total N + A79N04.refund N - Balance78.spent N := by
  have hp := P13.hpos (above hn)
  have hh := div_nonneg hp.le (Real.log_natCast_nonneg N)
  unfold extra A79N13.gain
  rcases max_choice ((500/89) * (0.045 * (Next75A17.tripleErr N - A79N13.anchorErr N)))
    (0.02608133544911825 * H N - A79N13.shift N) with h|h <;> rw [h] <;> unfold A79N13.returned
  · linarith only [net_unmarked hn he,A79N04.reserve_identity hn,A79N13.original_fine hn he,hh]
  unfold A79N13.shift
  linarith only [net_unmarked hn he,A79N04.reserve_identity hn,A79N13.upper_fine hn he,hp,hh]

end Balance

#print axioms root_unmarked
#print axioms balance_unmarked

def shortBill (N : ℕ) :=
  debit N + 3.00000000000003 * A79N16.fee N 3

def pairBill (N : ℕ) :=
  debit N + 2.00000000000002 * A79N16.fee N 3 +
    1.00000000000001 * (totalErr N - R70A12.markedErr N + (A79N16.fee N 1 + A79N16.fee N 2 + A79N16.fee N 3))

/-- The first branch pays for the original fixed strip and the second
for the adaptive strip. They are alternatives on the same input. -/
def shortErr (N : ℕ) := shortBill N - correction N + max
  (1.569 * A79N16.fee N 2 - 0.00009953196635 * H N)
  (0.89 * A79N16.fee N 2 - 1.13372 * totalErr N)

def pairErr (N : ℕ) := pairBill N - correction N + max
  (0.846 * A79N16.fee N 2 - 0.00006804140458 * H N)
  (0.89 * A79N16.fee N 2 - 1.13372 * totalErr N)

theorem short_precise (hn : threshold ≤ N) (he : Even N) :
    0.00186228774841234 * H N + 0.63745000412080076 * (H N / Real.log N) -
      shortErr N - shortNet N + shortGain N < ((Band59.short N).card:ℝ) := by
  have h := before hn he
  unfold floor at h
  have hh := div_nonneg (P13.hpos (above hn)).le (Real.log_natCast_nonneg N)
  have hl := le_max_left (1.569 * A79N16.fee N 2 - 0.00009953196635 * H N)
    (0.89 * A79N16.fee N 2 - 1.13372 * totalErr N)
  have hr := le_max_right (1.569 * A79N16.fee N 2 - 0.00009953196635 * H N)
    (0.89 * A79N16.fee N 2 - 1.13372 * totalErr N)
  unfold shortErr shortBill shortNet shortCredit A78N16.saved
  rw [shortGain,add_max]
  apply max_lt
  · linarith only [h,Article169.A77N16.exact0 hn he,Article169.A77N16.shared_nn N,lower_error hn he,
      adaptive_short hn he,fixed_bill hn he,hl,hh,A79N08.shortChoice_nonneg N]
  · linarith only [h,Article169.A77N16.exact0 hn he,Article169.A77N16.shared_nn N,lower_error hn he,
      adaptive_short hn he,moving_bill hn he,hr,hh,Band55.total_nonneg N]

theorem combined_precise (hn : threshold ≤ N) (he : Even N) :
    5.45027747989248329 * H N + 6.18768587804092732 * (H N / Real.log N) -
      pairErr N - cost N + credit N + extra N - (OffDiagonal.count N:ℝ) +
      pairGain N < (Article169.D b170 N:ℝ) := by
  have h := before hn he
  unfold floor at h
  have hp := P13.hpos (above hn)
  have hh := div_nonneg hp.le (Real.log_natCast_nonneg N)
  have hl := le_max_left (0.846 * A79N16.fee N 2 - 0.00006804140458 * H N)
    (0.89 * A79N16.fee N 2 - 1.13372 * totalErr N)
  have hr := le_max_right (0.846 * A79N16.fee N 2 - 0.00006804140458 * H N)
    (0.89 * A79N16.fee N 2 - 1.13372 * totalErr N)
  unfold pairErr pairBill cost credit shortCredit A78N16.saved
  rw [pairGain,add_max]
  apply max_lt
  · linarith only [balance_unmarked hn he,A79N04.book hn,Balance78.separate hn,h,
      lower_error hn he,adaptive_pair hn he,fixed_bill hn he,hl,hp,hh,A79N08.choice_nonneg N]
  · linarith only [balance_unmarked hn he,A79N04.book hn,Balance78.separate hn,h,
      lower_error hn he,adaptive_pair hn he,moving_bill hn he,hr,hp,hh,Band55.total_nonneg N]

theorem effective_precise (hn : threshold ≤ N) (he : Even N) :
    0.19683907120711399 * H N + 6.18768587804092732 * (H N / Real.log N) -
      pairErr N - cost N + credit N + extra N + pairGain N +
      offGain N < (Article169.D b170 N:ℝ) := by
  rw [offGain,add_max]
  apply max_lt
  · linarith only [combined_precise hn he,A79N19.optimized hn he,P13.hpos (above hn)]
  · linarith only [combined_precise hn he,A79N19.finite hn he,P13.hpos (above hn)]

#print axioms tilted
#print axioms short_precise
#print axioms effective_precise

private theorem savings (N : ℕ) :
    0 ≤ correction N ∧
    0.100700000000001007 * A79N16.fee N 4 - 0.00009949454 * H N ≤ correction N := by
  unfold correction
  exact ⟨((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _),
    (le_max_right _ _).trans (le_max_right _ _)⟩

theorem short_budget (hn : threshold ≤ N) :
    shortErr N ≤ 3.89930000000004 * totalErr N := by
  unfold shortErr shortBill debit
  rw [add_max]
  apply max_le <;>
    linarith only [A79N16.split_error N,fee_nn N 1,fee_nn N 2,fee_nn N 3,fee_nn N 4,
      (savings N).1,(savings N).2,P13.hpos (above hn),Band55.total_nonneg N]

theorem pair_budget (N : ℕ) :
    pairErr N ≤ 3.9311343 * totalErr N := by
  unfold pairErr pairBill debit
  rw [add_max]
  apply max_le <;>
    linarith only [A79N16.split_marked N,R70A12.marked_le N,fee_nn N 1,fee_nn N 2,
      fee_nn N 3,fee_nn N 4,(savings N).1,(savings N).2,Band55.total_nonneg N]

theorem short (hn : threshold ≤ N) (he : Even N) :
    0.00186228774841234 * H N + 0.63745000412080076 * (H N / Real.log N) -
      3.89930000000004 * totalErr N - shortNet N + shortGain N < ((Band59.short N).card:ℝ) := by
  linarith only [short_precise hn he,short_budget hn]

theorem combined (hn : threshold ≤ N) (he : Even N) :
    5.45027747989248329 * H N + 6.18768587804092732 * (H N / Real.log N) -
      3.9311343 * totalErr N - cost N + credit N + extra N - (OffDiagonal.count N:ℝ) +
      pairGain N < (Article169.D b170 N:ℝ) := by
  linarith only [combined_precise hn he,pair_budget N]

theorem effective (hn : threshold ≤ N) (he : Even N) :
    0.19683907120711399 * H N + 6.18768587804092732 * (H N / Real.log N) -
      3.9311343 * totalErr N - cost N + credit N + extra N + pairGain N +
      offGain N < (Article169.D b170 N:ℝ) := by
  linarith only [effective_precise hn he,pair_budget N]

#print axioms short
#print axioms combined
#print axioms effective

/-- The fourth sieve layer can be dropped completely at the price of
one observed statistic. No upper bound for the triple count is assumed. -/
def observedBill (N : ℕ) :=
    1.00000000000001 * A79N16.fee N 1 + (2+41/1698)*1.00000000000001*A79N16.fee N 2 +
    0.00003*1.00000000000001*A79N16.fee N 3 + 1.6*Base58.triples N +
    0.01499971449078*(H N + 0.99999999999*(H N/Real.log N)) - 0.00725090093457658*H N

theorem observe_short (hn : threshold ≤ N) :
    shortErr N ≤ observedBill N + 3.00000000000003 * A79N16.fee N 3 +
      1.569 * A79N16.fee N 2 := by
  have hr : reverseCredit N ≤ correction N := le_max_left _ _
  unfold reverseCredit at hr
  unfold shortErr shortBill debit observedBill
  rw [add_max]
  apply max_le <;> linarith only [hr,P13.hpos (above hn),fee_nn N 2,Band55.total_nonneg N]

theorem observe_pair (hn : threshold ≤ N) :
    pairErr N ≤ observedBill N + 2.00000000000002 * A79N16.fee N 3 +
      1.00000000000001*(A79N16.fee N 1 + A79N16.fee N 2 + A79N16.fee N 3) +
      0.89*A79N16.fee N 2 + 1.00000000000001 * (totalErr N - R70A12.markedErr N) := by
  have hr : reverseCredit N ≤ correction N := le_max_left _ _
  unfold reverseCredit at hr
  unfold pairErr pairBill debit observedBill
  rw [add_max]
  apply max_le <;> linarith only [hr,P13.hpos (above hn),fee_nn N 2,Band55.total_nonneg N]

/-- These two estimates interpolate through the transition region
without deciding which endpoint of the strip wins. -/
theorem short_envelope (N : ℕ) :
    shortErr N ≤ 2.86628000000004 * totalErr N +
      max 0 (1.13372 * totalErr N - 0.00009953196635 * H N) := by
  unfold shortErr shortBill debit
  rw [add_max]
  apply max_le <;>
    linarith only [A79N16.split_error N,fee_nn N 1,fee_nn N 2,fee_nn N 3,fee_nn N 4,
      (savings N).1,le_max_right (0:ℝ) (1.13372 * totalErr N - 0.00009953196635 * H N),
      le_max_left (0:ℝ) (1.13372 * totalErr N - 0.00009953196635 * H N)]

theorem pair_envelope (N : ℕ) :
    pairErr N ≤ 2.86628000000004 * totalErr N +
      max 0 (1.13372 * totalErr N - 0.00006804140458 * H N) := by
  unfold pairErr pairBill debit
  rw [add_max]
  apply max_le <;>
    linarith only [A79N16.split_marked N,R70A12.marked_le N,fee_nn N 1,fee_nn N 2,
      fee_nn N 3,fee_nn N 4,(savings N).1,
      le_max_right (0:ℝ) (1.13372 * totalErr N - 0.00006804140458 * H N),
      le_max_left (0:ℝ) (1.13372 * totalErr N - 0.00006804140458 * H N)]

#print axioms observe_short
#print axioms observe_pair
#print axioms short_envelope
#print axioms pair_envelope

open private Article169.BN17.first_sub from Route58.N17
open private Article169.A77N16.early_good from A77N16

/-- Upper tests on 000 use only the three-mark layer. -/
theorem upper000 (hn : threshold ≤ N) (he : Even N) :
    Base58.triples N ≤ 0.0207588755618 * H N + 1.00000000000001 * A79N16.fee N 3 := by
  rw [Base58.triples, BM17.anchor_eq]
  have hsub : (J12a.band N 0).powersetCard 3 ⊆ (Duo55.early N).powersetCard 3 := by
    intro t ht
    obtain ⟨h,hc⟩ := mem_powersetCard.mp ht
    exact mem_powersetCard.mpr ⟨h.trans (Article169.BN17.first_sub N),hc⟩
  have hg := Article169.A77N16.early_good hn hsub
  have he3 := A79N16.localized (D := BE07.radius N) (k := 3) hn he
    (by norm_num [ordinary]) le_rfl hg.1 (fun _ ht => (mem_powersetCard.mp ht).2) hg.2 true
  have hm : (∑ t ∈ (J12a.band N 0).powersetCard 3, BG17.main N t) ≤
      0.00160892336601 * (T09.X N * Q11.density (small N ordinary)) := R66A10.main000 hn he
  have hm' : (∑ t ∈ (J12a.band N 0).powersetCard 3, BG17.main N t) ≤
      0.0207588755618 * H N := by
    linarith only [hm,R71A10.scale_sharp hn he,P13.hpos (above hn)]
  refine le_trans ?_ (add_le_add hm' he3)
  rw [← sum_add_distrib]
  refine sum_le_sum fun t _ => (Test53.tests hn he (by norm_num [ordinary] : 0 < ordinary)
    (modulus t) (BE07.radius N t)).2.trans ?_
  rw [add_comm, ← sub_le_iff_le_add]
  exact le_abs_self _

/-- Neither a fourth-layer discrepancy nor a triple count remains.
The root contribution is exactly the complementary unmarked sum. -/
theorem eliminate_four (hn : threshold ≤ N) (he : Even N) :
    shortErr N ≤ 0.040963014455084 * H N + 1.00000000000001 * A79N16.fee N 1 +
      3.594 * A79N16.fee N 2 + 4.60003000000005 * A79N16.fee N 3 ∧
    pairErr N ≤ 0.040963014455084 * H N + 2.00000000000002 * A79N16.fee N 1 +
      3.915 * A79N16.fee N 2 + 4.60003000000005 * A79N16.fee N 3 +
      1.00000000000001 * (totalErr N - R70A12.markedErr N) := by
  have h1 := observe_short hn
  have h2 := observe_pair hn
  unfold observedBill at h1 h2
  constructor <;> linarith only [h1,h2,upper000 hn he,P13.hpos (above hn),qsmall hn,
    fee_nn N 2,fee_nn N 3]

#print axioms upper000
#print axioms eliminate_four
end Article169.A80N16
