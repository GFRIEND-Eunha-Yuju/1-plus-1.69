import Route60.Pool60

/-! Keep the six early pair prices in the live reserve, then cancel the
ordinary population against the ledger before applying the lower sieve. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 9000000
set_option maxRecDepth 32768
open scoped Classical
namespace Article169.R64A10
open Finset Sift Angle Pricing Charge55 Filter
open private Article169.BQ12.pad Article169.BQ12.single Article169.BQ12.cost
  Article169.BQ12.high Article169.BQ12.bill Article169.BQ12.labels
  Article169.BQ12.incl Article169.BQ12.pay_cap Article169.BQ12.high_bill
  Article169.BQ12.mono Article169.BQ12.earlyCap Article169.BQ12.floorScore from Route60.Q12
open private Article169.BG12.high_of_all Article169.BG12.words
  Article169.BG12.mem_words from Route57.G12
open private Article169.BN16.length_le from Route58.N16
variable {N p : ℕ}

def six (s : List ℕ) : ℤ :=
  BQ16.gain (Duo55.hits s) (s.count 0) (s.count 1) (s.count 2)

def reserve (N p : ℕ) : ℝ :=
  let s := V20.low N (N-p)
  ((BP16.credit s : ℝ) - (six s : ℝ)) / 10^7

theorem reserve_nonneg (hp : p ∈ V20.survivors N) : 0 ≤ reserve N p :=
  div_nonneg (sub_nonneg.mpr (Int.cast_le.mpr (BQ16.point hp))) (by norm_num)

-- Only the three-letter prefix matters for the gain. The other labels
-- have nonnegative debits, so a certificate on sorted prefixes suffices.
private theorem cap (s : List ℕ) (hs : s.Pairwise (· ≤ ·)) (hl : s.length ≤ 11)
    (ha : ¬∀ i ∈ s.map BG12.bin, 6 ≤ i) :
    BE10.graded true s + BE10.extra s + six s ≤
      47547170 + ((s.map Article169.BQ12.pad).sum : ℤ) := by
  let u := s.filter (· < 3)
  have hu : u.Sublist s := List.filter_sublist
  have hz : u.count 0 = s.count 0 := by simp [u,List.count_filter]
  have hx : u.count 1 = s.count 1 := by simp [u,List.count_filter]
  have hy : u.count 2 = s.count 2 := by simp [u,List.count_filter]
  by_cases h : u = []
  · have h0 : Duo55.hits s = 0 := by change u.length = 0; rw [h]; rfl
    have hh := Article169.BQ12.earlyCap s hs hl ha
    rw [h] at hz hx hy
    simpa only [Article169.BQ12.floorScore, six, h0, ← hz, ← hx, ← hy,
      show BP16.gain 0 (([] : List ℕ).count 0) = 0 by rfl,
      show BQ16.gain 0 (([] : List ℕ).count 0) (([] : List ℕ).count 1)
        (([] : List ℕ).count 2) = 0 by rfl] using hh
  have ht : ∀ i ∈ u, i < 3 := fun _ hi ↦ of_decide_eq_true (List.mem_filter.mp hi).2
  have hc : ∀ n : Fin 12, ∀ v ∈ Article169.BG12.words 3 n.val, v ≠ [] →
      BE10.graded true v + BE10.extra v +
        BQ16.gain v.length (v.count 0) (v.count 1) (v.count 2) ≤ 47547170 := by
    decide +kernel
  have hmem := Article169.BG12.mem_words (by decide : 3 ≤ 25) (hs.sublist hu) rfl ht
  have hc' := hc ⟨u.length,Nat.lt_succ_of_le (hu.length_le.trans hl)⟩ u hmem h
  have he : BE10.extra u = BE10.extra s := by simp [BE10.extra,hz,u]
  have hm := Article169.BQ12.mono _ _ hu
  rw [he,hz,hx,hy] at hc'
  change BE10.graded true s + BE10.extra s +
    BQ16.gain u.length (s.count 0) (s.count 1) (s.count 2) ≤ _
  omega

private def surcharge (N p : ℕ) : ℝ :=
  Article169.BQ12.single Article169.BQ12.pad (V20.low N (N-p))

private theorem surcharge_nonneg (N p : ℕ) : 0 ≤ surcharge N p := by
  unfold surcharge Article169.BQ12.single
  positivity

private theorem live_bound (hn : threshold ≤ N) (hp : p ∈ live N) :
    Article169.BQ12.bill N p - reserve N p ≤
      4.754717 + surcharge N p + if p ∈ Article169.BQ12.high N then 18-4.754717 else 0 := by
  have hv := Article169.BQ12.incl hn hp
  have hx := reserve_nonneg hv
  have hd := surcharge_nonneg N p
  by_cases hi : ∀ i ∈ (V20.low N (N-p)).map BG12.bin, 6 ≤ i
  · rw [ite_eq_left (show p ∈ Article169.BQ12.high N from Article169.BG12.high_of_all hn hp hi)]
    linarith only [Article169.BQ12.high_bill hp hi,hx,hd]
  refine le_trans ?_ (le_add_of_nonneg_right (by split <;> norm_num))
  rw [Article169.BQ12.bill,V17.positive,sub_eq_add_neg,add_comm (max _ _) _,add_max,add_max]
  refine max_le (max_le ?_ (by linarith only [hx,hd]))
    (by linarith only [Article169.BQ12.pay_cap hp,hx,hd])
  have hu := cap (V20.low N (N-p))
    ((List.pairwise_insertionSort (· ≤ ·) _).sublist List.filter_sublist)
    (Article169.BN16.length_le hv) hi
  have hz := (Int.cast_le (R := ℝ)).mpr hu
  rw [Tables.W,ite_eq_left (mem_filter.mp hv).2,V20.units_low]
  simp only [reserve,BP16.credit,surcharge,Article169.BQ12.single,
    Int.cast_add,Int.cast_sub,Int.cast_natCast,Int.cast_ofNat] at hz ⊢
  linarith only [hz]

private theorem price (hn : threshold ≤ N) (he : Even N) :
    (∑ p ∈ V20.survivors N, surcharge N p) ≤
      12.902353 * H N * 0.375887995928013 + 720 * totalErr N := by
  have ha : ∀ j : Fin 16, Article169.BQ12.pad j.val ≤ 150000000 := by decide +kernel
  have hb : (∑ i ∈ range 16, (Article169.BQ12.pad i : ℚ) / 10^7 * BE15.budget i) ≤
      375887995928013 / 10^15 := by decide +kernel
  have hr := (Rat.cast_le (K := ℝ)).mpr hb
  push_cast at hr
  exact Article169.BQ12.cost hn he Article169.BQ12.pad (by norm_num : (0:ℝ) ≤ 0.375887995928013)
    (fun i hi ↦ ha ⟨i,hi⟩) (hr.trans (by norm_num))

-- The ordinary count occurs with a positive price here and a larger
-- negative price in the gap. Leave it symbolic until those prices combine.
private theorem shared (hn : threshold ≤ N) (he : Even N) :
    Top.total N + 18 * (OffDiagonal.count N : ℝ) - (∑ p ∈ live N, reserve N p) ≤
      4.754717 * Book52.sift N ordinary +
      (18-4.754717) * (8.03202 * H N + 1.000001 * totalErr N) +
      12.902353 * H N * 0.375887995928013 + 720 * totalErr N + 18 * (H N / 10^100) := by
  have hs := sum_le_sum (s := live N) (fun p hp ↦ live_bound hn hp)
  unfold Article169.BQ12.bill at hs
  rw [sum_sub_distrib,← V17.total_eq_sum_max hn,sum_add_distrib,sum_add_distrib,
    ← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul] at hs
  have hf := (sum_le_sum_of_subset_of_nonneg (f := surcharge N) (Article169.BQ12.incl hn)
    (fun p _ _ ↦ surcharge_nonneg N p)).trans (price hn he)
  have hv : (live N).filter (fun p ↦ p ∈ Article169.BQ12.high N) ∪ Cut.dead N ⊆
      Article169.BQ12.high N :=
    union_subset (fun _ hp ↦ (mem_filter.mp hp).2) (R56.dead_subset_base hn)
  have hc := card_le_card hv
  rw [card_union_of_disjoint ((Shared.apart N).mono_left (filter_subset _ _))] at hc
  have hr := Nat.cast_le (α := ℝ) |>.mpr hc
  have hd := Nat.cast_le (α := ℝ) |>.mpr (Shared.union_le hn)
  rw [Nat.cast_add] at hr hd
  have ho : (OffDiagonal.count N : ℝ) ≤ Sector.highB N :=
    Nat.cast_le.mpr (OffDiagonal.sandwich hn).1
  rw [Book52.sift,J11a.rough_eq hn]
  linarith only [hs,hf,ho,R56.highB_le hn,hd,hr.trans (BE02.high_upper_sharp hn he)]

-- Account for the reserve on every survivor. Its restriction to the live
-- set remains available even after charging all six pair coefficients.
private theorem balance (hn : threshold ≤ N) :
    (∑ p ∈ V20.survivors N, reserve N p) +
      (16.9811322 * (∑ p ∈ V20.survivors N, ((Anchor57.start N p).card.choose 2 : ℝ)) +
       14.8880498 * BQ16.cross N 0 1 + 15.5507861 * BQ16.cross N 0 2 +
       20.7169813 * BQ16.diag N 1 + 9.8490564 * BQ16.cross N 1 2 + 9.4572329 * BQ16.diag N 2 -
       12.4301888 * (∑ p ∈ V20.survivors N, ((Duo55.hits (V20.low N (N-p))).choose 3 : ℝ)) -
       7.113208 * Base58.triples N) = BP16.refund N := by
  simp only [BQ16.diag,BQ16.cross,Base58.triples,BP16.refund,mul_sum,← sum_add_distrib,
    ← sum_sub_distrib]
  refine sum_congr rfl fun p hp ↦ ?_
  simp only [BQ16.countAt,BN01.card hn hp,BN01.band_card hp (by decide : 0 < 16),
    BN01.band_card hp (by decide : 1 < 16),BN01.band_card hp (by decide : 2 < 16),
    reserve,six,BQ16.gain]
  push_cast
  ring

-- Each unordered pair occurs once, irrespective of the input order.
private theorem row (i : ℕ) (s : List ℕ) :
    (s.map (fun j ↦ Base58.tariff [i,j])).sum =
      Base58.tariff [i,0] * s.count 0 + Base58.tariff [i,1] * s.count 1 +
      Base58.tariff [i,2] * s.count 2 := by
  have hz (k : ℕ) : Base58.tariff [i,k+3] = 0 := by
    rcases i with _ | (_ | (_ | i)) <;> rfl
  induction s with
  | nil => simp
  | cons j s ih =>
    rcases j with _ | (_ | (_ | j)) <;>
      simp [ih,hz] <;> ring

private theorem splitTariff (s : List ℕ) :
    ((s.sublistsLen 2).map Base58.tariff).sum =
      53207549 * ((s.count 0).choose 2 : ℤ) +
      49861635 * (s.count 0 : ℤ) * s.count 1 +
      54753144 * (s.count 0 : ℤ) * s.count 2 +
      106415096 * ((s.count 1).choose 2 : ℤ) +
      5660375 * (s.count 1 : ℤ) * s.count 2 +
      9666669 * ((s.count 2).choose 2 : ℤ) := by
  induction s with
  | nil => simp
  | cons i s ih =>
    simp only [List.sublistsLen_succ_cons,List.map_append,List.sum_append,ih,
      List.sublistsLen_one,List.map_map,Function.comp_def,List.map_reverse,List.sum_reverse,row]
    rcases i with _ | (_ | (_ | i)) <;>
      simp [Base58.tariff,Nat.choose_succ_succ] <;> ring

private theorem weighted (hn : threshold ≤ N) :
    Base58.weighted N =
      5.3207549 * (∑ p ∈ V20.survivors N, ((Anchor57.start N p).card.choose 2 : ℝ)) +
      4.9861635 * BQ16.cross N 0 1 + 5.4753144 * BQ16.cross N 0 2 +
      10.6415096 * BQ16.diag N 1 + 0.5660375 * BQ16.cross N 1 2 +
      0.9666669 * BQ16.diag N 2 := by
  rw [BN03.trans hn]
  simp only [BQ16.diag,BQ16.cross,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun p hp ↦ ?_
  simp only [splitTariff,BQ16.countAt,BN01.card hn hp,BN01.band_card hp (by decide : 0 < 16),
    BN01.band_card hp (by decide : 1 < 16),BN01.band_card hp (by decide : 2 < 16)]
  push_cast
  ring

-- After subtracting the tariff, all six coefficients are positive. Use
-- the lower bounds on the moments only once, with the net coefficients.
private theorem retained (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    6.662930374902389 * H N + Base58.weighted N +
      (∑ p ∈ V20.survivors N, reserve N p) < BP16.refund N := by
  have h := BQ07.identity hn
  rw [BQ16.mixed_eq,BQ16.sidePairs_eq] at h
  have hm := BQ11.explicit_lower hn he
  rw [← BQ13.mixed_eq,BQ16.mixed_eq] at hm
  linarith only [balance hn,weighted hn,h,BQ08.mixed_lower hn he,BP08.explicit_lower hn he,
    hm,Pool60.second N,BQ11.explicit_two hn he,BQ16.pair11 hn he,BQ16.pair12 hn he,
    BP17.explicit000 hn he,BP17.explicit_all hn he,Band55.small_error hn hb,P13.hpos (above hn)]

/-- The live sum consumes no part of the six-price reserve outside its support. -/
theorem gap_with_credit (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    Top.total N + 18 * (OffDiagonal.count N : ℝ) + 5.3207547 * Third58.refund N -
      sumAP N (small N ordinary) (Joint.combined N) +
      (∑ p ∈ V20.survivors N \ live N, reserve N p) < 110.411889731813 * H N := by
  have hr := sum_sdiff (f := reserve N) (Article169.BQ12.incl hn)
  have ht := Pair54.numeric hn he hb le_rfl (by norm_num [ordinary,shifted] : ordinary ≤ shifted)
    (BE03.density hn he) (BE05.factor hn) (by norm_num) (by norm_num)
  rw [← BP16.ledger hn]
  linarith only [shared hn he,hr,retained hn he hb,ht,
    BE15.singles_of_density hn he (by norm_num) (BD10.density hn he),
    BP17.explicit000 hn he,Band55.small_error hn hb,P13.hpos (above hn)]

/-- The same hypotheses and left hand side as Pool60.gap. -/
theorem gap (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    Top.total N + 18 * (OffDiagonal.count N : ℝ) + 5.3207547 * Third58.refund N -
      sumAP N (small N ordinary) (Joint.combined N) < 110.411889731813 * H N := by
  refine lt_of_le_of_lt (le_add_of_nonneg_right ?_) (gap_with_credit hn he hb)
  exact sum_nonneg fun _ hp ↦ reserve_nonneg (mem_sdiff.mp hp).1

theorem eventual_gap : ∀ᶠ N : ℕ in atTop, Even N →
    Top.total N + 18 * (OffDiagonal.count N : ℝ) + 5.3207547 * Third58.refund N -
      sumAP N (small N ordinary) (Joint.combined N) < 110.411889731813 * H N := by
  filter_upwards [Prefix54.eventual,eventually_ge_atTop threshold] with N hb hn he
  exact gap hn he hb

#print axioms gap_with_credit
#print axioms gap
#print axioms eventual_gap

end Article169.R64A10
