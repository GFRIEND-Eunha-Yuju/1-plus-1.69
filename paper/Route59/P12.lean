import Route59.Base59
import Route58.N12
import Route58.N17
import Route58.Pool58

/-! A seven-band tariff with an ordered 00 charge and nested third moments.
Both triple charges count distinct primes, even when all three labels agree. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 6000000
open scoped Classical
namespace Article169.BP12
open Finset Tables Sift Thin Angle Pricing Charge55
open private Article169.BG12.cost Article169.BG12.fast Article169.BG12.mono
  Article169.BG12.cost_le Article169.BG12.scan_eq Article169.BG12.regroup
  Article169.BG12.part_le Article169.BG12.check₁ Article169.BG12.check₂
  Article169.BG12.check₃ Article169.BG12.coeff Article169.BG12.pair
  Article169.BG12.upper Article169.BG12.fourth Article169.BG12.fourth_le
  Article169.BG12.sub_map Article169.BG12.part Article169.BG12.high_of_all from Route57.G12

variable {N p : ℕ}

/-- Prices in units of ten millionths. Label seven is now free. -/
def fee (i : ℕ) : ℕ :=
  [47547168,47547168,47547170,78921834,81185984,70188679,15849058].getD i 0

def rate (i : ℕ) : ℝ := (fee (BG12.bin i) : ℝ) / 10^7

private def amount (t : List ℕ) : ℕ :=
  let z := t.count 0
  let b := t.count 2
  (t.map fee).sum + 20377358 * (z*z-z) + 1698117 * (t.count 1 + b).choose 3 +
    33396223 * b.choose 3

private def test (t : List ℕ) : Bool :=
  decide (∀ i ∈ t, 6 ≤ i) || decide (Article169.BG12.fast t ≤ (amount t : ℤ))

private def Valid : Prop :=
  ∀ n : ℕ, n ≤ 7 → (X01.enum Article169.BG12.cost n 1149 0).all test = true

/-- The existing signed envelope can be reused before its old final cap. -/
private theorem envelope {s : List ℕ} (hs : s.Pairwise (· ≤ ·))
    (hb : ∀ i ∈ s, i < 16) : units s ≤ Article169.BG12.fast (s.map BG12.bin) := by
  have h4 : Article169.BG12.part Article169.BG12.coeff s 4 ≤ Article169.BG12.part Article169.BG12.fourth (s.map BG12.bin) 4 := by
    rw [Article169.BG12.part, Article169.BG12.part, Article169.BG12.sub_map, List.map_map]
    exact List.sum_le_sum fun k hk ↦ Article169.BG12.fourth_le k (List.mem_sublistsLen.mp hk).2
  simp only [Article169.BG12.fast, Article169.BG12.scan_eq]
  exact (Article169.BG12.regroup s hb).trans (add_le_add (add_le_add (add_le_add (add_le_add le_rfl
    (Article169.BG12.part_le hs hb 1 Article169.BG12.coeff Article169.BG12.upper Article169.BG12.check₁))
    (Article169.BG12.part_le hs hb 2 Article169.BG12.pair Article169.BG12.upper Article169.BG12.check₂))
    (Article169.BG12.part_le hs hb 3 Article169.BG12.coeff Article169.BG12.upper Article169.BG12.check₃)) h4)

private theorem floor_fee (s : List ℕ) (h : ¬∀ i ∈ s, 6 ≤ i) :
    47547168 ≤ amount s := by
  push Not at h
  obtain ⟨i,hi,hi'⟩ := h
  have hf : ∀ j : Fin 6, 47547168 ≤ fee j.val := by decide +kernel
  have hl : fee i ≤ (s.map fee).sum :=
    List.single_le_sum (fun _ _ ↦ Nat.zero_le _) _ (List.mem_map_of_mem hi)
  exact (hf ⟨i,hi'⟩).trans (hl.trans (by unfold amount; dsimp only; omega))

private def debit (N p : ℕ) : ℝ :=
  (amount ((V20.low N (N-p)).map BG12.bin) : ℝ) / 10^7

private theorem word (cert : Valid) (hn : threshold ≤ N) (hp : p ∈ live N) :
    max (V17.positive N (N-p)) (pay (charge N) (N-p)) ≤
      debit N p + if p ∈ K05.base N (Cut.high N) then 18 else 0 := by
  let s := V20.low N (N-p)
  let t := s.map BG12.bin
  by_cases hall : ∀ i ∈ t, 6 ≤ i
  · have h := BG12.bill_le hp
    have hc : BG12.capUnits ((V20.low N (N-p)).map BG12.bin) = 180000000 :=
      ite_eq_left hall
    simp only [BG12.refund,hc,Int.cast_ofNat] at h
    rw [ite_eq_left (Article169.BG12.high_of_all hn hp hall)]
    have hd : 0 ≤ debit N p := by unfold debit; positivity
    linarith only [h,hd]
  obtain ⟨hc,hr,_⟩ := mem_filter.mp hp
  obtain ⟨hpr,hl,_⟩ := Exceptions.conditions hc hr
  have hm := Nat.sub_lt (hpr.pos.trans hl) hpr.pos
  have hf : (47547168:ℝ) ≤ amount t := by exact_mod_cast floor_fee t hall
  refine le_trans ?_ (le_add_of_nonneg_right (by split <;> norm_num))
  change _ ≤ (amount t : ℝ) / 10^7
  refine max_le (max_le ?_ (by positivity)) (by linarith only [hf,U17.pay_le hm])
  by_cases hw : 0 < W N (N-p)
  · have hs : s.Pairwise (· ≤ ·) :=
      (List.pairwise_insertionSort (· ≤ ·) _).sublist List.filter_sublist
    have hb : ∀ i ∈ s, i < 16 := fun _ h ↦ of_decide_eq_true (List.mem_filter.mp h).2
    have hlen : t.length ≤ 7 := by
      rw [show t = s.map BG12.bin by rfl,List.length_map]
      exact (List.length_filter_le _ _).trans ((X08.budget hp).1.trans_le
        (Z19.rank_le_seven hp hw))
    have ht : t.Pairwise (· ≤ ·) := by
      rw [show t = s.map BG12.bin by rfl,List.pairwise_map]
      refine hs.imp fun {i j} hij ↦ ?_
      unfold BG12.bin
      split_ifs <;> omega
    have ht' : ∀ i ∈ t, 0 ≤ i ∧ i < 25 := by
      intro i hi
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp hi
      unfold BG12.bin
      split_ifs <;> omega
    have hm' := X01.mem_enum ht rfl ht' ((Article169.BG12.cost_le s hb).trans_lt
      (BD16.low_cost hm hr)) Article169.BG12.mono
    have hu := List.all_eq_true.mp (cert _ hlen) t hm'
    simp only [test, Bool.or_eq_true, decide_eq_true_eq] at hu
    rw [W,ite_eq_left hr,V20.units_low]
    have hu' := (envelope hs hb).trans (hu.resolve_left hall)
    exact div_le_div_of_nonneg_right (by exact_mod_cast hu') (by norm_num)
  · exact (le_of_not_gt hw).trans (by positivity)

/-- The two nested cubes correspond to labels 112, 122, 111, 222 and to 222 alone. -/
def middle (N : ℕ) := J12a.band N 1 ∪ J12a.band N 2

def third (N : ℕ) (S : Finset ℕ) :=
  ∑ p ∈ V20.survivors N, (((S.filter fun q ↦ q ∣ N-p).card.choose 3) : ℝ)

private theorem apart (N : ℕ) : Disjoint (J12a.band N 1) (J12a.band N 2) := by
  refine disjoint_left.mpr fun q h1 h2 ↦ ?_
  exact absurd ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2) (by decide)

private theorem sub (N : ℕ) : middle N ⊆ Duo55.early N := by
  intro q h
  rcases mem_union.mp h with h|h <;>
    exact mem_filter.mpr ⟨(mem_filter.mp h).1, by rw [(mem_filter.mp h).2]; decide⟩

open private Article169.BN17.full Article169.BN17.main_le Article169.BN17.offset_le
  Article169.BN17.actual Article169.BN17.price Article169.BN17.mass
  Article169.BN17.band from Route58.N17

private theorem cube (hn : threshold ≤ N) (he : Even N) {S : Finset ℕ}
    (hs : S ⊆ Duo55.early N) {M J K Y : ℝ}
    (hm : Z10.mass S ≤ M) (hj : Article169.BN17.mass N S ≤ J)
    (hk : Article169.BN17.price Article169.BN17.full M J ≤ 6 * K)
    (h0 : 0 ≤ K) (hy : K * 1.000001 * 12.90234 ≤ Y) :
    third N S ≤ Y * H N + 3 * totalErr N := by
  have hu := Article169.BN17.main_le Article169.BN17.full hn he hs
    (fun _ hp ↦ Article169.BN17.offset_le hn (hs hp) (BD06.label hn (hs hp)).le) hm hj hk
  refine le_trans (le_of_eq ?_) (Article169.BN17.actual hn he hs h0 hu hy)
  simp only [third, ← Prime55.count_eq, S14.count, ← sum_boole]
  rw [sum_comm (s := S.powersetCard 3)]
  refine sum_congr rfl fun p _ ↦ ?_
  rw [sum_boole, ← card_powersetCard]
  have hpr (q : ℕ) (hq : q ∈ S) := BD05.early_prime N q (hs hq)
  congr 2
  ext t
  rw [mem_filter, mem_powersetCard, mem_powersetCard]
  constructor
  · rintro ⟨ht,hc⟩
    have hh : t ⊆ S := ht.trans (filter_subset _ _)
    exact ⟨⟨hh,hc⟩,(Q10.forall_dvd_iff_prod_dvd t _ (fun q hq ↦ hpr q (hh hq))).mp
      (fun _ hq ↦ (mem_filter.mp (ht hq)).2)⟩
  · rintro ⟨⟨ht,hc⟩,hd⟩
    have hh := (Q10.forall_dvd_iff_prod_dvd t _ (fun q hq ↦ hpr q (ht hq))).mpr hd
    exact ⟨fun q hq ↦ mem_filter.mpr ⟨ht hq, hh q hq⟩,hc⟩

theorem mixed (hn : threshold ≤ N) (he : Even N) :
    third N (middle N) ≤ 0.07642 * H N + 3 * totalErr N := by
  refine cube hn he (sub N) (M := 0.24760385) (J := 0.007950492083)
    (K := 0.005922924) ?_ ?_ ?_ (by norm_num) (by norm_num)
  · rw [Z10.mass, middle, sum_union (apart N)]
    refine (add_le_add (BL09.band_numeric hn (by decide : 1 < 16))
      (BL09.band_numeric hn (by decide : 2 < 16))).trans ?_
    norm_num [BL09.width,List.getD]
  · rw [Article169.BN17.mass, middle, sum_union (apart N)]
    refine (add_le_add (Article169.BN17.band hn (by decide : 1 < 16) (BD11.band1 hn))
      (Article169.BN17.band hn (by decide : 2 < 16) (BD11.band2 hn))).trans ?_
    norm_num [Range52.edge,edges,List.getD,ordinary]
  · norm_num [Article169.BN17.price,Article169.BN17.full]

theorem pure (hn : threshold ≤ N) (he : Even N) :
    third N (J12a.band N 2) ≤ 0.0097533 * H N + 3 * totalErr N := by
  refine cube hn he (fun _ h ↦ sub N (mem_union_right _ h))
    (M := 0.118247828) (J := 0.004708631334) (K := 0.00075593)
    ?_ ?_ ?_ (by norm_num) (by norm_num)
  · refine (BL09.band_numeric hn (by decide : 2 < 16)).trans ?_
    norm_num [BL09.width,List.getD]
  · refine (Article169.BN17.band hn (by decide : 2 < 16) (BD11.band2 hn)).trans ?_
    norm_num [Range52.edge,edges,List.getD,ordinary]
  · norm_num [Article169.BN17.price,Article169.BN17.full]

private theorem same (s : List ℕ) {j : ℕ} (hj : j < 3) :
    (s.map BG12.bin).count j = s.count j := by
  induction s with
  | nil => rfl
  | cons i s ih =>
    have hi : BG12.bin i = j ↔ i = j := by unfold BG12.bin; split_ifs <;> omega
    simp only [List.map_cons,List.count_cons,ih,beq_iff_eq,hi]

private theorem first (hn : threshold ≤ N) :
    (∑ p ∈ V20.survivors N,
      ((((V20.low N (N-p)).map BG12.bin).map fee).sum : ℝ) / 10^7) =
      ∑ q ∈ latePrimes N, rate (level N q) * S14.count N q := by
  simp only [S14.count, ← sum_boole, mul_sum]
  rw [sum_comm (s := latePrimes N)]
  refine sum_congr rfl fun p hp ↦ ?_
  have hr := (mem_filter.mp hp).2
  have h := (((F09.low_perm hn hr).map BG12.bin).map fee).sum_eq
  have hs : ((N-p).primeFactors.filter fun q ↦ q ∈ latePrimes N) =
      (latePrimes N).filter fun q ↦ q ∣ N-p := by
    ext q
    simp only [mem_filter]
    exact ⟨fun h ↦ ⟨h.2,Nat.dvd_of_mem_primeFactors h.1⟩,fun h ↦
      ⟨Nat.mem_primeFactors.mpr ⟨(F18.mem_late.mp h.1).1,h.2,(zero_lt_one.trans hr.1).ne'⟩,h.1⟩⟩
  rw [h,hs,List.map_map,List.map_map,sum_map_toList,Nat.cast_sum,sum_div,sum_filter]
  simp only [Function.comp_apply,rate,mul_ite,mul_one,mul_zero]

private theorem account (hn : threshold ≤ N) :
    (∑ p ∈ V20.survivors N, debit N p) =
      (∑ q ∈ latePrimes N, rate (level N q) * S14.count N q) +
      2.0377358 * Anchor57.block N 0 + 0.1698117 * third N (middle N) +
      3.3396223 * third N (J12a.band N 2) := by
  rw [← first hn,BN07.block_eq,third,third,mul_sum,mul_sum,mul_sum,
    ← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun p hp ↦ ?_
  rw [offDiag_card,BN01.card hn hp,middle,filter_union,
    card_union_of_disjoint ((apart N).mono (filter_subset _ _) (filter_subset _ _)),
    BN01.band_card hp (by decide : 1 < 16),BN01.band_card hp (by decide : 2 < 16)]
  simp only [debit,amount,same _ (by decide : 0 < 3),same _ (by decide : 1 < 3),
    same _ (by decide : 2 < 3),Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  ring

private theorem budget (hn : threshold ≤ N) (he : Even N) :
    (∑ p ∈ V20.survivors N, debit N p) ≤ 51.447561 * H N + 47.115 * totalErr N := by
  have hf : ∀ i, rate i ≤ 8.12 := by
    intro i
    have ht : ∀ j : Fin 14, fee j.val ≤ 81200000 := by decide +kernel
    have hi : BG12.bin i < 14 := by unfold BG12.bin; split_ifs <;> omega
    have hh : (fee (BG12.bin i) : ℝ) ≤ 81200000 := by exact_mod_cast ht ⟨_,hi⟩
    unfold rate
    linarith only [hh]
  have hx : (∑ i ∈ range 16, rate i * (BE15.budget i : ℝ)) ≤ 3.907470053 := by
    have h : (∑ i ∈ range 16, (fee (BG12.bin i) : ℚ) / 10^7 * BE15.budget i) ≤
        3907470053 / 10^9 := by decide +kernel
    have hr := (Rat.cast_le (K := ℝ)).mpr h
    push_cast at hr
    exact hr.trans (by norm_num)
  have hm := mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  have h := (BF01.weighted_budget hn he rate (fun _ ↦ by unfold rate; positivity) hf).trans
    (add_le_add (mul_le_mul_of_nonneg_right hx hm) le_rfl)
  have hp := BN07.block_upper hn he
  unfold BE11.base at hp
  rw [account hn]
  linarith only [h,hp,Integrated56.product hn he,mixed hn he,pure hn he,
    P13.hpos (above hn),Band55.total_nonneg N]

private theorem combined (cert : Valid) (hn : threshold ≤ N) :
    Top.total N + 18 * (OffDiagonal.count N : ℝ) ≤
      (∑ p ∈ V20.survivors N, debit N p) +
        18 * ((K05.base N (Cut.high N)).card : ℝ) + 18 * (H N / 10^100) := by
  have h := sum_le_sum (s := live N) fun p hp ↦ word cert hn hp
  rw [sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul,← V17.total_eq_sum_max hn] at h
  have hs : live N ⊆ V20.survivors N := by
    rw [R55.survivors_eq hn]
    exact R55.live_subset hn
  have hd := sum_le_sum_of_subset_of_nonneg (f := debit N) hs
    (fun _ _ _ ↦ by unfold debit; positivity)
  have hu : (live N).filter (fun p ↦ p ∈ K05.base N (Cut.high N)) ∪ Cut.dead N ⊆
      K05.base N (Cut.high N) := union_subset (fun _ hp ↦ (mem_filter.mp hp).2)
        (R56.dead_subset_base hn)
  have hc := card_le_card hu
  rw [card_union_of_disjoint ((Shared.apart N).mono_left (filter_subset _ _))] at hc
  have hr := Nat.cast_le (α := ℝ) |>.mpr hc
  rw [Nat.cast_add] at hr
  have ho : (OffDiagonal.count N : ℝ) ≤ Sector.highB N :=
    Nat.cast_le.mpr (OffDiagonal.sandwich hn).1
  linarith only [h,hd,hr,ho,R56.highB_le hn]

set_option maxHeartbeats 600000000 in
private theorem valid : Valid := by
  intro n hn
  interval_cases n <;> decide +kernel

/-- A finite inequality, with all progression errors displayed. -/
theorem joint_error (hn : threshold ≤ N) (he : Even N) :
    Top.total N + 18 * (OffDiagonal.count N : ℝ) ≤
      196.023922 * H N + 65.116 * totalErr N := by
  linarith only [combined valid hn,budget hn he,BE02.high_upper_sharp hn he,
    P13.hpos (above hn),Band55.total_nonneg N]

theorem joint_sharp (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    Top.total N + 18 * (OffDiagonal.count N : ℝ) ≤ 196.023923 * H N := by
  linarith only [joint_error hn he,Band55.small_error hn hb,P13.hpos (above hn)]

theorem gap (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    Top.total N + 18 * (OffDiagonal.count N : ℝ) + 5.3207547 * Third58.refund N -
      sumAP N (small N ordinary) (Joint.combined N) < 146.07144725639 * H N := by
  linarith only [joint_sharp hn he hb,Pool58.full hn he hb]

open Filter in
theorem eventual : ∀ᶠ N : ℕ in atTop, Even N →
    Top.total N + 18 * (OffDiagonal.count N : ℝ) ≤ 196.023923 * H N := by
  filter_upwards [Prefix54.eventual,eventually_ge_atTop threshold] with N hb hn he
  exact joint_sharp hn he hb

end Article169.BP12
