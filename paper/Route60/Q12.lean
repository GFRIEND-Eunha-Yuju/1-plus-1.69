import Route60.Base60
import Route57.M06

/-! A second moment in bands 3 through 6 and a common charge on the whole pool.
The signed comparison cancels the positive part before any moment is estimated. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 6500000
open scoped Classical
namespace Article169.BQ12
open Finset Real Tables Sift Thin Angle Pricing Charge55 GoldbachBelowTwo.Sieve
open private Article169.BM06.facts from Route57.M06
open private Article169.BP12.envelope Article169.BP12.same Article169.BP12.apart from Route59.P12
open private Article169.BG12.cost Article169.BG12.fast Article169.BG12.mono
  Article169.BG12.cost_le Article169.BG12.high_of_all from Route57.G12
open private Article169.BN16.length_le from Route58.N16
variable {N p q : ℕ} {t : Finset ℕ}

def strip (N : ℕ) := (G19.late N).filter fun q ↦ 3 ≤ level N q ∧ level N q < 7
def pairs (N : ℕ) := (strip N).powersetCard 2
def marksIn (s : List ℕ) := (s.filter fun i ↦ 3 ≤ i ∧ i < 7).length
def second (N : ℕ) :=
  ∑ p ∈ V20.survivors N, ((marksIn (V20.low N (N-p))).choose 2 : ℝ)

private theorem prime (hq : q ∈ strip N) : q.Prime :=
  (F18.mem_late.mp (mem_filter.mp (mem_filter.mp hq).1).1).1

private theorem fits (hn : threshold ≤ N) (ht : t ∈ pairs N) :
    ∃ k, t ∈ Scheme53.eligible N k := by
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp ht
  let k := Core53.labels (level N) t
  have hl : ∀ i ∈ k, i < 7 := by
    intro i hi
    simp only [k,Core53.labels,List.mem_insertionSort,List.mem_map,mem_toList] at hi
    obtain ⟨r,hr,rfl⟩ := hi
    exact (mem_filter.mp (hs hr)).2.2
  have hh : k.headD 0 < 100 := by
    cases h : k with
    | nil => decide
    | cons a l =>
      rw [h] at hl
      exact (hl a List.mem_cons_self).trans (by decide)
  have he : Core53.tag N k = level N := by funext r; exact ite_eq_right hh.not_ge
  have hf (r : ℕ) (hr : r ∈ t) := Article169.BM06.facts hn (mem_filter.mp (hs hr)).1
  refine ⟨k,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr ?_,?_⟩,?_⟩,?_⟩⟩
  · exact fun r hr ↦ mem_filter.mpr ⟨(hf r hr).1, (mem_filter.mp (hs hr)).2.2.trans (by decide)⟩
  · rw [he]
  · exact fun r hr ↦ (hf r hr).2.1
  · exact Nat.coprime_prod_right_iff.mpr fun r hr ↦ (hf r hr).2.2

private def radius (N : ℕ) := (N : ℝ) ^ (0.132399 : ℝ)

private theorem support (hn : threshold ≤ N) (ht : t ∈ pairs N) :
    (modulus t : ℝ) * Kernel53.level N ordinary (radius N) ≤ (N:ℝ)^ (0.499899:ℝ) := by
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp ht
  have hu (r : ℕ) (hr : r ∈ t) : (r:ℝ) ≤ (N:ℝ)^(0.18375:ℝ) := by
    have hl := (mem_filter.mp (hs hr)).2.2
    have he : (edges.getD 7 0 : ℝ) = 0.18375 := by norm_num [edges,List.getD]
    rw [← log_le_log_iff (by exact_mod_cast (prime (hs hr)).pos)
      (rpow_pos_of_pos (zero_lt_one.trans hN) _),log_rpow (zero_lt_one.trans hN),
      ← div_le_iff₀ (log_pos hN),← he]
    exact (lt_of_not_ge fun h ↦ hl.not_ge
      ((V18.le_level_iff (by decide : 1 ≤ 7) (by decide)).mpr h)).le
  have hm : (modulus t : ℝ) ≤ (N:ℝ)^(0.3675:ℝ) := by
    rw [modulus,Nat.cast_prod,show (0.3675:ℝ) = 0.18375 * (t.card:ℝ) by rw [hc]; norm_num,
      rpow_mul_natCast (Nat.cast_nonneg N),← prod_const]
    exact prod_le_prod₀ (fun _ _ ↦ Nat.cast_nonneg _) hu
  rw [Kernel53.level,max_eq_right (show Core53.z N ordinary ≤ radius N from
    rpow_le_rpow_of_exponent_le hN.le (by norm_num [ordinary] : ordinary ≤ (0.132399:ℝ))),radius]
  refine (mul_le_mul_of_nonneg_right hm (by positivity)).trans_eq ?_
  rw [← rpow_add (zero_lt_one.trans hN)]
  norm_num

private theorem mass (hn : threshold ≤ N) : Z10.mass (strip N) ≤ 0.312012 := by
  have hmap : ∀ q ∈ strip N, level N q ∈ Ico 3 7 :=
    fun _ h ↦ mem_Ico.mpr (mem_filter.mp h).2
  have hb (i : ℕ) (hi : i ∈ Ico 3 7) :
      (strip N).filter (fun q ↦ level N q = i) = J12a.band N i := by
    ext q
    simp only [strip,J12a.band,mem_filter]
    exact ⟨fun h ↦ ⟨h.1.1,h.2⟩,fun h ↦ ⟨⟨h.1,h.2.symm ▸ mem_Ico.mp hi⟩,h.2⟩⟩
  unfold Z10.mass
  rw [← sum_fiberwise_of_maps_to hmap]
  refine le_trans (b := ∑ i ∈ Ico 3 7, (BL09.width i:ℝ)) (sum_le_sum fun i hi ↦ ?_) ?_
  · rw [hb i hi]
    exact BL09.band_numeric hn ((mem_Ico.mp hi).2.trans (by decide))
  · rw [show Ico 3 7 = ({3,4,5,6} : Finset ℕ) by decide]
    norm_num [BL09.width,List.getD]

private theorem actual (hn : threshold ≤ N) :
    second N = ∑ t ∈ pairs N, V04.restricted N ordinary (fun _ ↦ 1) (modulus t) := by
  simp only [second,← Prime55.count_eq,S14.count,← sum_boole]
  rw [sum_comm (s := pairs N)]
  refine sum_congr rfl fun p hp ↦ ?_
  obtain ⟨hu,hr⟩ := mem_filter.mp hp
  have h : marksIn (V20.low N (N-p)) = ((strip N).filter fun q ↦ q ∣ N-p).card := by
    rw [marksIn,((F09.low_perm hn hr).filter (fun i ↦ decide (3 ≤ i ∧ i < 7))).length_eq,
      List.filter_map,List.length_map,← List.toFinset_card_of_nodup ((nodup_toList _).filter _)]
    apply congrArg Finset.card
    ext q
    simp only [List.mem_toFinset,List.mem_filter,mem_toList,strip,G19.late,F11.eligible,
      mem_filter,Function.comp_apply,decide_eq_true_eq]
    constructor
    · rintro ⟨⟨hf,hl⟩,hi⟩
      obtain ⟨hq,hd,_⟩ := Nat.mem_primeFactors.mp hf
      exact ⟨⟨⟨hl,F11.not_dvd_of_hit hu hq hd⟩,hi⟩,hd⟩
    · rintro ⟨⟨⟨hl,_⟩,hi⟩,hd⟩
      exact ⟨⟨Nat.mem_primeFactors.mpr ⟨(F18.mem_late.mp hl).1,hd,
        (zero_lt_one.trans hr.1).ne'⟩,hl⟩,hi⟩
  rw [h,sum_boole,← card_powersetCard]
  congr 2
  ext t
  rw [pairs,mem_filter,mem_powersetCard,mem_powersetCard]
  constructor
  · rintro ⟨ht,hc⟩
    have hh : t ⊆ strip N := ht.trans (filter_subset _ _)
    exact ⟨⟨hh,hc⟩,(Q10.forall_dvd_iff_prod_dvd t _ (fun _ hq ↦ prime (hh hq))).mp
      (fun _ hq ↦ (mem_filter.mp (ht hq)).2)⟩
  · rintro ⟨⟨ht,hc⟩,hd⟩
    have hh := (Q10.forall_dvd_iff_prod_dvd t _ (fun _ hq ↦ prime (ht hq))).mpr hd
    exact ⟨fun q hq ↦ mem_filter.mpr ⟨ht hq,hh q hq⟩,hc⟩

/-- The entire family of ten unordered band pairs uses one error budget. -/
theorem pair_bound (hn : threshold ≤ N) (he : Even N) :
    second N ≤ 1.48 * H N + 3 * totalErr N := by
  have hf : Kernel53.factor true N ordinary (radius N) ≤ 2.35 := by
    refine (BL07.ordinary_le hn (a := 0.132399) le_rfl (s := 1.52) (by norm_num)
      (by norm_num [ordinary]) (y := 2.349) ?_).trans (by norm_num)
    rw [buchstabF_on_zero_three _ (by norm_num) (by norm_num)]
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < 1.52)]
    linarith only [BD07.constant_upper]
  have hm := pow_le_pow_left₀ (Z10.mass_nonneg (strip N) (fun _ h ↦ prime h)) (mass hn) 2
  have hl : Z10.layer (strip N) 2 ≤ 0.04868 := by
    refine (Z10.layer_le _ (fun _ h ↦ prime h) 2).trans ?_
    norm_num [Nat.factorial]
    linarith only [hm]
  have h0 := mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  have hL : 0 ≤ Z10.layer (strip N) 2 := sum_nonneg fun _ _ ↦ by positivity
  have hmain : (∑ t ∈ pairs N,
      Ideal53.price true N (modulus t) ordinary (radius N) (T09.X N)) ≤ 1.48 * H N := by
    refine le_trans (le_of_eq ?_) ((mul_le_mul
      (mul_le_mul_of_nonneg_left hf h0) hl hL (by positivity)).trans ?_)
    · rw [Z10.layer,mul_sum]
      exact sum_congr rfl fun t _ ↦ by unfold Ideal53.price; ring
    · linarith only [Integrated56.product hn he,P13.hpos (above hn)]
  have herr := BM17.mixed_abs_sum (s := pairs N) (D := fun _ ↦ radius N) hn
    (fun _ h ↦ fits hn h) (fun _ h ↦ support hn h) true (by norm_num : (0:ℝ) ≤ 2)
    (fun _ _ ↦ BL17.beta_le_two hn he _ _)
  rw [actual hn,show (3:ℝ) = 1+2 by norm_num]
  refine le_trans ?_ (add_le_add hmain herr)
  rw [← sum_add_distrib]
  refine sum_le_sum fun t _ ↦ (Test53.tests hn he
    (by norm_num [ordinary] : 0 < ordinary) (modulus t) (radius N)).2.trans ?_
  rw [add_comm,← sub_le_iff_le_add]
  exact le_abs_self _

private def labels (N p : ℕ) := V20.low N (N-p)
private def bill (N p : ℕ) := max (V17.positive N (N-p)) (pay (charge N) (N-p))
private def high (N : ℕ) := K05.base N (Cut.high N)

private theorem incl (hn : threshold ≤ N) : live N ⊆ V20.survivors N := by
  rw [R55.survivors_eq hn]
  exact R55.live_subset hn

private theorem high_bill (hp : p ∈ live N)
    (ha : ∀ i ∈ (labels N p).map BG12.bin, 6 ≤ i) : bill N p ≤ 18 := by
  have h := BG12.bill_le hp
  have hc : BG12.capUnits ((V20.low N (N-p)).map BG12.bin) = 180000000 :=
    ite_eq_left ha
  simp only [BG12.refund,hc,Int.cast_ofNat] at h
  unfold bill
  linarith only [h]

/-- Split the constant price between two nested sieves. The dead part is
paid at full price and shares both counts with the live part. -/
private theorem pool (hn : threshold ≤ N) (he : Even N) {b : ℝ} (hb : 0 ≤ b) (hu : b ≤ 18)
    (x f : ℕ → ℝ) (hf : ∀ p, 0 ≤ f p)
    (h : ∀ p ∈ live N, bill N p + x p ≤ b + f p + if p ∈ high N then 18-b else 0) :
    Top.total N + 18 * (OffDiagonal.count N:ℝ) + (∑ p ∈ live N, x p) ≤
      b * (1.00201 * (12.902353 * H N) + 3 * totalErr N) +
      (18-b) * (8.03202 * H N + 1.000001 * totalErr N) +
      (∑ p ∈ V20.survivors N, f p) + 18 * (H N / 10^100) := by
  have hs := sum_le_sum h
  unfold bill at hs
  rw [sum_add_distrib,← V17.total_eq_sum_max hn,sum_add_distrib,sum_add_distrib,
    ← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul] at hs
  have hf' := sum_le_sum_of_subset_of_nonneg (f := f) (incl hn) (fun p _ _ ↦ hf p)
  have hv : (live N).filter (fun p ↦ p ∈ high N) ∪ Cut.dead N ⊆ high N :=
    union_subset (fun _ hp ↦ (mem_filter.mp hp).2) (R56.dead_subset_base hn)
  have hc := card_le_card hv
  rw [card_union_of_disjoint ((Shared.apart N).mono_left (filter_subset _ _))] at hc
  have hr := Nat.cast_le (α := ℝ) |>.mpr hc
  rw [Nat.cast_add] at hr
  have hd := Nat.cast_le (α := ℝ) |>.mpr (Shared.union_le hn)
  rw [Nat.cast_add] at hd
  have ho : (OffDiagonal.count N : ℝ) ≤ Sector.highB N :=
    Nat.cast_le.mpr (OffDiagonal.sandwich hn).1
  have hh := BE11.ordinary_upper hn he
  rw [Book52.sift,J11a.rough_eq hn] at hh
  have hl := hh.trans (add_le_add (mul_le_mul_of_nonneg_left (Integrated56.product hn he)
    (by norm_num)) le_rfl)
  linarith only [hs,hf',ho,R56.highB_le hn,mul_le_mul_of_nonneg_left (hd.trans hl) hb,
    mul_le_mul_of_nonneg_left (hr.trans (BE02.high_upper_sharp hn he)) (sub_nonneg.mpr hu)]

private def single (w : ℕ → ℕ) (s : List ℕ) := ((s.map w).sum : ℝ) / 10^7

private theorem cost (hn : threshold ≤ N) (he : Even N) (w : ℕ → ℕ) {c : ℝ}
    (hc : 0 ≤ c) (hw : ∀ i < 16, w i ≤ 150000000)
    (hs : (∑ i ∈ range 16, (w i : ℝ) / 10^7 * (BE15.budget i:ℝ)) ≤ c) :
    (∑ p ∈ V20.survivors N, single w (labels N p)) ≤
      12.902353 * H N * c + 720 * totalErr N := by
  refine le_trans (le_of_eq ?_) (Integrated56.budget hn he (fun i ↦ (w i:ℝ) / 10^7) hc
    (fun i hi ↦ ⟨by positivity,?_⟩) hs)
  · rw [BD13.by_level hn]
    simp only [S14.count,← sum_boole,mul_sum]
    rw [sum_comm (s := latePrimes N)]
    refine sum_congr rfl fun p hp ↦ ?_
    have hr := (mem_filter.mp hp).2
    have h := ((F09.low_perm hn hr).map w).sum_eq
    have ht : ((N-p).primeFactors.filter fun q ↦ q ∈ latePrimes N) =
        (latePrimes N).filter fun q ↦ q ∣ N-p := by
      ext q
      simp only [mem_filter]
      exact ⟨fun h ↦ ⟨h.2,Nat.dvd_of_mem_primeFactors h.1⟩,fun h ↦
        ⟨Nat.mem_primeFactors.mpr ⟨(F18.mem_late.mp h.1).1,h.2,(zero_lt_one.trans hr.1).ne'⟩,h.1⟩⟩
    rw [single,labels,h,ht,List.map_map,sum_map_toList,Nat.cast_sum,sum_div,sum_filter]
    simp only [Function.comp_apply,mul_ite,mul_one,mul_zero]
  · have h : (w i:ℝ) ≤ 150000000 := by exact_mod_cast hw i hi
    linarith only [h]

/-- The last eight low labels have no single-prime fee. -/
def fee (i : ℕ) : ℕ :=
  [23254716,25613205,25896223,41273589,37971699,45896227,487430,14716982].getD i 0

private def unitsDue (s : List ℕ) : ℕ :=
  (s.map fee).sum + 21509443 * (Duo55.hits s).choose 3 +
    21415096 * (s.count 1 + s.count 2).choose 3 + 15078614 * (marksIn s).choose 2

private def due (N p : ℕ) := (unitsDue ((labels N p).map BG12.bin) : ℝ) / 10^7

private theorem counts (s : List ℕ) :
    Duo55.hits (s.map BG12.bin) = Duo55.hits s ∧ marksIn (s.map BG12.bin) = marksIn s := by
  have ha (i : ℕ) : BG12.bin i < 3 ↔ i < 3 := by unfold BG12.bin; split_ifs <;> omega
  have hb (i : ℕ) : (3 ≤ BG12.bin i ∧ BG12.bin i < 7) ↔ (3 ≤ i ∧ i < 7) := by
    unfold BG12.bin; split_ifs <;> omega
  simp only [Duo55.hits,marksIn,List.filter_map,Function.comp_def,List.length_map,ha,hb,
    and_self]

private theorem total (N : ℕ) :
    (∑ p ∈ V20.survivors N, due N p) =
      (∑ p ∈ V20.survivors N, single (fee ∘ BG12.bin) (labels N p)) +
      2.1509443 * (∑ p ∈ V20.survivors N, ((Duo55.hits (V20.low N (N-p))).choose 3:ℝ)) +
      2.1415096 * BP12.third N (BP12.middle N) + 1.5078614 * second N := by
  rw [BP12.third,second,mul_sum,mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib,
    ← sum_add_distrib]
  refine sum_congr rfl fun p hp ↦ ?_
  rw [BP12.middle,filter_union,card_union_of_disjoint
    ((Article169.BP12.apart N).mono (filter_subset _ _) (filter_subset _ _)),
    BN01.band_card hp (by decide : 1 < 16),BN01.band_card hp (by decide : 2 < 16)]
  simp only [due,unitsDue,labels,single,List.map_map,(counts _).1,(counts _).2,
    Article169.BP12.same _ (by decide : 1 < 3),Article169.BP12.same _ (by decide : 2 < 3),
    Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  ring

private theorem budget (hn : threshold ≤ N) (he : Even N) :
    (∑ p ∈ V20.survivors N, due N p) ≤ 12.902353 * H N * 2.112307 +
      2.1509443 * (0.324884885317 * H N + 3 * totalErr N) +
      2.1415096 * (0.07642 * H N + 3 * totalErr N) +
      1.5078614 * (1.48 * H N + 3 * totalErr N) + 720 * totalErr N := by
  have ha : ∀ j : Fin 16, (fee ∘ BG12.bin) j.val ≤ 150000000 := by decide +kernel
  have hb : (∑ i ∈ range 16, ((fee ∘ BG12.bin) i : ℚ) / 10^7 * BE15.budget i) ≤
      2112307 / 10^6 := by decide +kernel
  have hr := (Rat.cast_le (K := ℝ)).mpr hb
  push_cast at hr
  have h := cost hn he (fee ∘ BG12.bin) (by norm_num : (0:ℝ) ≤ 2.112307)
    (fun i hi ↦ ha ⟨i,hi⟩) (hr.trans (by norm_num))
  rw [total]
  linarith only [h,BP17.explicit_all hn he,BP12.mixed hn he,pair_bound hn he]

private def check (s : List ℕ) : Bool :=
  decide (∀ i ∈ s, 6 ≤ i) ||
    decide (Article169.BG12.fast s ≤ ((24292453 + unitsDue s : ℕ) : ℤ))

private def Valid : Prop :=
  ∀ n : ℕ, n ≤ 7 → (X01.enum Article169.BG12.cost n 1149 0).all check = true

private theorem low_price (cert : Valid) (hp : p ∈ live N)
    (ha : ¬∀ i ∈ (labels N p).map BG12.bin, 6 ≤ i) :
    max (W N (N-p)) 4.7547168 ≤ 2.4292453 + due N p := by
  let s := labels N p
  let t := s.map BG12.bin
  obtain ⟨hc,hr,_⟩ := mem_filter.mp hp
  obtain ⟨hpr,hl,_⟩ := Exceptions.conditions hc hr
  have hm := Nat.sub_lt (hpr.pos.trans hl) hpr.pos
  have hf : 4.7547168 ≤ 2.4292453 + due N p := by
    push Not at ha
    obtain ⟨i,hi,hi'⟩ := ha
    have hx : ∀ j : Fin 6, 23254716 ≤ fee j.val := by decide +kernel
    have h1 : fee i ≤ (t.map fee).sum :=
      List.single_le_sum (fun _ _ ↦ Nat.zero_le _) _ (List.mem_map_of_mem hi)
    have h2 : (23254716:ℝ) ≤ unitsDue t := by
      exact_mod_cast (hx ⟨i,hi'⟩).trans (h1.trans (show (t.map fee).sum ≤ unitsDue t by
        unfold unitsDue; omega))
    change _ ≤ 2.4292453 + (unitsDue t : ℝ) / 10^7
    linarith only [h2]
  refine max_le ?_ hf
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
    simp only [check,Bool.or_eq_true,decide_eq_true_eq] at hu
    have hx := (Article169.BP12.envelope hs hb).trans (hu.resolve_left ha)
    have hx' : (units s:ℝ) ≤ 24292453 + (unitsDue t:ℝ) := by exact_mod_cast hx
    rw [W,ite_eq_left hr,V20.units_low]
    change (units s:ℝ) / 10^7 ≤ 2.4292453 + (unitsDue t:ℝ) / 10^7
    linarith only [hx']
  · exact (le_of_not_gt hw).trans ((by norm_num : (0:ℝ) ≤ 4.7547168).trans hf)

private theorem pay_cap (hp : p ∈ live N) : pay (charge N) (N-p) ≤ 4.7547168 := by
  obtain ⟨hc,hr,_⟩ := mem_filter.mp hp
  obtain ⟨hpr,hl,_⟩ := Exceptions.conditions hc hr
  exact (U17.pay_le (Nat.sub_lt (hpr.pos.trans hl) hpr.pos)).trans (by norm_num)

/-- The unspent part after reserving the larger of the word and the full payment cap. -/
def credit (N : ℕ) := ∑ p ∈ live N,
  max 0 (2.4292453 + due N p - max (W N (N-p)) 4.7547168)

theorem credit_nonneg (N : ℕ) : 0 ≤ credit N :=
  sum_nonneg fun _ _ ↦ le_max_left _ _

private theorem tariff (cert : Valid) (hn : threshold ≤ N) (he : Even N) :
    Top.total N + 18 * (OffDiagonal.count N:ℝ) + credit N ≤
      186.819 * H N + 761 * totalErr N := by
  unfold credit
  refine le_trans (pool hn he (b := 2.4292453) (by norm_num) (by norm_num) _
    (due N) (fun _ ↦ by unfold due; positivity) ?_) ?_
  · intro p hp
    have hc : bill N p ≤ max (W N (N-p)) 4.7547168 :=
      max_le (max_le (le_max_left _ _) (le_trans (by norm_num) (le_max_right _ _)))
        ((pay_cap hp).trans (le_max_right _ _))
    rw [add_max]
    have hd : 0 ≤ due N p := by unfold due; positivity
    by_cases ha : ∀ i ∈ (labels N p).map BG12.bin, 6 ≤ i
    · rw [ite_eq_left (show p ∈ high N from Article169.BG12.high_of_all hn hp ha)]
      exact max_le (by linarith only [high_bill hp ha,hd]) (by linarith only [hc])
    · have hh : (0:ℝ) ≤ if p ∈ high N then 18-2.4292453 else 0 := by split <;> norm_num
      exact max_le (by linarith only [low_price cert hp ha,hc,hh]) (by linarith only [hc,hh])
  · linarith only [budget hn he,Band55.total_nonneg N,P13.hpos (above hn)]

/-! Joint comparison with the signed sum. -/

open private Article169.BG12.mem_words Article169.BG12.words from Route57.G12

private def pad (i : ℕ) : ℕ := [0,0,0,10754717,14716981,22641509].getD i 0

private def floorScore (s : List ℕ) :=
  BE10.graded true s + BE10.extra s + BP16.gain (Duo55.hits s) (s.count 0)

private theorem mono (u s : List ℕ) (hs : u.Sublist s) :
    BE10.graded true s ≤ BE10.graded true u := by
  have h1 := (hs.map Duo55.fee).sum_le_sum (by
    intro z hz
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hz
    exact Int.natCast_nonneg _)
  have h2 := ((List.sublistsLen_sublist_of_sublist 2 hs).map (BE10.debitPair true)).sum_le_sum
    (by
      intro z hz
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hz
      exact (BE10.debitPair_bounds true i).1)
  unfold BE10.graded
  omega

private theorem earlyCap (s : List ℕ) (hs : s.Pairwise (· ≤ ·)) (hl : s.length ≤ 11)
    (ha : ¬∀ i ∈ s.map BG12.bin, 6 ≤ i) :
    floorScore s ≤ 47547170 + ((s.map pad).sum:ℤ) := by
  let u := s.filter (· < 3)
  have hu : u.Sublist s := List.filter_sublist
  have hz : u.count 0 = s.count 0 := by simp [u,List.count_filter]
  have he : BE10.extra u = BE10.extra s := by simp [BE10.extra,hz,u]
  have ht : ∀ i ∈ u, i < 3 := fun _ h ↦ of_decide_eq_true (List.mem_filter.mp h).2
  have hm := mono _ _ hu
  change BE10.graded true s + BE10.extra s + BP16.gain u.length (s.count 0) ≤ _
  rw [← he,← hz]
  by_cases h : u = []
  · push Not at ha
    obtain ⟨j,hj,hj'⟩ := ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hj
    have hi' : i < 6 := by unfold BG12.bin at hj'; split_ifs at hj' <;> omega
    have hi3 : 3 ≤ i := le_of_not_gt fun hlt ↦
      (List.filter_eq_nil_iff.mp h i hi (decide_eq_true hlt)).elim
    have hm' := mono [i] s (List.singleton_sublist.mpr hi)
    have hp : pad i ≤ (s.map pad).sum :=
      List.single_le_sum (fun _ _ ↦ Nat.zero_le _) _ (List.mem_map_of_mem hi)
    have hc : BE10.graded true [i] ≤ 47547170 + (pad i:ℤ) := by
      interval_cases i <;> decide +kernel
    rw [h,show BE10.extra [] = 0 by rfl,show BP16.gain ([] : List ℕ).length (([] : List ℕ).count 0) = 0 by rfl]
    omega
  have hc : ∀ n : Fin 12, ∀ v ∈ Article169.BG12.words 3 n.val, v ≠ [] →
      BE10.graded true v + BE10.extra v + BP16.gain v.length (v.count 0) ≤ 47547170 := by
    decide +kernel
  have hmem := Article169.BG12.mem_words (by decide : 3 ≤ 25) (hs.sublist hu) rfl ht
  have hx := hc ⟨u.length,Nat.lt_succ_of_le (hu.length_le.trans hl)⟩ u hmem h
  omega

/-- Nonnegative part of the exact score beyond the moment lower estimate. -/
def reserve (N p : ℕ) : ℝ :=
  let s := labels N p
  ((BP16.credit s : ℝ) - (BP16.gain (Duo55.hits s) (s.count 0) : ℝ)) / 10^7

theorem reserve_nonneg (hp : p ∈ V20.survivors N) : 0 ≤ reserve N p :=
  div_nonneg (sub_nonneg.mpr (Int.cast_le.mpr (BP16.point hp))) (by norm_num)

private theorem cancel (hn : threshold ≤ N) (he : Even N) :
    Top.total N + 18 * (OffDiagonal.count N:ℝ) -
      (∑ p ∈ live N, reserve N p) ≤ 172.707 * H N + 750 * totalErr N := by
  have ha : ∀ j : Fin 16, pad j.val ≤ 150000000 := by decide +kernel
  have hb : (∑ i ∈ range 16, (pad i : ℚ) / 10^7 * BE15.budget i) ≤
      375889 / 10^6 := by decide +kernel
  have hr := (Rat.cast_le (K := ℝ)).mpr hb
  push_cast at hr
  have h := cost hn he pad (by norm_num : (0:ℝ) ≤ 0.375889)
    (fun i hi ↦ ha ⟨i,hi⟩) (hr.trans (by norm_num))
  rw [sub_eq_add_neg,← sum_neg_distrib]
  refine le_trans (pool hn he (b := 4.754717) (by norm_num) (by norm_num)
    (fun p ↦ -reserve N p) (fun p ↦ single pad (labels N p))
    (fun _ ↦ by unfold single; positivity) ?_) ?_
  · intro p hp
    have hv := incl hn hp
    have hx := reserve_nonneg hv
    have hd : 0 ≤ single pad (labels N p) := by unfold single; positivity
    by_cases hi : ∀ i ∈ (labels N p).map BG12.bin, 6 ≤ i
    · rw [ite_eq_left (show p ∈ high N from Article169.BG12.high_of_all hn hp hi)]
      linarith only [high_bill hp hi,hx,hd]
    refine le_trans ?_ (le_add_of_nonneg_right (by split <;> norm_num))
    rw [bill,V17.positive,add_comm (max _ _) _,add_max,add_max]
    refine max_le (max_le ?_ (by linarith only [hx,hd])) (by linarith only [pay_cap hp,hx,hd])
    have hu := earlyCap (labels N p)
      ((List.pairwise_insertionSort (· ≤ ·) _).sublist List.filter_sublist)
      (Article169.BN16.length_le hv) hi
    have hz := (Int.cast_le (R := ℝ)).mpr hu
    rw [W,ite_eq_left (mem_filter.mp hv).2,V20.units_low]
    simp only [reserve,labels,BP16.credit,single,floorScore] at hz ⊢
    simp only [Int.cast_add,Int.cast_sub,Int.cast_natCast,Int.cast_ofNat] at hz ⊢
    linarith only [hz]
  · linarith only [h,Band55.total_nonneg N,P13.hpos (above hn)]

private theorem signed (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    55.87604445293 * H N + 5.3207547 * Third58.refund N +
      (∑ p ∈ live N, reserve N p) < sumAP N (small N ordinary) (Joint.combined N) := by
  have hr := sum_le_sum_of_subset_of_nonneg (f := reserve N) (incl hn)
    (fun _ hp _ ↦ reserve_nonneg hp)
  have hm : (∑ p ∈ V20.survivors N, reserve N p) =
      BP16.refund N - (9.4572329 * Duo55.moments N +
        7.5238993 * (∑ p ∈ V20.survivors N, ((Anchor57.start N p).card.choose 2:ℝ)) -
        7.4553785 * (∑ p ∈ V20.survivors N, ((Duo55.hits (V20.low N (N-p))).choose 3:ℝ)) -
        13.5534728 * Base58.triples N) := by
    rw [BP16.refund,Duo55.moments,Base58.triples,mul_sum,mul_sum,mul_sum,mul_sum,
      ← sum_add_distrib,← sum_sub_distrib,← sum_sub_distrib,← sum_sub_distrib]
    refine sum_congr rfl fun p hp ↦ ?_
    rw [BN01.card hn hp]
    simp only [reserve,labels,BP16.gain]
    push_cast
    ring
  have hx : 6.699855912831 * H N + (∑ p ∈ live N, reserve N p) < BP16.refund N := by
    linarith only [hm,hr,BG08.explicit_lower hn he,BP08.explicit_lower hn he,
      BP17.explicit000 hn he,BP17.explicit_all hn he,Band55.small_error hn hb,P13.hpos (above hn)]
  rw [← BP16.ledger hn]
  linarith only [Integrated56.root hn he hb,BE15.singles hn he hb,BN05.pair_bound hn he,
    BP17.explicit000 hn he,Band55.small_error hn hb,hx,P13.hpos (above hn)]

/-- Subtract the shared reserve before bounding either term. -/
theorem gap (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    Top.total N + 18 * (OffDiagonal.count N:ℝ) + 5.3207547 * Third58.refund N -
      sumAP N (small N ordinary) (Joint.combined N) < 116.830956 * H N := by
  linarith only [cancel hn he,signed hn he hb,Band55.small_error hn hb,P13.hpos (above hn)]

set_option maxHeartbeats 650000000 in
private theorem certified : Valid := by
  intro n hn
  interval_cases n <;> decide +kernel

theorem joint_error (hn : threshold ≤ N) (he : Even N) :
    Top.total N + 18 * (OffDiagonal.count N:ℝ) + credit N ≤
      186.819 * H N + 761 * totalErr N :=
  tariff certified hn he

theorem joint (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    Top.total N + 18 * (OffDiagonal.count N:ℝ) + credit N ≤ 186.819001 * H N := by
  linarith only [joint_error hn he,Band55.small_error hn hb,P13.hpos (above hn)]

open Filter in
theorem eventual : ∀ᶠ N : ℕ in atTop, Even N →
    Top.total N + 18 * (OffDiagonal.count N:ℝ) + credit N ≤ 186.819001 * H N ∧
    Top.total N + 18 * (OffDiagonal.count N:ℝ) + 5.3207547 * Third58.refund N -
      sumAP N (small N ordinary) (Joint.combined N) < 116.830956 * H N := by
  filter_upwards [Prefix54.eventual,eventually_ge_atTop threshold] with N hb hn he
  exact ⟨joint hn he hb,gap hn he hb⟩

end Article169.BQ12
