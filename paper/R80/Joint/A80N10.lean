import Close79
import A79N10

/-! Separate the fourth rank before charging the remaining bands.
Above the first three levels only fifteen percent of the actual
B76N10 debit is needed to pay the entire fourth rank. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 35000000
open scoped Classical
namespace Article169.A80N10
open Finset Sift Tables Angle Pricing Charge55
open A79N10 (rest rows shortCount labelRate remaining deductions avoids)
open B76N10 (debit wt window)
open Next75A17 (pairErr tripleErr)
open B76N17 (singleErr)
open private Article169.A78N10.hit from A78N10
open private Article169.B76N10.facts from B76N10
open private Article169.B76N06.unitsDue from B76N06
open private Article169.BG12.words Article169.BG12.mem_words Article169.BG12.fast from Route57.G12
open private Article169.BP12.envelope from Route59.P12
open private Article169.A79N10.ticket Article169.A79N10.surv from A79N10
variable {N p q i : ℕ}

private theorem live_row (hp : p ∈ rest N) :
    p ∈ live N ∧ (N-p).primeFactorsList.length ∈ Ico 3 5 :=
  mem_filter.mp (mem_sdiff.mp (mem_sdiff.mp hp).1).1

private theorem clean_row (hn : threshold ≤ N) (hp : p ∈ rest N) :
    p ∈ Base57.clean N :=
  mem_inter.mpr ⟨Article169.A79N10.surv hn hp,(mem_filter.mp (live_row hp).1).1⟩

private def lack (i : ℕ) := 424 - X08.pr i

private theorem discrete (s : List ℕ) (hb : ∀ i ∈ s, i < 25) :
    let t := s.filter (· < 16)
    (t.map X08.pr).sum + 338 * (s.length - t.length) ≤ (s.map X08.pr).sum := by
  dsimp only
  induction s with
  | nil => simp
  | cons i s ih =>
    have hi := hb i (by simp)
    specialize ih (fun j hj ↦ hb j (List.mem_cons_of_mem _ hj))
    by_cases hl : i < 16
    · simp only [List.filter_cons,decide_eq_true hl,ite_true,List.map_cons,List.sum_cons,
        List.length_cons,Nat.succ_sub_succ_eq_sub]
      omega
    · have hu : 338 ≤ X08.pr i := X08.pr_mono 16 i (by omega) hi
      simp [hl]
      omega

private theorem forced (hn : threshold ≤ N) (hp : p ∈ rest N)
    (hk : (N-p).primeFactorsList.length = 4) :
    547 < (((V20.low N (N-p)).map lack).sum:ℝ) + 6.8972 * debit N p := by
  have hs := Article169.A79N10.surv hn hp
  have hr := (mem_filter.mp hs).2
  obtain ⟨hp',hlt,_⟩ := Exceptions.conditions (mem_filter.mp (live_row hp).1).1 hr
  have hm := Nat.sub_lt (hp'.pos.trans hlt) hp'.pos
  have hb : V04.size N (N-p) < 1 := by
    rw [V04.size,div_lt_one (Real.log_pos (by exact_mod_cast hr.1.trans hm))]
    exact Real.log_lt_log (by exact_mod_cast zero_lt_one.trans hr.1) (by exact_mod_cast hm)
  obtain ⟨hc,hsize⟩ := BG19.clean_sizes (clean_row hn hp)
  rw [hk] at hc
  let T := (N-p).primeFactors
  let C := (window N).filter fun q ↦ q ∣ N-p
  have hlow : (((V20.low N (N-p)).map lack).sum:ℝ) =
      ∑ q ∈ T, if q ∈ Thin.latePrimes N then (lack (level N q):ℝ) else 0 := by
    rw [((F09.low_perm hn hr).map lack).sum_eq,List.map_map,sum_map_toList,
      Nat.cast_sum,sum_filter]
    rfl
  have hsub : (∑ q ∈ T, if q ∈ C then wt N q else 0) ≤ ∑ q ∈ C, wt N q := by
    rw [← sum_filter]
    exact sum_le_sum_of_subset_of_nonneg (fun _ hq ↦ (mem_filter.mp hq).2)
      (fun _ ht _ ↦ sub_nonneg.mpr (Article169.B76N10.facts (mem_filter.mp ht).1).2.2.2.le)
  have h : (∑ _q ∈ T, (424:ℝ)) ≤
      (∑ q ∈ T, if q ∈ Thin.latePrimes N then (lack (level N q):ℝ) else 0) +
      1149 * (∑ q ∈ T, V04.size N q) + 1149 * (∑ q ∈ C, wt N q) := by
    refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left hsub (by norm_num)))
    rw [mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
    refine sum_le_sum fun q hq ↦ ?_
    have hnn : 0 ≤ (if q ∈ C then wt N q else 0) := by
      split
      · rename_i ht
        exact sub_nonneg.mpr (Article169.B76N10.facts (mem_filter.mp ht).1).2.2.2.le
      · exact le_rfl
    by_cases hl : q ∈ Thin.latePrimes N
    · rw [ite_eq_left hl]
      have hu : (X08.pr (level N q):ℝ) ≤ 1149 * V04.size N q := by
        rw [V04.size,← mul_div_assoc,le_div_iff₀ (Real.log_pos (by exact_mod_cast hr.1.trans hm))]
        exact X08.price hm hr hq
      have hv : (424:ℝ) ≤ (lack (level N q):ℝ) + X08.pr (level N q) := by
        exact_mod_cast (show 424 ≤ lack (level N q) + X08.pr (level N q) by unfold lack; omega)
      linarith only [hu,hv,hnn]
    rw [ite_eq_right hl]
    by_cases hu : V04.size N q < 0.36935
    · have hw := Article169.A78N10.hit hs hq (F04.level16_iff.mp (le_of_not_gt
        (fun h ↦ hl ((F09.level_iff_late hn hr hq).mp h)))) hu
      rw [ite_eq_left (show q ∈ C from hw)]
      unfold wt
      linarith only
    linarith only [hnn,le_of_not_gt hu]
  rw [← hlow,sum_const,nsmul_eq_mul] at h
  unfold T C at h
  rw [hc,hsize] at h
  norm_num only [Nat.cast_ofNat] at h
  have hnn := A78N10.debit_nonneg N p
  unfold debit at hnn ⊢
  linarith only [h,hb,hnn]

private def test4 (s : List ℕ) : Bool :=
  if (s.map X08.pr).sum + 338 * (4 - s.length) < 1149 ∧
      (s.all fun i ↦ decide (3 ≤ i)) = true then
    let t := s.map BG12.bin
    let w := max (Article169.BG12.fast t) 0 - (Article169.B76N06.unitsDue t:ℤ)
    decide (0 < w → 46 * w + 10000000 * ((s.map lack).sum:ℤ) ≤ 5470000000)
  else true

set_option maxHeartbeats 400000000 in
private theorem cert4 : ∀ n : Fin 5, (Article169.BG12.words 16 n.val).all test4 = true := by
  decide +kernel

def net (N p : ℕ) := U20.residual N (N-p) - B76N06.due N p

/-- The bound uses the actual window debit on this row. -/
theorem fourth (hn : threshold ≤ N) (hp : p ∈ rest N)
    (hk : (N-p).primeFactorsList.length = 4) : net N p ≤ 0.15 * debit N p := by
  let s := V20.low N (N-p)
  let t := s.map BG12.bin
  have hl := (live_row hp).1
  obtain ⟨he,hb,hc⟩ := X08.budget hl
  rw [hk] at he
  have hm : s.Pairwise (· ≤ ·) :=
    (List.pairwise_insertionSort (· ≤ ·) _).sublist List.filter_sublist
  have hi : ∀ i ∈ s, i < 16 := fun _ h ↦ ((A79N10.rest_labels hp).2 _ h).2
  have hd := discrete _ hb
  dsimp only at hd
  rw [he] at hd
  have hpr : (s.map X08.pr).sum + 338 * (4 - s.length) < 1149 := hd.trans_lt hc
  have hall : (s.all fun i ↦ decide (3 ≤ i)) = true :=
    List.all_eq_true.mpr fun i h ↦ decide_eq_true ((A79N10.rest_labels hp).2 i h).1
  have hlen : s.length < 5 := (List.length_filter_le _ _).trans_lt (by rw [he]; decide)
  have h := List.all_eq_true.mp (cert4 ⟨s.length,hlen⟩) s
    (Article169.BG12.mem_words (by decide : 16 ≤ 25) hm rfl hi)
  simp only [test4,hpr,hall,and_self,ite_true,decide_eq_true_eq] at h
  have hn' := A78N10.debit_nonneg N p
  have hpay : 0 ≤ pay (charge N) (N-p) := sum_nonneg fun i _ ↦ charge_nonneg N i _
  have hv : net N p ≤ ((max (Article169.BG12.fast t) 0 -
      (Article169.B76N06.unitsDue t:ℤ):ℤ):ℝ) / 10^7 := by
    rw [net,U20.residual,W,ite_eq_left (mem_filter.mp hl).2.1,V20.units_low]
    have hw := (Int.cast_le (R:=ℝ)).mpr
      ((Article169.BP12.envelope hm hi).trans (le_max_left _ (0:ℤ)))
    have hz := (Int.cast_le (R:=ℝ)).mpr (le_max_right (Article169.BG12.fast t) 0)
    change max ((units s:ℝ) / 10^7 - pay (charge N) (N-p)) 0 -
      (Article169.B76N06.unitsDue t:ℝ) / 10^7 ≤ _
    dsimp only [t] at hw hz ⊢
    push_cast at hw hz ⊢
    rw [sub_le_iff_le_add]
    apply max_le <;> linarith only [hw,hz,hpay]
  by_cases hh : 0 < net N p
  · have hpos : 0 < max (Article169.BG12.fast t) 0 - (Article169.B76N06.unitsDue t:ℤ) := by
      have hz := (lt_div_iff₀ (show (0:ℝ) < 10^7 by norm_num)).mp (hh.trans_le hv)
      rw [zero_mul] at hz
      exact_mod_cast hz
    have hq := (Int.cast_le (R:=ℝ)).mpr (h hpos)
    have hf := forced hn hp hk
    change 547 < ((s.map lack).sum:ℝ) + 6.8972 * debit N p at hf
    dsimp only [t] at hv
    generalize (s.map lack).sum = L at hq hf
    push_cast at hq hv
    linarith only [hq,hf,hv,hn']
  linarith only [le_of_not_gt hh,hn']

/-- Charge one ten-millionth on level six for the exact (6,7)
rounding term. The full level eight is paid even on singleton rows. -/
def tariff (i : ℕ) : ℕ :=
  [0,0,0,0,0,0,1,0,87169811,0,0,2830189,9622643,19811321,27735849,0].getD i 0

def toll (N p : ℕ) := (((V20.low N (N-p)).map tariff).sum:ℝ) / 10^7

private def price2 (s : List ℕ) : Bool :=
  if s.all (fun i ↦ decide (3 ≤ i)) then
    let v := max (units s) 0 - (Article169.B76N06.unitsDue (s.map BG12.bin):ℤ)
      - ((s.map tariff).sum:ℤ)
    decide (v ≤ 0 ∨ (15 ∈ s ∧ 8 ∉ s ∧ v ≤ 116603774))
  else true

set_option maxHeartbeats 300000000 in
private theorem cert2 : (Article169.BG12.words 16 2).all price2 = true := by
  decide +kernel

private theorem third_length (hn : threshold ≤ N) (hp : p ∈ rest N)
    (hk : (N-p).primeFactorsList.length = 3) :
    (V20.low N (N-p)).length ≤ 2 := by
  have h := BG19.two_low hn (mem_filter.mpr ⟨(live_row hp).1,hk⟩)
  rw [BG19.lowFactors,← F04.smallCount_eq] at h
  exact h

private theorem residual_le (hp : p ∈ rest N) :
    U20.residual N (N-p) ≤ (max (units (V20.low N (N-p))) 0:ℤ) / (10^7:ℝ) := by
  have hpay : 0 ≤ pay (charge N) (N-p) := sum_nonneg fun i _ ↦ charge_nonneg N i _
  rw [U20.residual,W,ite_eq_left (mem_filter.mp (live_row hp).1).2.1,V20.units_low]
  generalize units (V20.low N (N-p)) = u
  push_cast
  apply max_le <;> linarith only [le_max_left (u:ℝ) 0,le_max_right (u:ℝ) 0,hpay]

theorem two_labels (hp : p ∈ rest N) (h2 : (V20.low N (N-p)).length = 2)
    (h : toll N p < net N p) :
    15 ∈ V20.low N (N-p) ∧ 8 ∉ V20.low N (N-p) ∧ net N p - toll N p ≤ 11.6603774 := by
  let s := V20.low N (N-p)
  have hs : s.Pairwise (· ≤ ·) :=
    (List.pairwise_insertionSort (· ≤ ·) _).sublist List.filter_sublist
  have hb : ∀ i ∈ s, i < 16 := fun i hi ↦ ((A79N10.rest_labels hp).2 i hi).2
  have hall : (s.all fun i ↦ decide (3 ≤ i)) = true :=
    List.all_eq_true.mpr fun i hi ↦ decide_eq_true ((A79N10.rest_labels hp).2 i hi).1
  have ht := List.all_eq_true.mp cert2 s
    (Article169.BG12.mem_words (by decide : 16 ≤ 25) hs h2 hb)
  simp only [price2,hall,ite_true,decide_eq_true_eq] at ht
  let v := max (units s) 0 - (Article169.B76N06.unitsDue (s.map BG12.bin):ℤ)
      - ((s.map tariff).sum:ℤ)
  have hv : net N p - toll N p ≤ (v:ℝ) / 10^7 := by
    have hr := residual_le hp
    change U20.residual N (N-p) ≤ (max (units s) 0:ℤ) / (10^7:ℝ) at hr
    change U20.residual N (N-p) - (Article169.B76N06.unitsDue (s.map BG12.bin):ℝ)/10^7 -
      ((s.map tariff).sum:ℝ) / 10^7 ≤ (v:ℝ) / 10^7
    unfold v
    generalize (s.map tariff).sum = T
    push_cast at hr ⊢
    linarith only [hr]
  rcases ht with hz|⟨ha,hb',hc⟩
  · have hn' : (v:ℝ) ≤ 0 := by exact_mod_cast (show v ≤ 0 from hz)
    linarith only [hn',h,hv]
  have hn' : (v:ℝ) ≤ 116603774 := by exact_mod_cast (show v ≤ 116603774 from hc)
  exact ⟨ha,hb',by linarith only [hn',hv]⟩

def deficit (N p : ℕ) := net N p - toll N p - debit N p

def pending (N : ℕ) := (rest N).filter fun p ↦ 0 < deficit N p
def expense (N : ℕ) := ∑ p ∈ pending N, deficit N p

def returned (N : ℕ) := ∑ p ∈ rest N \ pending N, -deficit N p

def fours (N : ℕ) := (rest N).filter fun p ↦ (N-p).primeFactorsList.length = 4

private theorem toll_nn (N p : ℕ) : 0 ≤ toll N p := by unfold toll; positivity

theorem returned_fourth (hn : threshold ≤ N) :
    0.85 * (∑ p ∈ fours N, debit N p) + (∑ p ∈ fours N, toll N p) ≤ returned N := by
  have ht (p : ℕ) (hp : p ∈ fours N) : 0.85 * debit N p + toll N p ≤ -deficit N p := by
    unfold deficit
    linarith only [fourth hn (mem_filter.mp hp).1 (mem_filter.mp hp).2]
  have hs : fours N ⊆ rest N \ pending N := by
    intro p hp
    refine mem_sdiff.mpr ⟨(mem_filter.mp hp).1, fun hh ↦ ?_⟩
    linarith only [ht p hp,(mem_filter.mp hh).2,A78N10.debit_nonneg N p,toll_nn N p]
  rw [mul_sum,← sum_add_distrib]
  exact (sum_le_sum ht).trans (sum_le_sum_of_subset_of_nonneg hs fun p hp _ ↦
    neg_nonneg.mpr (le_of_not_gt fun hh ↦ (mem_sdiff.mp hp).2
      (mem_filter.mpr ⟨(mem_sdiff.mp hp).1,hh⟩)))

theorem returned_nn (hn : threshold ≤ N) : 0 ≤ returned N :=
  (add_nonneg (mul_nonneg (by norm_num) (sum_nonneg fun p _ ↦ A78N10.debit_nonneg N p))
    (sum_nonneg fun p _ ↦ toll_nn N p)).trans (returned_fourth hn)

theorem third (hn : threshold ≤ N) (hp : p ∈ pending N) : (N-p).primeFactorsList.length = 3 := by
  obtain ⟨hr,hh⟩ := mem_filter.mp hp
  have hk := mem_Ico.mp (live_row hr).2
  by_contra! h
  have he : (N-p).primeFactorsList.length = 4 := by omega
  unfold deficit at hh
  linarith only [hh,fourth hn hr he,A78N10.debit_nonneg N p,toll_nn N p]

private theorem singleton (hp : p ∈ rest N) (h : V20.low N (N-p) = [i]) :
    net N p - toll N p ≤ ((Article169.A79N10.ticket i:ℝ) - tariff i) / 10^7 := by
  have hh := A79N10.label_price hp (show i ∈ V20.low N (N-p) by simp [h])
  unfold net toll
  rw [h,List.map_singleton,List.sum_singleton]
  unfold labelRate at hh
  linarith only [hh]

/-- The fourth rank is gone. With no level 15 only a singleton
survives, and even that singleton cannot be level 8. -/
theorem shape (hn : threshold ≤ N) (hp : p ∈ pending N) :
    (N-p).primeFactorsList.length = 3 ∧ 8 ∉ V20.low N (N-p) ∧
    ((15 ∈ V20.low N (N-p) ∧
        ((V20.low N (N-p) = [15] ∧ net N p - toll N p ≤ 14.8301887) ∨
         ((V20.low N (N-p)).length = 2 ∧ net N p - toll N p ≤ 11.6603774))) ∨
      (∃ i, 3 ≤ i ∧ i < 15 ∧ V20.low N (N-p) = [i] ∧ net N p - toll N p ≤ 9)) := by
  obtain ⟨hr,hh⟩ := mem_filter.mp hp
  have hk := third hn hp
  have hl := third_length hn hr hk
  have hpos : toll N p < net N p := by
    unfold deficit at hh
    linarith only [hh,A78N10.debit_nonneg N p]
  refine ⟨hk,?_⟩
  by_cases ht : (V20.low N (N-p)).length = 2
  · obtain ⟨ha,hb,hc⟩ := two_labels hr ht hpos
    exact ⟨hb,Or.inl ⟨ha,Or.inr ⟨ht,hc⟩⟩⟩
  have hnz := List.length_pos_iff.mpr (A79N10.rest_labels hr).1
  obtain ⟨i,hi⟩ := List.length_eq_one_iff.mp
    (show (V20.low N (N-p)).length = 1 by omega)
  obtain ⟨hl',hu⟩ := (A79N10.rest_labels hr).2 i (by simp [hi])
  have hb := singleton hr hi
  have he : i ≠ 8 := by
    rintro rfl
    norm_num [Article169.A79N10.ticket,tariff,V20.debits,List.getD] at hb
    linarith only [hb,hpos]
  refine ⟨by simp [hi,Ne.symm he],?_⟩
  by_cases hz : i = 15
  · subst i
    refine Or.inl ⟨by simp [hi],Or.inl ⟨hi,?_⟩⟩
    norm_num [Article169.A79N10.ticket,tariff,V20.debits,List.getD] at hb
    linarith only [hb]
  refine Or.inr ⟨i,hl',by omega,hi,?_⟩
  have htab : ∀ j : Fin 15, Article169.A79N10.ticket j.val ≤ 90000000 + tariff j.val := by
    decide +kernel
  have hv := (Nat.cast_le (α:=ℝ)).mpr (htab ⟨i,by omega⟩)
  dsimp only at hv
  push_cast at hv
  linarith only [hv,hb]

theorem no_low_window (hn : threshold ≤ N) (hp : p ∈ pending N)
    (h15 : 15 ∉ V20.low N (N-p)) (hq : q ∈ (N-p).primeFactors)
    (hl : 0.2945 ≤ V04.size N q) : 0.315325 < V04.size N q := by
  by_contra! hu
  obtain ⟨i,_,_,_,hb⟩ := (shape hn hp).2.2.resolve_left (fun h ↦ h15 h.1)
  have hs := Article169.A79N10.surv hn (mem_filter.mp hp).1
  have hw := Article169.A78N10.hit hs hq hl (by linarith only [hu])
  have h := single_le_sum (f := wt N)
    (fun _ ht ↦ sub_nonneg.mpr (Article169.B76N10.facts (mem_filter.mp ht).1).2.2.2.le) hw
  have hf := (mem_filter.mp hp).2
  unfold deficit debit at hf
  unfold wt at h hf
  linarith only [hu,h,hb,hf]

open private Article169.A79N10.local_single Article169.A79N10.localErr from A79N10

private theorem toll_sum (hn : threshold ≤ N) :
    (∑ p ∈ V20.survivors N, toll N p) =
      ∑ i ∈ range 16, (tariff i:ℝ) / 10^7 * J12a.bandCount N i := by
  rw [BD13.by_level hn]
  simp only [S14.count,← sum_boole,mul_sum]
  rw [sum_comm (s := Thin.latePrimes N)]
  refine sum_congr rfl fun p hp ↦ ?_
  have hr := (mem_filter.mp hp).2
  have h := ((F09.low_perm hn hr).map tariff).sum_eq
  have ht : ((N-p).primeFactors.filter fun q ↦ q ∈ Thin.latePrimes N) =
      (Thin.latePrimes N).filter fun q ↦ q ∣ N-p := by
    ext q
    simp only [mem_filter]
    exact ⟨fun h ↦ ⟨h.2,Nat.dvd_of_mem_primeFactors h.1⟩,fun h ↦
      ⟨Nat.mem_primeFactors.mpr ⟨(F18.mem_late.mp h.1).1,h.2,(zero_lt_one.trans hr.1).ne'⟩,h.1⟩⟩
  rw [toll,h,ht,List.map_map,sum_map_toList,Nat.cast_sum,sum_div,sum_filter]
  simp only [Function.comp_apply,mul_ite,mul_one,mul_zero]

theorem toll_budget (hn : threshold ≤ N) (he : Even N) :
    (∑ p ∈ V20.survivors N, toll N p) ≤
      5.77560658 * H N + 8.7169811 * singleErr N := by
  rw [toll_sum hn]
  have hc : (∑ i ∈ range 16, (tariff i:ℚ) / 10^7 * BE15.budget i) ≤
      0.447640256378 := by decide +kernel
  have hc' := (Rat.cast_le (K:=ℝ)).mpr hc
  push_cast at hc'
  have hl : ∀ i ∈ range 16, tariff i ≤ 87169811 := by decide +kernel
  have ht : (∑ i ∈ range 16, Article169.A79N10.localErr N i) ≤ singleErr N := by
    unfold Article169.A79N10.localErr J12a.band singleErr
    rw [sum_fiberwise_eq_sum_filter]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ abs_nonneg _
  have h0 := mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  refine le_trans ?_ (add_le_add ((mul_le_mul_of_nonneg_right hc' h0).trans
    (by linarith only [R66A10.scale hn he,P13.hpos (above hn)]))
    (mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 8.7169811)))
  rw [sum_mul,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i hi ↦ ?_
  have hu : (tariff i:ℝ) / 10^7 ≤ 8.7169811 := by
    have hr := (Nat.cast_le (α:=ℝ)).mpr (hl i hi)
    push_cast at hr
    linarith only [hr]
  have hb : 0 ≤ Article169.A79N10.localErr N i := sum_nonneg fun _ _ ↦ abs_nonneg _
  refine (mul_le_mul_of_nonneg_left (Article169.A79N10.local_single hn he (mem_range.mp hi))
    (show 0 ≤ (tariff i:ℝ) / 10^7 by positivity)).trans ?_
  rw [mul_add]
  exact add_le_add (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right hu hb)

def otherDebit (N : ℕ) := B76N10.refund N - ∑ p ∈ rest N, debit N p

theorem otherDebit_nn (hn : threshold ≤ N) : 0 ≤ otherDebit N := by
  have hs : rest N ⊆ V20.survivors N \ A76N10.emptyRows N :=
    fun _ hp ↦ mem_sdiff.mpr ⟨Article169.A79N10.surv hn hp,(mem_sdiff.mp (mem_sdiff.mp hp).1).2⟩
  refine sub_nonneg.mpr ((sum_le_sum_of_subset_of_nonneg hs (fun p _ _ ↦
    A78N10.debit_nonneg N p)).trans (le_add_of_nonneg_right (sum_nonneg ?_)))
  intro p hp
  rw [A76N10.empty_price hp]
  exact sub_nonneg.mpr (A78N10.debit_empty hp)

def otherToll (N : ℕ) := ∑ p ∈ V20.survivors N \ rest N, toll N p

theorem otherToll_nn (N : ℕ) : 0 ≤ otherToll N := sum_nonneg fun _ _ ↦ toll_nn _ _

private theorem balance_raw (hn : threshold ≤ N) :
    A79N10.bill N + deductions N + returned N + otherDebit N + otherToll N ≤
    expense N + 18 * (OffDiagonal.count N:ℝ) + (∑ p ∈ V20.survivors N, toll N p) := by
  have h := A79N10.cut_tail hn ∅
  simp only [remaining,avoids,notMem_empty,false_implies,implies_true,filter_true,
    sum_empty,add_zero] at h
  have hdef : expense N - returned N = ∑ p ∈ rest N, deficit N p := by
    unfold expense returned
    rw [sum_neg_distrib,sum_sdiff_eq_sub (show pending N ⊆ rest N from filter_subset _ _)]
    ring
  have ht : otherToll N = (∑ p ∈ V20.survivors N, toll N p) - ∑ p ∈ rest N, toll N p :=
    sum_sdiff_eq_sub (Article169.A79N10.surv hn)
  unfold deficit net at hdef
  rw [sum_sub_distrib,sum_sub_distrib] at hdef
  unfold A79N10.bill otherDebit
  linarith only [h,hdef,ht]

def reimburse (N : ℕ) := deductions N + returned N + otherDebit N + otherToll N

theorem reimburse_nn (hn : threshold ≤ N) : 0 ≤ reimburse N :=
  add_nonneg (add_nonneg (add_nonneg (A79N10.deductions_nonneg N) (returned_nn hn)) (otherDebit_nn hn)) (otherToll_nn N)


/- The polynomial in A79N10 covers a one-hit coupon. Keep the
difference on every survivor, including triples of level zero. -/
open private Article169.A79N10.one Article169.A79N10.two Article169.A79N10.coupon
  Article169.A79N10.anchor_sub Article169.A79N10.side_sub Article169.A79N10.anchor
  Article169.A79N10.side Article169.A79N10.price from A79N10
open private Article169.BQ16.hits from Route60.Q16
open private Article169.BN16.length_le from Route58.N16
open private Article169.Ledger77.apart from Ledger77
open private Article169.Exchange77.single from Exchange77

private def exactFee (N p : ℕ) :=
  (Article169.A79N10.coupon (V20.low N (N-p)):ℝ) / 10^7

def changeDue (N : ℕ) := A79N10.pot N - ∑ p ∈ V20.survivors N, exactFee N p

private theorem coupon_table : ∀ x y z : Fin 12, x.val + y.val + z.val ≤ 11 →
    (if x.val+y.val+z.val = 1 then Article169.A79N10.one x.val y.val z.val else 0) +
      Article169.A79N10.two x.val y.val z.val + 23773587 * x.val.choose 3 ≤
      Article169.A79N10.one x.val y.val z.val + 118867926 * (x.val+y.val+z.val).choose 3 := by
  decide +kernel

theorem change_lower (hn : threshold ≤ N) :
    2.3773587 * Base58.triples N ≤ changeDue N := by
  unfold changeDue A79N10.pot Base58.triples
  rw [mul_sum,← sum_sub_distrib]
  refine sum_le_sum fun p hp ↦ ?_
  rw [BN01.card hn hp]
  let s := V20.low N (N-p)
  have hk : Duo55.hits s ≤ 11 := (List.length_filter_le _ _).trans (Article169.BN16.length_le hp)
  rw [Article169.BQ16.hits] at hk
  have h := coupon_table ⟨s.count 0,by omega⟩ ⟨s.count 1,by omega⟩ ⟨s.count 2,by omega⟩ hk
  dsimp only at h
  rw [← Article169.BQ16.hits] at h
  change Article169.A79N10.coupon s + Article169.A79N10.two (s.count 0) (s.count 1) (s.count 2) +
    23773587 * (s.count 0).choose 3 ≤ Article169.A79N10.one (s.count 0) (s.count 1) (s.count 2) +
    118867926 * (Duo55.hits s).choose 3 at h
  have hr := (Nat.cast_le (α:=ℝ)).mpr h
  push_cast at hr
  change 2.3773587 * ((s.count 0).choose 3:ℝ) ≤ A79N10.fund s -
    (Article169.A79N10.coupon s:ℝ) / 10^7
  unfold A79N10.fund
  linarith only [hr]

private theorem exact_one (hs : V20.low N (N-p) = [i]) (hi : i ≤ 2) :
    exactFee N p = A79N10.fund (V20.low N (N-p)) := by
  rw [exactFee,hs]
  interval_cases i <;> norm_num [Article169.A79N10.coupon,A79N10.fund,Article169.A79N10.one,
    Article169.A79N10.two,Duo55.hits,Nat.choose]

private theorem exact_anchor (hn : threshold ≤ N) (hp : p ∈ Band59.short N) :
    exactFee N p = 3.1698113 := by
  obtain ⟨r,q,hr,hq,h,_,_,hl,hb,_⟩ := Band59.structure_short hn hp
  obtain ⟨hs,hi⟩ := Article169.Exchange77.single hr hq h
    (by linarith only [hl]) (by linarith only [hb])
  exact (exact_one hs hi).trans (Article169.A79N10.anchor hn hp)

private theorem exact_side (hn : threshold ≤ N) (hp : p ∈ A76N18.short N) :
    exactFee N p = 4.754717 - (if Base57.score N p < 0.003 then 0.7924528 else 0) := by
  obtain ⟨r,q,hr,hq,h,_,_,hl,hb,_⟩ := A76N18.structure_short hn hp
  obtain ⟨hs,hi⟩ := Article169.Exchange77.single hr hq h hl (by linarith only [hb])
  exact (exact_one hs hi).trans (Article169.A79N10.side hn hp)

/-- As in A79N10.incidence, assign the two short classes their exact
complementary weights, charging the smaller coupon on all other rows. -/
theorem incidence (hn : threshold ≤ N) :
    A79N10.earlyNet N + 18 * shortCount N - Ledger77.refund N + changeDue N ≤ A79N10.pot N := by
  have hr : A79N10.earlyNet N ≤ ∑ p ∈ rows N, exactFee N p :=
    sum_le_sum fun _ hp ↦ sub_le_iff_le_add'.mpr (Article169.A79N10.price hp)
  have ha : (∑ p ∈ Band59.short N, exactFee N p) = (Band59.short N).card * (3.1698113:ℝ) := by
    rw [sum_congr rfl (fun p hp ↦ exact_anchor hn hp),sum_const,nsmul_eq_mul]
  have hb : (∑ p ∈ A76N18.short N, exactFee N p) =
      (A76N18.short N).card * (4.754717:ℝ) - (Ledger77.lowerSide N).card * (0.7924528:ℝ) := by
    rw [sum_congr rfl (fun p hp ↦ exact_side hn hp),sum_sub_distrib,← sum_filter,
      sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
    rfl
  have hd : Disjoint (rows N) (Band59.short N ∪ A76N18.short N) := by
    refine disjoint_left.mpr fun p hp hq ↦ ?_
    have hl := (mem_Ico.mp (mem_filter.mp (mem_sdiff.mp (mem_filter.mp hp).1).1).2).1
    exact hl.not_gt ((mem_union.mp hq).elim (fun h ↦ (mem_filter.mp h).2)
      (fun h ↦ (mem_filter.mp h).2))
  have hs : rows N ∪ (Band59.short N ∪ A76N18.short N) ⊆ V20.survivors N :=
    union_subset ((A79N10.rows_sub hn).trans sdiff_subset)
      (union_subset (Article169.A79N10.anchor_sub N) (Article169.A79N10.side_sub N))
  have ht := sum_le_sum_of_subset_of_nonneg (f:=exactFee N) hs (fun _ _ _ ↦ by unfold exactFee; positivity)
  rw [sum_union hd,sum_union (Article169.Ledger77.apart N),ha,hb] at ht
  unfold shortCount Ledger77.refund changeDue
  linarith only [ht,hr]

theorem saved (hn : threshold ≤ N) (he : Even N) :
    0.049351162780756 * H N + 2.3773587 * tripleErr N ≤
      changeDue N + A78N06.splitSaving N := by
  obtain ⟨h,h'⟩ := Next75A17.pure_bounds hn he
  have ht := (le_max_right _ _).trans h
  have hu : 0.049351162780756 * H N ≤ 2.3773587 * Next75A17.cap N := by
    unfold Next75A17.cap
    linarith only [R71A08.base_tight hn he,P13.hpos (above hn),
      div_nonneg (P13.hpos (above hn)).le (Real.log_natCast_nonneg N)]
  unfold A78N06.splitSaving
  linarith only [hu,change_lower hn,ht,h']

/-- This upper bound retains every short-row credit and the unused
part of the window payment, including at least 85% on the fourth rank. -/
theorem marked_upper (hn : threshold ≤ N) (he : Even N) :
    Sieve76.marked N - Ledger77.refund N + 18 * shortCount N + reimburse N + changeDue N ≤
    23.29552858 * H N + expense N + 18 * (OffDiagonal.count N:ℝ) +
      20.6037736 * singleErr N + 8.7169812 * pairErr N + 11.8867926 * tripleErr N := by
  unfold reimburse
  linarith only [A79N10.accounting hn,incidence hn,A79N10.pot_upper hn he,balance_raw hn,toll_budget hn he]

def retained (N : ℕ) := A78N06.saving N - A78N06.splitSaving N + A79N06.rowCredit N +
    21.0283466 * A78N17.plus00 N + 5.0700901 * singleErr N + 20.1266939 * pairErr N

theorem retained_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ retained N := by
  have hs : 0 ≤ singleErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  have hp : 0 ≤ pairErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  unfold retained
  unfold A78N06.saving A78N06.upperSaving
  linarith only [hs,hp,A78N06.pairSaving_lower N,A78N06.tripleSlack_nonneg hn he,
    A78N06.room_nonneg hn he,A78N06.rankSaving_nonneg N,A79N06.rowCredit_nonneg hn he,
    A78N17.plus_nonneg N]

theorem marked_local (hn : threshold ≤ N) (he : Even N) :
    0.374166287808324973607 * H N - 40.504052400000585040524 * totalErr N -
      5.051954500000050519545 * A77N10.restErr N - 9.5094339 * tripleErr N -
      expense N - 18 * (OffDiagonal.count N:ℝ) + 18 * shortCount N + reimburse N +
      retained N < 18 * (D b170 N:ℝ) := by
  have h := A79N06.marked_local hn he
  unfold A77N10.bonus at h
  unfold retained
  have hf : 0 ≤ Third58.refund N := sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  linarith only [h,marked_upper hn he,saved hn he,hf,A77N10.window_nonneg N,R70A12.marked_le N,
    div_nonneg (P13.hpos (above hn)).le (Real.log_natCast_nonneg N)]

theorem marked (hn : threshold ≤ N) (he : Even N) :
    0.374166287808324973607 * H N - 55.065440800000730654408 * totalErr N -
      expense N - 18 * (OffDiagonal.count N:ℝ) + 18 * shortCount N + reimburse N +
      retained N < 18 * (D b170 N:ℝ) := by
  have hp : 0 ≤ pairErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  have hs : 0 ≤ singleErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  linarith only [marked_local hn he,hp,hs,A77N10.joint_error hn he,
    A77N10.partition N,A77N10.window_nonneg N,R70A12.marked_le N]

/- The published fee at the lower edge of level 15 and the two
complementary high factors must be priced together. -/
private theorem low_factor (hp : V20.low N (N-p) = [15]) :
    ∃ q ∈ (N-p).primeFactors, level N q = 15 ∧
      ∀ r ∈ (N-p).primeFactors, r ≠ q → 16 ≤ level N r := by
  have hc : (BG19.lowFactors N p).card = 1 := by
    rw [BG19.lowFactors,← F04.smallCount_eq,Thin.smallCount,hp]; rfl
  obtain ⟨q,hq⟩ := card_eq_one.mp hc
  have ht : q ∈ BG19.lowFactors N p := by rw [hq]; simp
  obtain ⟨h,hl⟩ := mem_filter.mp ht
  have hs : level N q ∈ V20.low N (N-p) := by
    refine List.mem_filter.mpr ⟨?_,decide_eq_true hl⟩
    rw [marks,List.mem_insertionSort]
    exact List.mem_map.mpr ⟨q,List.mem_dedup.mpr
      (Nat.mem_primeFactors_iff_mem_primeFactorsList.mp h),rfl⟩
  rw [hp,List.mem_singleton] at hs
  refine ⟨q,h,hs,?_⟩
  intro r hr hn
  refine le_of_not_gt fun hh ↦ hn (mem_singleton.mp ?_)
  rw [← hq]
  exact mem_filter.mpr ⟨hr,hh⟩

private theorem single_debit (hn : threshold ≤ N) (hp : p ∈ pending N)
    (hq : q ∈ (N-p).primeFactors)
    (hh : ∀ r ∈ (N-p).primeFactors, r ≠ q → 16 ≤ level N r) :
    V04.size N q - 0.2613 < (0.10805/18) * debit N p := by
  have hr := (mem_filter.mp hp).1
  have hs := Article169.A79N10.surv hn hr
  have ht := (mem_filter.mp hs).2
  obtain ⟨hp',hlt,_⟩ := Exceptions.conditions (mem_filter.mp (live_row hr).1).1 ht
  have hm := Nat.sub_lt (hp'.pos.trans hlt) hp'.pos
  have hb : V04.size N (N-p) < 1 := by
    rw [V04.size,div_lt_one (Real.log_pos (by exact_mod_cast ht.1.trans hm))]
    exact Real.log_lt_log (by exact_mod_cast zero_lt_one.trans ht.1) (by exact_mod_cast hm)
  obtain ⟨hc,hsize⟩ := BG19.clean_sizes (clean_row hn hr)
  rw [third hn hp] at hc
  let T := (N-p).primeFactors.erase q
  let C := (window N).filter fun r ↦ r ∣ N-p
  have h : (∑ r ∈ T, wt N r) ≤ ∑ r ∈ C, wt N r := by
    have hi : (∑ r ∈ T, if r ∈ C then wt N r else 0) ≤ ∑ r ∈ C, wt N r := by
      rw [← sum_filter]
      exact sum_le_sum_of_subset_of_nonneg (fun _ h ↦ (mem_filter.mp h).2)
        (fun _ h _ ↦ sub_nonneg.mpr (Article169.B76N10.facts (mem_filter.mp h).1).2.2.2.le)
    refine le_trans (sum_le_sum fun r h ↦ ?_) hi
    split
    · exact le_rfl
    · rename_i ho
      obtain ⟨hne,hm⟩ := mem_erase.mp h
      exact sub_nonpos.mpr (le_of_not_gt fun hu ↦
        ho (Article169.A78N10.hit hs hm (F04.level16_iff.mp (hh r hm hne)) hu))
  have hs' := add_sum_erase (N-p).primeFactors (fun r ↦ V04.size N r) hq
  rw [hsize] at hs'
  have hcard : T.card = 2 := by unfold T; rw [card_erase_of_mem hq,hc]
  unfold wt at h
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,hcard] at h
  norm_num only [Nat.cast_ofNat] at h
  unfold T C at h
  unfold debit wt
  linarith only [h,hb,hs']

private theorem one_segment (hq : q ∈ (N-p).primeFactors)
    (hi : i < 20) (hl : (cuts.getD i 0:ℝ)/1838400000 ≤ V04.size N q)
    (hu : V04.size N q < (cuts.getD (i+1) 0:ℝ)/1838400000) :
    (penalties.getD i 0:ℝ) / 10^7 ≤ pay (charge N) (N-p) := by
  have hv := single_le_sum (f:=fun j ↦ charge N j (N-p))
    (fun j _ ↦ charge_nonneg N j _) (mem_range.mpr hi)
  refine le_trans ?_ hv
  unfold charge
  dsimp only
  refine div_le_div_of_nonneg_right (le_mul_of_one_le_left (Nat.cast_nonneg _) ?_) (by norm_num)
  exact_mod_cast (show 1 ≤ ((N-p).primeFactors.filter fun r : ℕ ↦
    (cuts.getD i 0:ℝ)/1838400000 ≤ Real.log r / Real.log N ∧
    Real.log r / Real.log N < (cuts.getD (i+1) 0:ℝ)/1838400000).card from
      card_pos.mpr ⟨q,mem_filter.mpr ⟨hq,hl,hu⟩⟩)

theorem joint_payment (hn : threshold ≤ N) (hp : p ∈ pending N)
    (h : V20.low N (N-p) = [15]) :
    1.8264604 ≤ pay (charge N) (N-p) + debit N p := by
  obtain ⟨q,hq,hlev,hh⟩ := low_factor h
  have hd := single_debit hn hp hq hh
  have hl : (cuts.getD 0 0:ℝ)/1838400000 ≤ V04.size N q := by
    have hx := Top.edge_le (by decide : 14 < 24) (show 14 < level N q by omega)
    norm_num [V04.size,edges,cuts,List.getD] at hx ⊢
    linarith only [hx]
  by_cases h4 : V04.size N q < (cuts.getD 4 0:ℝ)/1838400000
  · by_cases h1 : V04.size N q < (cuts.getD 1 0:ℝ)/1838400000
    · have hc := one_segment hq (by decide : 0 < 20) hl h1
      norm_num [cuts,penalties,List.getD] at hc hl
      linarith only [hc,hl,hd]
    by_cases h2 : V04.size N q < (cuts.getD 2 0:ℝ)/1838400000
    · have hc := one_segment hq (by decide : 1 < 20) (le_of_not_gt h1) h2
      norm_num [cuts,penalties,List.getD] at hc h1
      linarith only [hc,h1,hd]
    by_cases h3 : V04.size N q < (cuts.getD 3 0:ℝ)/1838400000
    · have hc := one_segment hq (by decide : 2 < 20) (le_of_not_gt h2) h3
      norm_num [cuts,penalties,List.getD] at hc h2
      linarith only [hc,h2,hd]
    have hc := one_segment hq (by decide : 3 < 20) (le_of_not_gt h3) h4
    norm_num [cuts,penalties,List.getD] at hc h3
    linarith only [hc,h3,hd]
  have hpay : 0 ≤ pay (charge N) (N-p) := sum_nonneg fun i _ ↦ charge_nonneg N i _
  norm_num [cuts,List.getD] at h4
  linarith only [hd,h4,hpay]

theorem last_cap (hn : threshold ≤ N) (hp : p ∈ pending N)
    (h15 : 15 ∈ V20.low N (N-p)) : deficit N p ≤ 13.0037283 := by
  have h := (shape hn hp).2.2
  rcases h with ⟨_,⟨h,_⟩|⟨_,ht⟩⟩ | ⟨i,_,hi,hs,_⟩
  · have hW := F06.W_single (mem_filter.mp (live_row (mem_filter.mp hp).1).1).2.1 h
    norm_num [V20.debit,V20.debits,List.getD] at hW
    have hd : 0 ≤ B76N06.due N p := by unfold B76N06.due; positivity
    unfold deficit net U20.residual
    rcases max_choice (W N (N-p) - pay (charge N) (N-p)) 0 with hx|hx <;> rw [hx] <;>
      linarith only [joint_payment hn hp h,hW,hd,toll_nn N p,A78N10.debit_nonneg N p]
  · unfold deficit
    linarith only [ht,A78N10.debit_nonneg N p]
  · rw [hs,List.mem_singleton] at h15
    omega

/- Uniform fallback. All surviving doubletons have a level-15 mark.
Use the new level-15 price for those and for level-15 singletons. -/
open BQ16 (countAt)
open private Article169.A79N10.positive_count
  Article169.A79N10.pair_price Article169.A79N10.scale from A79N10
open private Article169.A76N18.counts from A76N18
open private Article169.Next75A17.full from Next75A17

private def fullFee (i : ℕ) := if i = 15 then 130037283 else Article169.A79N10.ticket i
private def leftFee (i : ℕ) := fullFee i - tariff i
private def rate (i : ℕ) := (leftFee i:ℝ) / 10^7

private theorem charge_one (hn : threshold ≤ N) (hp : p ∈ pending N) :
    ∃ i ∈ Ico 3 16, i ∈ V20.low N (N-p) ∧ deficit N p ≤ rate i := by
  by_cases h : 15 ∈ V20.low N (N-p)
  · refine ⟨15,by decide,h,?_⟩
    norm_num [rate,leftFee,fullFee,tariff,List.getD]
    linarith only [last_cap hn hp h]
  obtain ⟨i,hi,hu,hs,_⟩ := (shape hn hp).2.2.resolve_left (fun h' ↦ h h'.1)
  refine ⟨i,mem_Ico.mpr ⟨hi,by omega⟩,by simp [hs],?_⟩
  have hb := singleton (mem_filter.mp hp).1 hs
  have hv : (Article169.A79N10.ticket i:ℝ) ≤ leftFee i + (tariff i:ℝ) := by
    exact_mod_cast (show Article169.A79N10.ticket i ≤ leftFee i + tariff i by
      unfold leftFee fullFee
      rw [ite_eq_right hu.ne]
      omega)
  unfold deficit rate
  linarith only [hv,hb,A78N10.debit_nonneg N p]

private def chargeRow (N p : ℕ) := ∑ i ∈ Ico 3 16, rate i * countAt N p i


private theorem row_price (hn : threshold ≤ N) (hp : p ∈ pending N) :
    deficit N p ≤ chargeRow N p := by
  obtain ⟨i,hi,hl,hd⟩ := charge_one hn hp
  have hc : (1:ℝ) ≤ countAt N p i := by
    exact_mod_cast (show 1 ≤ countAt N p i from
      Article169.A79N10.positive_count hn (mem_filter.mp hp).1 hl)
  have h0 : 0 ≤ rate i := by unfold rate; positivity
  exact hd.trans ((le_mul_of_one_le_right h0 hc).trans
    (single_le_sum (f:=fun j ↦ rate j * (countAt N p j:ℝ))
      (fun j _ ↦ by unfold rate; positivity) hi))

private theorem sum_price (hn : threshold ≤ N) :
    A79N10.singles N + (∑ p ∈ V20.survivors N, toll N p) +
      (∑ p ∈ V20.survivors N, chargeRow N p) =
      ∑ i ∈ range 16, (fullFee i:ℝ) / 10^7 * J12a.bandCount N i := by
  have h0 : A79N10.singles N = ∑ i ∈ range 3, (fullFee i:ℝ) / 10^7 * J12a.bandCount N i := by
    norm_num [A79N10.singles,sum_range_succ,fullFee,Article169.A79N10.ticket,V20.debits,List.getD]
  have h1 : (∑ p ∈ V20.survivors N, chargeRow N p) =
      ∑ i ∈ Ico 3 16, rate i * J12a.bandCount N i := by
    unfold chargeRow
    rw [sum_comm]
    simp only [Article169.A76N18.counts,mul_sum]
  have ht : (∑ i ∈ range 3, (tariff i:ℝ) / 10^7 * J12a.bandCount N i) = 0 := by
    norm_num [sum_range_succ,tariff,List.getD]
  rw [h0,h1,toll_sum hn,← sum_range_add_sum_Ico (fun i ↦ (tariff i:ℝ)/10^7 *
    J12a.bandCount N i) (by decide : 3 ≤ 16),ht,zero_add,
    ← sum_range_add_sum_Ico (fun i ↦ (fullFee i:ℝ)/10^7 * J12a.bandCount N i)
      (by decide : 3 ≤ 16),add_assoc,← sum_add_distrib]
  apply congrArg (_ + ·)
  refine sum_congr rfl fun i hi ↦ ?_
  have hh : ∀ j ∈ Ico 3 16, tariff j + leftFee j = fullFee j := by decide +kernel
  unfold rate
  rw [← add_mul,← add_div,← Nat.cast_add,hh i hi]

private theorem global_budget (hn : threshold ≤ N) (he : Even N) :
    A79N10.singles N + (∑ p ∈ V20.survivors N, toll N p) +
      (∑ p ∈ V20.survivors N, chargeRow N p) ≤
      9.90145712284 * Article169.A79N10.scale N + 13.0037283 * singleErr N := by
  rw [sum_price hn]
  have hc : (∑ i ∈ range 16, (fullFee i:ℚ) / 10^7 * BE15.budget i) ≤
      9.90145712284 := by decide +kernel
  have hc' := (Rat.cast_le (K:=ℝ)).mpr hc
  push_cast at hc'
  have hl : ∀ i ∈ range 16, fullFee i ≤ 130037283 := by decide +kernel
  have ht : (∑ i ∈ range 16, Article169.A79N10.localErr N i) ≤ singleErr N := by
    unfold Article169.A79N10.localErr J12a.band singleErr
    rw [sum_fiberwise_eq_sum_filter]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ abs_nonneg _
  have h0 : 0 ≤ Article169.A79N10.scale N :=
    mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_right hc' h0)
    (mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 13.0037283)))
  rw [sum_mul,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i hi ↦ ?_
  have hu : (fullFee i:ℝ) / 10^7 ≤ 13.0037283 := by
    have hr := (Nat.cast_le (α:=ℝ)).mpr (hl i hi)
    push_cast at hr
    linarith only [hr]
  have hb : 0 ≤ Article169.A79N10.localErr N i := sum_nonneg fun _ _ ↦ abs_nonneg _
  refine (mul_le_mul_of_nonneg_left (Article169.A79N10.local_single hn he (mem_range.mp hi))
    (show 0 ≤ (fullFee i:ℝ) / 10^7 by positivity)).trans ?_
  rw [mul_add]
  exact add_le_add (by unfold Article169.A79N10.scale; exact le_of_eq (by ring))
    (mul_le_mul_of_nonneg_right hu hb)


/- If an anchor occurs, none of the middle-label incidence is
needed by pending. Use the known lower pair counts to remove it,
paying for anchor multiplicity from the recovered pure triples. -/
open private Article169.BN16.length_le from Route58.N16
open private Article169.A78N06.block_cross from A78N06
open private Article169.A77N17.new04 Article169.A77N17.new05
  Article169.A77N17.new06 Article169.A77N17.new07 from A77N17
open private Article169.Next75A17.fee Article169.Next75A17.tag
  Article169.Next75A17.base Article169.Next75A17.base_id from Next75A17

private def middle (N p : ℕ) :=
  countAt N p 4 + countAt N p 5 + countAt N p 6 + countAt N p 7

private theorem middle_bound (hp : p ∈ V20.survivors N) :
    countAt N p 0 + middle N p ≤ 11 := by
  have h (s : List ℕ) : s.count 0 + (s.count 4 + s.count 5 + s.count 6 + s.count 7) ≤ s.length := by
    induction s with
    | nil => simp
    | cons a s ih =>
      simp only [List.count_cons,List.length_cons,beq_iff_eq]
      split_ifs <;> omega
  unfold middle countAt
  rw [BN01.band_card hp (by decide : 0 < 16),BN01.band_card hp (by decide : 4 < 16),
    BN01.band_card hp (by decide : 5 < 16),BN01.band_card hp (by decide : 6 < 16),
    BN01.band_card hp (by decide : 7 < 16)]
  exact (h _).trans (Article169.BN16.length_le hp)

private theorem middle_min (N p : ℕ) : 6.21 * (middle N p:ℝ) ≤ chargeRow N p := by
  have hs : ({4,5,6,7} : Finset ℕ) ⊆ Ico 3 16 := by decide
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f:=fun i ↦ rate i * (countAt N p i:ℝ))
    hs (fun _ _ _ ↦ by unfold rate; positivity))
  norm_num [middle,sum_insert,rate,leftFee,fullFee,Article169.A79N10.ticket,tariff,
    V20.debits,List.getD]
  linarith only [Nat.cast_nonneg (α:=ℝ) (countAt N p 4),Nat.cast_nonneg (α:=ℝ) (countAt N p 5),
    Nat.cast_nonneg (α:=ℝ) (countAt N p 6),Nat.cast_nonneg (α:=ℝ) (countAt N p 7)]

private theorem mixed_point (hn : threshold ≤ N) (hp : p ∈ V20.survivors N) :
    (if p ∈ pending N then deficit N p else 0) +
      1.89 * ((countAt N p 0:ℝ) * middle N p) ≤
      chargeRow N p + 2.3773587 * ((Anchor57.start N p).card.choose 3:ℝ) := by
  rw [show (Anchor57.start N p).card = countAt N p 0 from rfl]
  split
  · rename_i hh
    have hz : countAt N p 0 = 0 := by
      rw [countAt,BN01.band_card hp (by decide : 0 < 16),List.count_eq_zero]
      exact fun h ↦ (by have := ((A79N10.rest_labels (mem_filter.mp hh).1).2 0 h).1; omega)
    simpa [hz] using row_price hn hh
  have hnum : ∀ x m : Fin 12, x.val + m.val ≤ 11 →
      18900000 * (x.val * m.val) ≤ 62100000*m.val + 23773587*x.val.choose 3 := by
    decide +kernel
  have hc := middle_bound hp
  have hv := (Nat.cast_le (α:=ℝ)).mpr (hnum ⟨countAt N p 0,by omega⟩ ⟨middle N p,by omega⟩ hc)
  dsimp only at hv
  push_cast at hv
  linarith only [middle_min N p,hv]

private def mixed (N : ℕ) := BQ16.cross N 0 4 + BQ16.cross N 0 5 +
    BQ16.cross N 0 6 + BQ16.cross N 0 7

private theorem mixed_total (hn : threshold ≤ N) :
    expense N + 1.89 * mixed N ≤ (∑ p ∈ V20.survivors N, chargeRow N p) + changeDue N := by
  have h := sum_le_sum fun _ hp ↦ mixed_point hn hp
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← sum_filter,
    filter_mem_eq_inter,inter_eq_right.mpr (show pending N ⊆ V20.survivors N from
      (filter_subset _ _).trans (Article169.A79N10.surv hn))] at h
  have hm : mixed N = ∑ p ∈ V20.survivors N, (countAt N p 0:ℝ) * middle N p := by
    simp only [mixed,BQ16.cross,middle,Nat.cast_add,mul_add,sum_add_distrib]
  rw [hm]
  exact h.trans (add_le_add le_rfl (change_lower hn))

private theorem overlap (hn : threshold ≤ N) (he : Even N) :
    expense N + 0.99676874079885 * H N ≤
      (∑ p ∈ V20.survivors N, chargeRow N p) + changeDue N + 1.89 * pairErr N := by
  have hf : (∑ k ∈ ({14,15,16,17} : Finset ℕ), Article169.Next75A17.fee N k)
      ≤ pairErr N := by
    unfold Article169.Next75A17.fee pairErr
    rw [sum_fiberwise_eq_sum_filter]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ abs_nonneg _
  norm_num [sum_insert] at hf
  have h := mixed_total hn
  rw [mixed,← Article169.A78N06.block_cross (by decide : 4 ∈ Ico 3 12),
    ← Article169.A78N06.block_cross (by decide : 5 ∈ Ico 3 12),
    ← Article169.A78N06.block_cross (by decide : 6 ∈ Ico 3 12),
    ← Article169.A78N06.block_cross (by decide : 7 ∈ Ico 3 12)] at h
  have h0 := P13.hpos (above hn)
  linarith only [h,hf,Article169.A77N17.new04 hn he,Article169.A77N17.new05 hn he,
    Article169.A77N17.new06 hn he,Article169.A77N17.new07 hn he,
    Article169.Next75A17.base_id N,R71A08.base_tight hn he,h0,
    div_nonneg h0.le (Real.log_natCast_nonneg N)]

theorem all_marked (hn : threshold ≤ N) (he : Even N) :
    Sieve76.marked N - Ledger77.refund N + 18 * shortCount N + reimburse N ≤
      122.56341461720115 * H N + 18 * (OffDiagonal.count N:ℝ) +
      13.0037283 * singleErr N + 10.6069812 * pairErr N + 11.8867926 * tripleErr N := by
  have hm := overlap hn he
  have ht : A79N10.thirds N ≤ 0.025164090197377 * Article169.A79N10.scale N +
      tripleErr N := Article169.Next75A17.full hn he
  have hu : Article169.A79N10.scale N ≤ 12.902339539813 * H N := R66A10.scale hn he
  unfold reimburse
  linarith only [A79N10.accounting hn,incidence hn,A79N10.expand N,
    (Article169.A79N10.pair_price hn he).1,ht,hu,global_budget hn he,
    balance_raw hn,hm,P13.hpos (above hn)]

/-- Retain shortCount and all explicit credits even after taking the
unconditional finite off-diagonal estimate. -/
theorem absolute (hn : threshold ≤ N) (he : Even N) :
    Sieve76.marked N - Ledger77.refund N + 18 * shortCount N +
      reimburse N + 18 * A78N09.credit N ≤
    311.687197329874444712857842 * H N + 13.003728300000130037283 * totalErr N := by
  have hp : 0 ≤ pairErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  have hx : 0 ≤ tripleErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  linarith only [all_marked hn he,A78N09.finite hn he,hp,hx,A77N10.joint_error hn he,
    A77N10.partition N,A77N10.window_nonneg N,R70A12.marked_le N]

theorem absolute_plain (hn : threshold ≤ N) (he : Even N) :
    Sieve76.marked N + 3.1698113 * (Band59.short N).card +
      3.9622642 * (A76N18.short N).card ≤
    311.687197329874444712857842 * H N + 13.003728300000130037283 * totalErr N := by
  have ht := all_marked hn he
  unfold Ledger77.refund shortCount at ht
  have hl : ((Ledger77.lowerSide N).card:ℝ) ≤ (A76N18.short N).card :=
    Nat.cast_le.mpr (card_le_card (filter_subset _ _))
  have hp : 0 ≤ pairErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  have hx : 0 ≤ tripleErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  linarith only [ht,hl,hp,hx,(A78N09.strict_improvement hn he).1,
    reimburse_nn hn,A77N10.joint_error hn he,A77N10.partition N,
    A77N10.window_nonneg N,R70A12.marked_le N]

#print axioms fourth
#print axioms shape
#print axioms marked_upper
#print axioms marked_local
#print axioms marked
#print axioms last_cap
#print axioms all_marked
#print axioms absolute
#print axioms absolute_plain
end Article169.A80N10
