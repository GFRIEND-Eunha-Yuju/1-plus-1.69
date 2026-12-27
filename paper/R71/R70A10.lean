import Coupled69
import R66A20

/-! Rank seven. Isolate the only two words with a positive envelope and
a possible deduction. Price the remaining words using finer early triples. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 9000000
open scoped Classical
namespace Article169.R70A10
open Finset Filter Tables Sift Angle Pricing Charge55 R66A20 BQ16
open private Article169.R66A20.cost Article169.R66A20.encode Article169.R66A20.stripCode
  Article169.R66A20.label Article169.R66A20.subset_pool Article169.R66A20.diag_upper
  Article169.R66A20.cross_upper from R66A20
open private Article169.BP12.envelope from Route59.P12
open private Article169.BG12.fast from Route57.G12
open private Article169.BQ16.side_eq from Route60.Q16
variable {N q : ℕ}

def rates : Rates :=
  ⟨101886791,34622645,123490562,64034591,59654089,42496855,
   91553458,54622636,32902513,71823901,41622642,17157233⟩

def price (s : List ℕ) : ℕ :=
  let z := s.count 0
  let x := s.count 1
  let y := s.count 2
  amount rates s + 24905664 * (z * (x+y).choose 2) + 16981135 * (x * z.choose 2) +
    33176100 * (x * y.choose 2) + 13584907 * (y * z.choose 2)

/-- A guaranteed surplus after including the whole fee, in ten-millionths. -/
def rebate (s : List ℕ) : ℕ :=
  if s = [3,3,3,4,4,4,4] then 1126698091
  else if 13 ∈ s then [0,0,419216979,113993712,359999996,971320742,1990188652].getD
    (Duo55.hits s) 0
  else [961981102,398584895,1,0,280943403,869433949,2037735820,3566037685].getD
    (Duo55.hits s) 0

private def valid (s : List ℕ) : Prop :=
  let v := Article169.BG12.fast s
  max v (if 13 ∈ s then 47547168 else 0) + (rebate s : ℤ) ≤ (price s : ℤ) ∧
  (13 ∈ s → 0 < v →
    (s = [0,0,0,0,0,12,13] ∧ v ≤ 27169809) ∨
    (s = [0,0,0,0,1,12,13] ∧ v ≤ 3996224)) ∧
  (s.length < 7 → v ≤ 6659433 * ((s.count 0).choose 3 : ℤ))

private instance (s : List ℕ) : Decidable (valid s) := by unfold valid; infer_instance

private def test (t : List ℕ) : Bool := decide (valid (t.filter (· < 14)))

set_option maxHeartbeats 600000000 in
private theorem checked :
    (X01.enum Article169.R66A20.cost 7 1000000 0).all test = true := by
  decide +kernel

private theorem facts (hq : q ∈ R66A20.pool N) : valid (word N q) := by
  obtain ⟨hl,hr⟩ := mem_filter.mp hq
  have hx := List.all_eq_true.mp checked _ (Article169.R66A20.encode hl hr)
  simp only [test, Article169.R66A20.stripCode, decide_eq_true_eq] at hx
  exact hx


private theorem envelope (hq : q ∈ R66A20.pool N) :
    W N (N-q) ≤ (Article169.BG12.fast (word N q) : ℝ) / 10^7 := by
  let s := V20.low N (N-q)
  have hs : s.Pairwise (· ≤ ·) :=
    (List.pairwise_insertionSort (· ≤ ·) _).sublist List.filter_sublist
  have hb : ∀ i ∈ s, i < 16 := fun _ hi ↦ of_decide_eq_true (List.mem_filter.mp hi).2
  rw [W,ite_eq_left (mem_filter.mp (mem_filter.mp hq).1).2.1,V20.units_low]
  exact div_le_div_of_nonneg_right (by exact_mod_cast Article169.BP12.envelope hs hb)
    (by norm_num)

theorem pay_floor {m : ℕ} (h : 0 < pay (charge N) m) : 0.7924528 ≤ pay (charge N) m := by
  rw [V17.pay_eq_sum] at h ⊢
  obtain ⟨t,ht⟩ := nonempty_of_ne_empty (show V17.factors N m ≠ ∅ by
    intro he
    rw [he,sum_empty] at h
    exact lt_irrefl _ h)
  have tab : ∀ j : Fin 19, 7924528 ≤ penalties.getD j.val 0 := by decide +kernel
  have hi := mem_range.mp (mem_sigma.mp ht).1
  have hb : (7924528 : ℝ) ≤ (penalties.getD t.1 0 : ℝ) := by exact_mod_cast tab ⟨_,hi⟩
  refine le_trans ?_ (single_le_sum (f := V17.fee) (fun a _ ↦ V17.fee_nonneg a) ht)
  unfold V17.fee
  linarith only [hb]

theorem tag_of_charge (h : 0 < pay (charge N) (N-q)) : 13 ∈ word N q := by
  have hm : 15 ∈ marks N (N-q) := by
    by_contra hh
    exact h.ne' (Z16.pay_eq_zero_of_no15 hh)
  exact List.mem_map.mpr ⟨15,List.mem_filter.mpr ⟨hm,by decide⟩,by decide⟩

/-- Of the two possible positive envelopes with a tag, only one can
survive an actual nonzero fee. -/
theorem charged_shape (hq : q ∈ R66A20.pool N) (hc : 0 < pay (charge N) (N-q))
    (hr : 0 < U20.residual N (N-q)) :
    word N q = [0,0,0,0,0,12,13] ∧
    U20.residual N (N-q) + pay (charge N) (N-q) ≤ 2.7169809 := by
  have hw := envelope hq
  have hh := (lt_max_iff.mp hr).resolve_right (lt_irrefl _)
  have hz : (0 : ℝ) < Article169.BG12.fast (word N q) := by linarith only [hh,hc,hw]
  have hf := (facts hq).2.1 (tag_of_charge hc) (by exact_mod_cast hz)
  rw [U20.residual,max_eq_left hh.le]
  rcases hf with ⟨hs,ha⟩ | ⟨_,ha⟩
  · have hb : (Article169.BG12.fast (word N q) : ℝ) ≤ 27169809 := by exact_mod_cast ha
    exact ⟨hs,by linarith only [hb,hw]⟩
  · have hb : (Article169.BG12.fast (word N q) : ℝ) ≤ 3996224 := by exact_mod_cast ha
    exfalso
    linarith only [hb,hw,hh,pay_floor hc]

theorem charged_point (hq : q ∈ R66A20.pool N) (hc : 0 < pay (charge N) (N-q)) :
    U20.residual N (N-q) ≤ 0.19245281 * ((word N q).count 0).choose 3 := by
  by_cases hr : 0 < U20.residual N (N-q)
  · obtain ⟨hs,hv⟩ := charged_shape hq hc hr
    rw [hs,show ([0,0,0,0,0,12,13] : List ℕ).count 0 = 5 by decide,
      show Nat.choose 5 3 = 10 by decide]
    push_cast
    linarith only [hv,pay_floor hc]
  exact (le_of_not_gt hr).trans (by positivity)

def charged (N : ℕ) := (R66A20.pool N).filter fun q ↦ 0 < pay (charge N) (N-q)

theorem charged_sum (hn : threshold ≤ N) :
    (∑ q ∈ charged N, U20.residual N (N-q)) ≤ 0.19245281 * Base58.triples N := by
  rw [Base58.triples,mul_sum]
  have hs : charged N ⊆ V20.survivors N :=
    (filter_subset _ _).trans (Article169.R66A20.subset_pool hn)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ ↦ by positivity))
  refine sum_le_sum fun q hq ↦ ?_
  have h := charged_point (mem_filter.mp hq).1 (mem_filter.mp hq).2
  rw [Article169.R66A20.label (hs hq) (by decide : 0 < 8)] at h
  exact h

theorem charged_bound (hn : threshold ≤ N) (he : Even N) :
    (∑ q ∈ charged N, U20.residual N (N-q)) ≤
      0.00399510393434722922 * H N + 0.57735843 * totalErr N := by
  linarith only [charged_sum hn,R66A10.explicit000 hn he]

#print axioms charged_shape
#print axioms charged_bound

/-- The rank-seven group can now be checked solely on the zero-charge part.
This version retains the actual first-band moment instead of its upper bound. -/
theorem reduce_charged (hn : threshold ≤ N) :
    reduced N (charge N) 7 ≤
      (∑ q ∈ R66A20.pool N \ charged N, V17.positive N (N-q)) +
      0.19245281 * Base58.triples N := by
  change (∑ q ∈ R66A20.pool N, U20.residual N (N-q)) ≤ _
  rw [← sum_sdiff (show charged N ⊆ R66A20.pool N from filter_subset _ _)]
  refine add_le_add (sum_le_sum fun q hq ↦ ?_) (charged_sum hn)
  have h : 0 ≤ pay (charge N) (N-q) := sum_nonneg fun i _ ↦ charge_nonneg N i _
  have hh : ¬ 0 < pay (charge N) (N-q) := fun hp ↦
    (mem_sdiff.mp hq).2 (mem_filter.mpr ⟨(mem_sdiff.mp hq).1,hp⟩)
  rw [U20.residual,le_antisymm (le_of_not_gt hh) h,sub_zero]
  exact le_rfl

/-- Each prime pays its actual residual, the full fee, and the tabulated surplus. -/
theorem point (hq : q ∈ R66A20.pool N) :
    U20.residual N (N-q) + pay (charge N) (N-q) + (rebate (word N q) : ℝ) / 10^7 ≤
      (price (word N q) : ℝ) / 10^7 := by
  have hv := (facts hq).1
  have ha : (Article169.BG12.fast (word N q) : ℤ) + (rebate (word N q) : ℤ) ≤
      (price (word N q) : ℤ) :=
    (add_le_add_left (le_max_left _ _) _).trans hv
  have hw : (Article169.BG12.fast (word N q) : ℝ) + (rebate (word N q) : ℝ) ≤
      (price (word N q) : ℝ) := by exact_mod_cast ha
  have hb := (add_le_add_left (le_max_right _ _) _).trans hv
  unfold U20.residual
  rcases max_choice (W N (N-q) - pay (charge N) (N-q)) 0 with h | h
  · rw [h]
    linarith only [hw,envelope hq]
  rw [h,zero_add]
  by_cases hc : 0 < pay (charge N) (N-q)
  · rw [ite_eq_left (tag_of_charge hc)] at hb
    have hr : (47547168 : ℝ) + (rebate (word N q) : ℝ) ≤ (price (word N q) : ℝ) := by
      exact_mod_cast hb
    obtain ⟨hc',hr',_⟩ := mem_filter.mp (mem_filter.mp hq).1
    obtain ⟨hp,hpN,_⟩ := Exceptions.conditions hc' hr'
    have hm := Nat.sub_lt (hp.pos.trans hpN) hp.pos
    linarith only [hr,U17.pay_le hm]
  have hh : (0 : ℤ) ≤ (if 13 ∈ word N q then 47547168 else 0) := by split <;> decide
  have ht : (rebate (word N q) : ℤ) ≤ (price (word N q) : ℤ) :=
    (le_add_of_nonneg_left hh).trans hb
  have ht' : (rebate (word N q) : ℝ) ≤ (price (word N q) : ℝ) := by exact_mod_cast ht
  linarith only [ht',le_of_not_gt hc]

def extra (N : ℕ) :=
  2.4905664 * BQ14.sideTriples N + 1.6981135 * Fine66.tri N 1 0 +
    3.3176100 * Fine66.tri N 1 2 + 1.3584907 * Fine66.tri N 2 0

theorem transpose (N : ℕ) :
    (∑ q ∈ V20.survivors N, (price (word N q) : ℝ) / 10^7) =
      tariff rates (10^7) N + extra N := by
  rw [← sum_price]
  simp only [extra,BQ14.sideTriples,Fine66.tri,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun q hq ↦ ?_
  simp only [price,Article169.R66A20.label hq (by decide : 0 < 8),
    Article169.R66A20.label hq (by decide : 1 < 8),
    Article169.R66A20.label hq (by decide : 2 < 8),
    Article169.BQ16.side_eq hq,Nat.cast_add,Nat.cast_mul]
  change _ = _ + (2.4905664 * ((countAt N q 0 : ℝ) * _) + _ + _ + _)
  ring

def refunds (N : ℕ) :=
  (∑ q ∈ R66A20.pool N, pay (charge N) (N-q)) +
  (∑ q ∈ R66A20.pool N, (rebate (word N q) : ℝ) / 10^7) +
  ∑ q ∈ V20.survivors N \ R66A20.pool N, (price (word N q) : ℝ) / 10^7

theorem refunds_nonneg (N : ℕ) : 0 ≤ refunds N := by
  unfold refunds
  exact add_nonneg (add_nonneg (sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ charge_nonneg _ _ _)
    (sum_nonneg fun _ _ ↦ by positivity)) (sum_nonneg fun _ _ ↦ by positivity)

theorem weighted (hn : threshold ≤ N) :
    reduced N (charge N) 7 + refunds N ≤ tariff rates (10^7) N + extra N := by
  have h := sum_le_sum (s := R66A20.pool N) fun _ hq ↦ point hq
  rw [sum_add_distrib,sum_add_distrib] at h
  rw [← transpose, ← sum_sdiff (Article169.R66A20.subset_pool hn),add_comm
    (∑ q ∈ V20.survivors N \ R66A20.pool N, (price (word N q) : ℝ) / 10^7)]
  unfold refunds
  rw [← add_assoc,← add_assoc]
  exact add_le_add h le_rfl

theorem finite (hn : threshold ≤ N) (he : Even N) :
    reduced N (charge N) 7 + refunds N ≤ 9.446461317 * H N + 247.3547166 * totalErr N := by
  refine (weighted hn).trans ?_
  have h33 := Article169.R66A20.diag_upper hn he (by decide : 3 ∈ Ico 3 7)
    (B := 0.0318441765) (by decide +kernel)
  have h34 := Article169.R66A20.cross_upper hn he (by decide : 3 ∈ Ico 3 7) (by decide : 4 ∈ Ico 3 7)
    (by decide) (B := 0.0680516964) (by decide +kernel)
  have h35 := Article169.R66A20.cross_upper hn he (by decide : 3 ∈ Ico 3 7) (by decide : 5 ∈ Ico 3 7)
    (by decide) (B := 0.1112170260) (by decide +kernel)
  have h36 := Article169.R66A20.cross_upper hn he (by decide : 3 ∈ Ico 3 7) (by decide : 6 ∈ Ico 3 7)
    (by decide) (B := 0.1244716388) (by decide +kernel)
  have h44 := Article169.R66A20.diag_upper hn he (by decide : 4 ∈ Ico 3 7)
    (B := 0.0364167218) (by decide +kernel)
  have h45 := Article169.R66A20.cross_upper hn he (by decide : 4 ∈ Ico 3 7) (by decide : 5 ∈ Ico 3 7)
    (by decide) (B := 0.1193396319) (by decide +kernel)
  have h46 := Article169.R66A20.cross_upper hn he (by decide : 4 ∈ Ico 3 7) (by decide : 6 ∈ Ico 3 7)
    (by decide) (B := 0.1340895512) (by decide +kernel)
  have h55 := Article169.R66A20.diag_upper hn he (by decide : 5 ∈ Ico 3 7)
    (B := 0.0981722493) (by decide +kernel)
  have h56 := Article169.R66A20.cross_upper hn he (by decide : 5 ∈ Ico 3 7) (by decide : 6 ∈ Ico 3 7)
    (by decide) (B := 0.2220105652) (by decide +kernel)
  have h66 := Article169.R66A20.diag_upper hn he (by decide : 6 ∈ Ico 3 7)
    (B := 0.1267596899) (by decide +kernel)
  push_cast at h33 h34 h35 h36 h44 h45 h46 h55 h56 h66
  norm_num [tariff,rates,extra]
  linarith only [h33,h34,h35,h36,h44,h45,h46,h55,h56,h66,R66A10.explicit_all hn he,
    BP12.mixed hn he,BQ14.side_explicit hn he,Fine66.tri10 hn he,
    Fine66.tri12 hn he,Fine66.tri20 hn he,P13.hpos (above hn)]

theorem eventual : ∀ᶠ N : ℕ in atTop, Even N →
    reduced N (charge N) 7 + refunds N < 9.446461318 * H N := by
  filter_upwards [Prefix54.eventual,eventually_ge_atTop threshold] with N hb hn he
  linarith only [finite hn he,Band55.small_error hn hb,P13.hpos (above hn)]

#print axioms reduce_charged
#print axioms point
#print axioms finite
#print axioms eventual

private theorem low_eq (hq : q ∈ R66A20.pool N) (h : 7 ≤ (word N q).length) :
    V20.low N (N-q) = marks N (N-q) := by
  have hsub : (V20.low N (N-q)).Sublist (marks N (N-q)) := List.filter_sublist
  rw [word,List.length_map] at h
  apply hsub.eq_of_length
  exact le_antisymm hsub.length_le
    (by rw [(X08.budget (mem_filter.mp hq).1).1,(mem_filter.mp hq).2]; exact h)

/-- Return to the original labels. The charge is left at its actual value. -/
theorem charged_exact (hq : q ∈ R66A20.pool N) (hc : 0 < pay (charge N) (N-q)) :
    U20.residual N (N-q) =
      if marks N (N-q) = [0,0,0,0,0,14,15] then
        max (2.7169809 - pay (charge N) (N-q)) 0 else 0 := by
  split
  · rename_i hm
    have hv : Pattern.score [0,0,0,0,0,14,15] = 27169809 := by decide +kernel
    rw [U20.residual,W,ite_eq_left (mem_filter.mp (mem_filter.mp hq).1).2.1,
      hm,← Pattern.score_eq,hv]
    norm_num
  rename_i hm
  refine le_antisymm (le_of_not_gt fun hr ↦ hm ?_) (le_max_right _ _)
  have hs := (charged_shape hq hc hr).1
  have hl := low_eq hq (by rw [hs]; decide)
  let inv : ℕ → ℕ := fun j ↦ if j = 12 then 14 else if j = 13 then 15 else j
  have hi : (word N q).map inv = V20.low N (N-q) := by
    rw [word,List.map_map]
    refine (List.map_congr_left (g := id) ?_).trans (List.map_id _)
    intro i hi
    have hb : i < 16 := of_decide_eq_true (List.mem_filter.mp hi).2
    have hu : BG12.bin i ∈ [0,0,0,0,0,12,13] := by rw [← hs]; exact List.mem_map_of_mem hi
    have hinv : ∀ j : Fin 16, BG12.bin j.val ∈ [0,0,0,0,0,12,13] →
        inv (BG12.bin j.val) = j.val := by
      unfold inv
      decide +kernel
    exact hinv ⟨i,hb⟩ hu
  rw [← hl,← hi,hs]
  rfl

/-- All seven marks below 15. On this set no deduction is possible. -/
def inner (N : ℕ) := (R66A20.pool N).filter fun q ↦ ∀ i ∈ marks N (N-q), i < 15

theorem outer_point (hq : q ∈ R66A20.pool N \ inner N) :
    U20.residual N (N-q) ≤ 0.6659433 * ((word N q).count 0).choose 3 := by
  obtain ⟨hp,ho⟩ := mem_sdiff.mp hq
  have hv : Article169.BG12.fast (word N q) ≤
      6659433 * (((word N q).count 0).choose 3 : ℤ) := by
    by_cases h : (word N q).length < 7
    · exact (facts hp).2.2 h
    have ht : 13 ∈ word N q := by
      by_contra ht
      apply ho
      refine mem_filter.mpr ⟨hp,fun i hi ↦ ?_⟩
      rw [← low_eq hp (le_of_not_gt h)] at hi
      have hb : i < 16 := of_decide_eq_true (List.mem_filter.mp hi).2
      by_contra hh
      have he : i = 15 := by omega
      subst i
      exact ht (List.mem_map.mpr ⟨15,hi,by decide⟩)
    by_cases hv : 0 < Article169.BG12.fast (word N q)
    · rcases (facts hp).2.1 ht hv with ⟨hs,hl⟩ | ⟨hs,hl⟩
      · exact hl.trans (by rw [hs]; decide)
      · exact hl.trans (by rw [hs]; decide)
    exact (le_of_not_gt hv).trans (by positivity)
  have hr : (Article169.BG12.fast (word N q) : ℝ) ≤
      6659433 * (((word N q).count 0).choose 3 : ℝ) := by exact_mod_cast hv
  have hc : 0 ≤ pay (charge N) (N-q) := sum_nonneg fun i _ ↦ charge_nonneg N i _
  exact max_le (by linarith only [hr,hc,envelope hp]) (by positivity)

/-- The complement of the low-label sum costs less than half of p 7
asymptotically. The finite version shows the distribution error explicitly. -/
theorem reduce_outer (hn : threshold ≤ N) (he : Even N) :
    reduced N (charge N) 7 ≤ (∑ q ∈ inner N, V17.positive N (N-q)) +
      0.0138242340960476346 * H N + 1.9978299 * totalErr N := by
  have hs : R66A20.pool N \ inner N ⊆ V20.survivors N :=
    sdiff_subset.trans (Article169.R66A20.subset_pool hn)
  have hu : (∑ q ∈ R66A20.pool N \ inner N, U20.residual N (N-q)) ≤
      0.6659433 * Base58.triples N := by
    rw [Base58.triples,mul_sum]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ ↦ by positivity))
    refine sum_le_sum fun q hq ↦ ?_
    have h := outer_point hq
    rw [Article169.R66A20.label (hs hq) (by decide : 0 < 8)] at h
    exact h
  have hi : (∑ q ∈ inner N, U20.residual N (N-q)) =
      ∑ q ∈ inner N, V17.positive N (N-q) := by
    refine sum_congr rfl fun q hq ↦ ?_
    have hz : 15 ∉ marks N (N-q) := fun h ↦ lt_irrefl _ ((mem_filter.mp hq).2 15 h)
    rw [U20.residual,Z16.pay_eq_zero_of_no15 hz,sub_zero]
    rfl
  change (∑ q ∈ R66A20.pool N, U20.residual N (N-q)) ≤ _
  rw [← sum_sdiff (show inner N ⊆ R66A20.pool N from filter_subset _ _),hi]
  linarith only [hu,R66A10.explicit000 hn he]

theorem rank_seven (hn : threshold ≤ N) (he : Even N) {e : ℝ}
    (hi : (∑ q ∈ inner N, V17.positive N (N-q)) + 1.9978299 * totalErr N ≤
      (0.01538620821518617 + 3/4*e) * H N) :
    reduced N (charge N) 7 ≤ (Angle.p 7 + 3/4*e) * H N := by
  have hp : 0.029210442311233805 ≤ Angle.p 7 := by
    norm_num [Angle.p,Angle.numerators,Angle.common,List.getD]
  linarith only [hi,reduce_outer hn he,P13.hpos (above hn),mul_le_mul_of_nonneg_right hp (P13.hpos (above hn)).le]

#print axioms charged_exact
#print axioms outer_point
#print axioms reduce_outer
#print axioms rank_seven

end Article169.R70A10
