import Close76
import B76N20
import B76N02

/-! A first logarithmic moment for the unpaid double-low rows.
The base tariff covers all R76 residual words. The extended version
also clears every positive triple with a factor below N^0.1345.
Only the excess over the clipped label sizes is sent to the sieve. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 22000000
open scoped Classical
namespace Article169.A77N20
open Finset Sift Tables Base57 BG19 Charge55
open private Article169.Next75A18.limits from Next75A18
open private Article169.BE15.level_lt from Route56.E15
variable {N p q i : ℕ}

private def edge (i : ℕ) : ℚ := edges.getD i 0

inductive Plan where
  | basic | early | matched | both
  deriving DecidableEq

def Plan.fringe (e : Plan) : Bool := e = .early ∨ e = .both
def Plan.matching (e : Plan) : Bool := e = .matched ∨ e = .both

def pivot (e : Plan) (i : ℕ) : ℚ :=
  if e.fringe ∧ i ∈ [1,2] then 0.1165 else
  if i ∈ [10,11,12] then 0.2055 else
  if i = 13 then (if e.matching then 0.22509 else 0.22725) else
  if i = 14 then (if e.matching then 0.232927 else 0.25925) else
  if e.matching ∧ i = 15 then 0.263154 else edge (i+1)

private def foot (e : Plan) (i : ℕ) := min (edge i) (pivot e i)
private def gradient (e : Plan) (i : ℕ) :=
  (edge (i+1) - pivot e i) / (edge (i+1) - foot e i)
private def price (e : Plan) (i : ℕ) :=
  BE15.cap (i+1) * gradient e i *
    (edge (i+1) - edge i + 1/10^12 - foot e i * (BL09.width i - 2/10^9))

def constant : Plan → ℚ
  | .basic => 0.065154662
  | .early => 0.083637584
  | .matched => 0.112570946
  | .both => 0.131053868

def overhead (e : Plan) : ℝ := constant e

private theorem data (e : Plan) : ∀ i ∈ range 16,
    0 ≤ foot e i ∧ foot e i ≤ edge i ∧ 0 ≤ gradient e i ∧ gradient e i ≤ 1 ∧
    edge (i+1) - pivot e i = gradient e i * (edge (i+1) - foot e i) ∧
    edge (i+1) - pivot e i ≤ 0.03575 ∧
    0 ≤ BE15.slope i ∧ 0 ≤ BE15.cap (i+1) ∧
    BE15.offset i + BE15.slope i * edge (i+1) ≤ BE15.cap (i+1) := by
  cases e <;> decide +kernel

private theorem numeric (e : Plan) :
    (∑ i ∈ range 16, price e i : ℚ) ≤
      constant e / 12.902353 := by
  cases e <;> decide +kernel

def fee (e : Plan) (N q : ℕ) := max 0 (V04.size N q - pivot e (level N q))

private theorem fee_nn (e : Plan) (N q : ℕ) : 0 ≤ fee e N q := le_max_left _ _

private theorem line (e : Plan) (hn : threshold ≤ N) (hi : i < 16)
    (hq : q ∈ J12a.band N i) :
    fee e N q ≤ 0.03575 ∧
    fee e N q * BD19.multiplier N q ≤
      (BE15.cap (i+1) : ℝ) * (gradient e i : ℝ) * (V04.size N q - foot e i) := by
  obtain ⟨_,ha,hg,hu,he,hc,hm,hb,ht⟩ := data e i (mem_range.mpr hi)
  obtain ⟨hl,hr⟩ := Article169.Next75A18.limits hn hi hq
  change (edge i:ℝ) ≤ V04.size N q at hl
  change V04.size N q < (edge (i+1):ℝ) at hr
  have h₁ := (Rat.cast_le (K:=ℝ)).mpr ha
  have h₂ := (Rat.cast_le (K:=ℝ)).mpr hg
  have h₃ := (Rat.cast_le (K:=ℝ)).mpr hu
  have h₄ := congrArg (fun r : ℚ => (r:ℝ)) he
  have h₅ := (Rat.cast_le (K:=ℝ)).mpr hc
  have h₆ := (Rat.cast_le (K:=ℝ)).mpr hm
  have h₇ := (Rat.cast_le (K:=ℝ)).mpr hb
  have h₈ := (Rat.cast_le (K:=ℝ)).mpr ht
  push_cast at h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
  have hs : BD19.multiplier N q ≤ (BE15.cap (i+1) : ℝ) :=
    (BE15.factor hn hi hq).trans
      ((add_le_add le_rfl (mul_le_mul_of_nonneg_left hr.le h₆)).trans h₈)
  have hlev : level N q = i := (mem_filter.mp hq).2
  have hf : fee e N q ≤ (gradient e i:ℝ) * (V04.size N q - foot e i) := by
    rw [fee,hlev]
    refine max_le (mul_nonneg h₂ (sub_nonneg.mpr (h₁.trans hl))) ?_
    linarith only [h₄,mul_le_mul_of_nonneg_right h₃ (sub_nonneg.mpr hr.le)]
  constructor
  · rw [fee,hlev]
    exact max_le (by norm_num) (by linarith only [hr,h₅])
  · rw [mul_assoc,mul_comm (fee e N q)]
    exact mul_le_mul hs hf (fee_nn _ _ _) h₇

private theorem band (e : Plan) (hn : threshold ≤ N) (hi : i < 16) :
    (∑ q ∈ J12a.band N i, fee e N q * (BD19.multiplier N q / ((q:ℝ)-1))) ≤
      (price e i : ℝ) := by
  obtain ⟨ha,_,hg,_,_,_,_,hc,_⟩ := data e i (mem_range.mpr hi)
  have h₁ : (0:ℝ) ≤ foot e i := by exact_mod_cast ha
  have h₂ : (0:ℝ) ≤ gradient e i := by exact_mod_cast hg
  have h₃ : (0:ℝ) ≤ BE15.cap (i+1) := by exact_mod_cast hc
  refine le_trans (b := ∑ q ∈ J12a.band N i, (BE15.cap (i+1):ℝ) * (gradient e i:ℝ) *
    (V04.size N q / ((q:ℝ)-1) - (foot e i:ℝ) * (1/((q:ℝ)-1)))) ?_ ?_
  · refine sum_le_sum fun q hq => ?_
    have hp := (Prime55.facts hn (mem_filter.mp hq).1).1.one_le
    rw [← mul_div_assoc]
    exact (div_le_div_of_nonneg_right (line e hn hi hq).2
      (sub_nonneg.mpr (by exact_mod_cast hp) : 0 ≤ (q:ℝ)-1)).trans_eq (by ring)
  rw [← mul_sum,sum_sub_distrib,← mul_sum]
  unfold price
  push_cast
  exact mul_le_mul_of_nonneg_left (sub_le_sub (BE15.moment hn hi)
    (mul_le_mul_of_nonneg_left (BD11.band_numeric hn hi) h₁)) (mul_nonneg h₃ h₂)

theorem shared_error (hn : threshold ≤ N) (he : Even N) :
    (∑ q ∈ G19.late N, excess N (BL18.radius N) q) ≤ 1.000001 * totalErr N := by
  rw [show (1.000001:ℝ) = 1 + 0.000001 by norm_num]
  refine A76N02.Triangle.shared_error_at hn (by norm_num [ordinary] : (0:ℝ) < ordinary)
    (by norm_num) (G19.late N) (BL18.radius N) ?_ ?_ (BD19.admissible hn)
  · intro q _
    refine (BL04.beta_small hn he le_rfl _).trans ?_
    have hpow : (10:ℝ)^7 ≤ 10^10001 := pow_le_pow_right₀ (by norm_num) (by decide)
    exact (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hpow).trans (by norm_num)
  · intro q hq
    obtain ⟨pr,co,sep,_⟩ := Prime55.facts hn hq
    exact ⟨pr.pos,co,sep⟩

private theorem integrated (e : Plan) (hn : threshold ≤ N) :
    (∑ q ∈ G19.late N, fee e N q * (BD19.multiplier N q / ((q:ℝ)-1))) ≤
      overhead e / 12.902353 := by
  have h : (∑ i ∈ range 16, ∑ q ∈ J12a.band N i,
      fee e N q * (BD19.multiplier N q / ((q:ℝ)-1))) ≤
      ∑ i ∈ range 16, (price e i:ℝ) := sum_le_sum fun _ hi => band e hn (mem_range.mp hi)
  simp only [J12a.band,sum_filter] at h
  rw [sum_comm] at h
  refine le_trans ?_ (h.trans ?_)
  · refine sum_le_sum fun q hq => ?_
    simp [Article169.BE15.level_lt hn hq]
  · have hu := (Rat.cast_le (K:=ℝ)).mpr (numeric e)
    unfold overhead
    push_cast at hu
    exact hu

private theorem main (e : Plan) (hn : threshold ≤ N) (he : Even N) :
    (∑ q ∈ G19.late N, fee e N q * (scalar N (BL18.radius N q) / ((q:ℝ)-1))) ≤
      overhead e * H N := by
  have hm := mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  have hc : 0 ≤ overhead e / 12.902353 := by cases e <;> norm_num [overhead, constant]
  refine le_trans ?_ ((mul_le_mul (integrated e hn) (Integrated56.product hn he) hm hc).trans_eq
    (by ring))
  rw [sum_mul]
  refine sum_congr rfl (fun q _ => ?_) |>.le
  unfold scalar BD19.multiplier
  ring

def row (e : Plan) (N p : ℕ) := ∑ q ∈ G19.late N with q ∣ N-p, fee e N q

theorem row_nn (e : Plan) (N p : ℕ) : 0 ≤ row e N p :=
  sum_nonneg fun _ _ => fee_nn _ _ _

theorem moment (e : Plan) (hn : threshold ≤ N) (he : Even N) :
    (∑ p ∈ V20.survivors N, row e N p) ≤
      overhead e * H N + 0.03575003575 * totalErr N := by
  have herr : (∑ q ∈ G19.late N, fee e N q * excess N (BL18.radius N) q) ≤
      0.03575003575 * totalErr N := by
    have h := mul_le_mul_of_nonneg_left (shared_error hn he) (by norm_num : (0:ℝ) ≤ 0.03575)
    rw [mul_sum] at h
    refine le_trans (sum_le_sum fun q hq => ?_) (h.trans_eq (by ring))
    have hl := Article169.BE15.level_lt hn hq
    exact mul_le_mul_of_nonneg_right (line e hn hl (mem_filter.mpr ⟨hq,rfl⟩)).1 (abs_nonneg _)
  simp only [row,sum_filter]
  rw [sum_comm]
  refine le_trans ?_ (add_le_add (main e hn he) herr)
  rw [← sum_add_distrib]
  refine sum_le_sum fun q hq => ?_
  rw [← mul_add,← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
  exact mul_le_mul_of_nonneg_left (Charge55.pointwise hn he hq _) (fee_nn _ _ _)

#print axioms moment

/-- Unpaid logarithmic weight after capping the contributing factor sizes.
This uses only the distinct factors in the low bands. -/
def left (e : Plan) (N p : ℕ) : ℝ :=
  0.178 - ∑ q ∈ lowFactors N p,
    (0.2945 - min (V04.size N q) (pivot e (level N q) : ℝ))

def ceiling (e : Plan) (s : List ℕ) : ℚ :=
  0.178 - (s.map fun i => (0.2945 : ℚ) - pivot e i).sum

theorem split (e : Plan) (hn : threshold ≤ N) (hp : p ∈ trios N) :
    score N p = row e N p + left e N p := by
  rw [score,cost_low,row,← low_eq hn hp,left]
  suffices h : (∑ q ∈ lowFactors N p, (0.2945 - min (V04.size N q)
        (pivot e (level N q) : ℝ))) =
      (∑ q ∈ lowFactors N p, pay N q) + ∑ q ∈ lowFactors N p, fee e N q by
    rw [h]
    ring
  rw [← sum_add_distrib]
  refine sum_congr rfl fun q hq => ?_
  have ht : V04.size N q < 0.2945 :=
    lt_of_not_ge fun h => (mem_filter.mp hq).2.not_ge (V20.level_ge h)
  rw [pay,y,max_eq_right (sub_nonneg.mpr ht.le),fee]
  rcases le_total (V04.size N q) (pivot e (level N q):ℝ) with h|h
  · rw [min_eq_left h,max_eq_left (sub_nonpos.mpr h),add_zero]
  · rw [min_eq_right h,max_eq_right (sub_nonneg.mpr h)]
    ring

private theorem marks_perm (hn : threshold ≤ N) (hp : p ∈ trios N) :
    (V20.low N (N-p)).Perm ((lowFactors N p).toList.map (level N)) := by
  have hr := (mem_filter.mp (mem_filter.mp hp).1).2.1
  have h : lowFactors N p = (N-p).primeFactors.filter fun q => q ∈ Thin.latePrimes N := by
    ext q
    simp only [lowFactors,mem_filter]
    exact and_congr_right fun hm => F09.level_iff_late hn hr hm
  rw [h]
  exact F09.low_perm hn hr

theorem left_le (e : Plan) (hn : threshold ≤ N) (hp : p ∈ trios N) :
    left e N p ≤ (ceiling e (V20.low N (N-p)) : ℝ) := by
  unfold left ceiling
  rw [((marks_perm hn hp).map (fun i => (0.2945 : ℚ) - pivot e i)).sum_eq,List.map_map,
      Finset.sum_map_toList]
  simp only [Function.comp_apply]
  push_cast
  refine sub_le_sub le_rfl (sum_le_sum fun q _ => ?_)
  exact sub_le_sub (le_refl (0.2945:ℝ)) (min_le_right (V04.size N q) (pivot e (level N q):ℝ))

def ratio (e : Plan) : ℚ := if e.matching then 0.178 / 18 else 0.02099

private def valid (e : Plan) (s : List ℕ) : Prop :=
  0 < ceiling e s → 0 < B76N20.rate s ∧
    (e.fringe = true → Duo55.hits s = 0) ∧
    ceiling e s ≤ ratio e * (units s:ℚ) / 10^7

private instance (e : Plan) (s : List ℕ) : Decidable (valid e s) := by
  unfold valid
  infer_instance

set_option maxHeartbeats 75000000 in
private theorem certificate (e : Plan) : valid e [] ∧
    (∀ i, i < 16 → valid e [i]) ∧
    (∀ i, i < 16 → ∀ j, j < 16 → i ≤ j → valid e [i,j]) := by
  cases e <;> decide +kernel

private theorem valid_low (e : Plan) (hn : threshold ≤ N) (hp : p ∈ trios N) :
    valid e (V20.low N (N-p)) := by
  have hl : (V20.low N (N-p)).length ≤ 2 :=
    (B76N02.length_eq hn hp).trans_le (two_low hn hp)
  have hs : (V20.low N (N-p)).Pairwise (· ≤ ·) :=
    (List.pairwise_insertionSort (· ≤ ·) _).sublist List.filter_sublist
  have hb : ∀ i ∈ V20.low N (N-p), i < 16 :=
    fun _ hi => of_decide_eq_true (List.mem_filter.mp hi).2
  generalize V20.low N (N-p) = s at hl hs hb ⊢
  match s with
  | [] => exact (certificate e).1
  | [i] => exact (certificate e).2.1 i (hb _ (by simp))
  | [i,j] =>
      exact (certificate e).2.2 i (hb _ (by simp)) j (hb _ (by simp))
        ((List.pairwise_cons.mp hs).1 j (by simp))
  | _::_::_::_ => simp at hl


def pending (e : Plan) (N : ℕ) := (trios N).filter fun p => 0 < left e N p

theorem support (e : Plan) (hn : threshold ≤ N) (hp : p ∈ pending e N) :
    p ∈ B76N20.slice N ∧ (e.fringe = true → Base60.h N p = 0) ∧
    left e N p ≤ (ratio e:ℝ) * W N (N-p) := by
  obtain ⟨ht,hl⟩ := mem_filter.mp hp
  have hs : 0 < score N p := by
    rw [split e hn ht]
    exact add_pos_of_nonneg_of_pos (row_nn e N p) hl
  have hc := left_le e hn ht
  have hd : 0 < ceiling e (V20.low N (N-p)) := by exact_mod_cast hl.trans_le hc
  obtain ⟨hr,he,hf⟩ := valid_low e hn ht hd
  refine ⟨mem_filter.mpr ⟨ht,hs,Or.inr (Or.inr (Or.inl hr))⟩,he,?_⟩
  rw [W,ite_eq_left (mem_filter.mp (mem_filter.mp ht).1).2.1,V20.units_low,← mul_div_assoc]
  have hf' := (Rat.cast_le (K:=ℝ)).mpr hf
  push_cast at hf'
  exact hc.trans hf'

theorem old_paid (e : Plan) (hn : threshold ≤ N) (hp : p ∈ B76N20.rest N) :
    score N p ≤ row e N p := by
  obtain ⟨ht,hout⟩ := mem_sdiff.mp (mem_filter.mp hp).1
  rw [split e hn ht]
  exact add_le_of_nonpos_right (le_of_not_gt fun h =>
    hout (support e hn (mem_filter.mpr ⟨ht,h⟩)).1)

theorem fringe_paid (e : Plan) (hn : threshold ≤ N) (he : e.fringe = true)
    (hp : p ∈ trios N) (hh : 0 < Base60.h N p) : score N p ≤ row e N p := by
  rw [split e hn hp]
  exact add_le_of_nonpos_right (le_of_not_gt fun h =>
    hh.ne' ((support e hn (mem_filter.mpr ⟨hp,h⟩)).2.1 he))

theorem disjoint_long (e : Plan) (hn : threshold ≤ N) (he : e.fringe = true) :
    Disjoint (pending e N) (A76N18.long N) := by
  refine disjoint_left.mpr fun p hp ht => ?_
  have hh := (support e hn hp).2.1 he
  have hb := (B76N18.support ht).2.2.1
  unfold Base60.b at hb
  omega

private theorem sub (N : ℕ) : BG11.active N ⊆ V20.survivors N :=
  fun _ hp => F01.core_subset_survivors N (F01.live_subset_core N
    (mem_filter.mp (mem_filter.mp hp).1).1)

/-- Charges on discarded prime complements are explicitly credited. -/
def credit (e : Plan) (N : ℕ) :=
  ∑ p ∈ V20.survivors N \ BG11.active N, row e N p

theorem credit_nn (e : Plan) (N : ℕ) : 0 ≤ credit e N :=
  sum_nonneg fun _ _ => row_nn _ _ _

def discharged (e : Plan) (N : ℕ) := BG11.active N \ pending e N

theorem paid (e : Plan) (hn : threshold ≤ N) (he : Even N) :
    (∑ p ∈ discharged e N, score N p) + credit e N ≤
      overhead e * H N + 0.03575003575 * totalErr N := by
  have hu : discharged e N ⊆ BG11.active N := sdiff_subset
  have hd : (∑ p ∈ discharged e N, score N p) ≤ ∑ p ∈ BG11.active N, row e N p := by
    refine le_trans (sum_le_sum fun p hp => ?_)
      (sum_le_sum_of_subset_of_nonneg hu fun _ _ _ => row_nn _ _ _)
    have ht := (mem_filter.mp (hu hp)).1
    rw [split e hn ht]
    exact add_le_of_nonpos_right (le_of_not_gt fun h =>
      (mem_sdiff.mp hp).2 (mem_filter.mpr ⟨ht,h⟩))
  refine (add_le_add hd le_rfl).trans ?_
  rw [credit,add_comm,sum_sdiff (sub N)]
  exact moment e hn he

def balance (e : Plan) (N : ℕ) := ∑ p ∈ pending e N, left e N p

theorem due_upper (e : Plan) (hn : threshold ≤ N) (he : Even N) :
    due N + credit e N ≤ overhead e * H N + 0.03575003575 * totalErr N + balance e N := by
  have h : due N ≤ (∑ p ∈ BG11.active N, row e N p) + balance e N := by
    simp only [due,BG11.active,balance,pending,sum_filter,← sum_add_distrib]
    refine sum_le_sum fun p hp => ?_
    have hs := split e hn hp
    by_cases h : 0 < score N p
    · rw [ite_eq_left h,max_eq_left h.le]
      split <;> linarith
    · rw [ite_eq_right h,max_eq_right (le_of_not_gt h)]
      split <;> linarith
  refine (add_le_add h le_rfl).trans ?_
  rw [add_right_comm,credit,add_comm (∑ p ∈ BG11.active N, row e N p),sum_sdiff (sub N)]
  exact add_le_add (moment e hn he) le_rfl

/-- The extended plans remove the entire lower strip, independent of
how many distinct factors hit the strip. -/
theorem factor_floor (e : Plan) (hn : threshold ≤ N) (he : e.fringe = true)
    (hp : p ∈ pending e N) (hq : q ∈ (N-p).primeFactors) : 0.1345 ≤ V04.size N q := by
  have hz := (support e hn hp).2.1 he
  have h : 3 ≤ level N q := by
    by_contra! hl
    have hq' : level N q ∈ V20.low N (N-p) := by
      apply List.mem_filter.mpr
      refine ⟨?_,decide_eq_true (show level N q < 16 by omega)⟩
      rw [marks,List.mem_insertionSort]
      exact List.mem_map.mpr ⟨q,List.mem_dedup.mpr
        (Nat.mem_primeFactors_iff_mem_primeFactorsList.mp hq),rfl⟩
    have hs : level N q ∈ (V20.low N (N-p)).filter (· < 3) :=
      List.mem_filter.mpr ⟨hq',decide_eq_true hl⟩
    unfold Base60.h Duo55.hits at hz
    rw [List.length_eq_zero_iff.mp hz] at hs
    simp at hs
  have ht := (V18.le_level_iff (by decide : 1 ≤ 3) (by decide)).mp h
  norm_num [edges,List.getD] at ht
  unfold V04.size
  linarith only [ht]

def earlyRows (N : ℕ) :=
  (BG11.active N).filter fun p => ∃ q ∈ (N-p).primeFactors, V04.size N q < 0.1345

theorem old_subset (e : Plan) (hn : threshold ≤ N) :
    B76N20.rest N ⊆ discharged e N := by
  intro p hp
  obtain ⟨ht,h⟩ := mem_filter.mp hp
  obtain ⟨ht,hno⟩ := mem_sdiff.mp ht
  exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨ht,h⟩,fun hm => hno (support e hn hm).1⟩

theorem expanded_subset (e : Plan) (hn : threshold ≤ N) (he : e.fringe = true) :
    B76N20.rest N ∪ earlyRows N ⊆ discharged e N := by
  refine union_subset (old_subset e hn) ?_
  intro p hp
  obtain ⟨ht,q,hq,hl⟩ := mem_filter.mp hp
  exact mem_sdiff.mpr ⟨ht,fun hm => hl.not_ge (factor_floor e hn he hm hq)⟩

private theorem active_covered (e : Plan) (hn : threshold ≤ N) (he : Even N)
    {s : Finset ℕ} (hs : s ⊆ discharged e N) :
    (∑ p ∈ s, max (score N p) 0) + credit e N ≤
      overhead e * H N + 0.03575003575 * totalErr N := by
  have hpos : ∀ p ∈ discharged e N, 0 ≤ score N p :=
    fun _ hp => (mem_filter.mp (mem_sdiff.mp hp).1).2.le
  refine le_trans (add_le_add ?_ le_rfl) (paid e hn he)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs (fun p hp _ => hpos p hp))
  exact sum_le_sum fun p hp => (max_eq_left (hpos p (hs hp))).le

theorem residual_paid (hn : threshold ≤ N) (he : Even N) :
    (∑ p ∈ B76N20.rest N, max (score N p) 0) + credit .basic N ≤
      0.065154662 * H N + 0.03575003575 * totalErr N := by
  have h := active_covered .basic hn he (old_subset .basic hn)
  rw [show overhead .basic = 0.065154662 by norm_num [overhead,constant]] at h
  exact h

theorem extended_paid (hn : threshold ≤ N) (he : Even N) :
    (∑ p ∈ B76N20.rest N ∪ earlyRows N, max (score N p) 0) + credit .early N ≤
      0.083637584 * H N + 0.03575003575 * totalErr N := by
  have h := active_covered .early hn he (expanded_subset .early hn rfl)
  rw [show overhead .early = 0.083637584 by norm_num [overhead,constant]] at h
  exact h

theorem burden (e : Plan) (hn : threshold ≤ N) (he : Even N) :
    Clip76.burden N ≤ (OffDiagonal.count N:ℝ) + (500/89) *
      (overhead e * H N + 0.03575003575 * totalErr N + balance e N - credit e N) := by
  rw [Clip76.burden]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (le_sub_iff_add_le.mpr (due_upper e hn he))
    (by norm_num))

def signed (e : Plan) (N : ℕ) := ∑ p ∈ pending e N, W N (N-p)

theorem signed_upper (e : Plan) (hn : threshold ≤ N) :
    balance e N ≤ (ratio e : ℝ) * signed e N := by
  rw [balance,signed,mul_sum]
  exact sum_le_sum fun p hp => (support e hn hp).2.2

/-- The remaining coefficient is exactly one eighteenth in the units
of Clip76.burden. No positive-part projection is needed on this support. -/
theorem matched_burden (e : Plan) (hn : threshold ≤ N) (he : Even N)
    (hm : e.matching = true) :
    Clip76.burden N ≤ (OffDiagonal.count N:ℝ) + signed e N / 18 +
      (500/89) * (overhead e * H N + 0.03575003575 * totalErr N - credit e N) := by
  have h := signed_upper e hn
  rw [show (ratio e : ℝ) = 0.178 / 18 by norm_num [ratio,hm]] at h
  linarith only [burden e hn he,h]

def combinedCost (e : Plan) (N : ℕ) :=
  Short76.cost N + (OffDiagonal.count N:ℝ) + (80/89) * (A76N18.long N).card +
    (500/89) * (balance e N - credit e N)

def signedCost (e : Plan) (N : ℕ) :=
  Short76.cost N + (OffDiagonal.count N:ℝ) + (80/89) * (A76N18.long N).card +
    signed e N / 18 - (500/89) * credit e N

theorem combined (e : Plan) (hn : threshold ≤ N) (he : Even N) :
    (5.1311666966050163 - (500/89) * overhead e) * H N + 3.32 * (H N / Real.log N) -
      69.690843 * totalErr N - combinedCost e N < (D b170 N:ℝ) := by
  have h := Fusion76.combined hn he
  unfold Short76.combined at h
  unfold combinedCost
  linarith only [h,burden e hn he,Band55.total_nonneg N]

theorem signed_count (e : Plan) (hn : threshold ≤ N) (he : Even N)
    (hm : e.matching = true) :
    (5.1311666966050163 - (500/89) * overhead e) * H N + 3.32 * (H N / Real.log N) -
      69.690843 * totalErr N - signedCost e N < (D b170 N:ℝ) := by
  have h := Fusion76.combined hn he
  unfold Short76.combined at h
  unfold signedCost
  linarith only [h,matched_burden e hn he hm,Band55.total_nonneg N]

#print axioms residual_paid
#print axioms extended_paid
#print axioms burden
#print axioms combined
#print axioms signed_count

/- The same progression mass includes the overlapping short complements.
Deduct their exact score from the credit, not a uniform fraction from
every short representation. -/
def overlap (N : ℕ) := ∑ p ∈ candidates N ∩ A76N18.short N, score N p

def netCredit (e : Plan) (N : ℕ) := credit e N - overlap N

theorem short_paid (e : Plan) (hn : threshold ≤ N) (hf : e.fringe = true)
    (hp : p ∈ A76N18.short N) : score N p ≤ row e N p := by
  obtain ⟨r,q,_,_,he,hb,_,_,_,hs⟩ := A76N18.structure_short hn hp
  have hm : r ∈ G19.late N ∧ pivot e (level N r) = 0.1165 := by
    rcases hb with h|h
    · obtain ⟨ha,hc⟩ := mem_filter.mp h
      exact ⟨ha,by rw [hc]; simp [pivot,hf]⟩
    · obtain ⟨ha,hc⟩ := mem_filter.mp h
      exact ⟨ha,by rw [hc]; simp [pivot,hf]⟩
  have hr : r ∈ (G19.late N).filter fun t => t ∣ N-p :=
    mem_filter.mpr ⟨hm.1, he.symm ▸ dvd_mul_right r q⟩
  refine le_trans ?_ (single_le_sum (f := fee e N) (fun _ _ => fee_nn _ _ _) hr)
  rw [hs,fee,hm.2]
  push_cast
  exact le_max_right _ _

theorem netCredit_nn (e : Plan) (hn : threshold ≤ N) (hf : e.fringe = true) :
    0 ≤ netCredit e N := by
  have sub' : candidates N ∩ A76N18.short N ⊆ V20.survivors N \ BG11.active N := by
    intro p hp
    obtain ⟨hc,ht⟩ := mem_inter.mp hp
    refine mem_sdiff.mpr ⟨(mem_inter.mp (mem_filter.mp hc).1).1,fun ha => ?_⟩
    exact (mem_filter.mp ht).2.ne (mem_filter.mp (mem_filter.mp ha).1).2
  refine sub_nonneg.mpr ((sum_le_sum fun p hp => short_paid e hn hf (mem_inter.mp hp).2).trans ?_)
  exact sum_le_sum_of_subset_of_nonneg sub' fun _ _ _ => row_nn _ _ _

open private Article169.Clip76.paid from Union76
open private Article169.A76N18.fits from A76N18
open private Article169.BG09.sum_cap from Route57.G09

/-- Refine Union76.combine by retaining the intersection sum. -/
theorem exact_union (hn : threshold ≤ N) :
    Clip76.mass N + ((Band59.short N).card:ℝ) + (A76N18.short N).card ≤
      (D b170 N:ℝ) + Clip76.burden N + (500/89) * overlap N := by
  let s := Band59.short N
  let t := A76N18.short N
  let a := candidates N \ t
  let z := a.filter fun p ↦ p ∈ trios N
  let u := a \ z
  let g := (primes N).filter fun p ↦ Fits b170 (N-p)
  let v := (Base57.clean N).filter fun p ↦ Sector.high (N-p) N
  have st : Disjoint s t := by
    refine disjoint_left.mpr fun p hp hq ↦ ?_
    have h1 : (Anchor57.start N p).card = 1 := (mem_filter.mp (mem_filter.mp hp).1).2
    have h0 : (Anchor57.start N p).card = 0 :=
      (mem_filter.mp (mem_inter.mp (mem_filter.mp hq).1).1).2.1
    omega
  have ds : Disjoint (s ∪ t) u := by
    refine disjoint_left.mpr fun p hp hu ↦ ?_
    obtain ⟨hh,ht⟩ := mem_sdiff.mp (mem_sdiff.mp hu).1
    exact (mem_union.mp hp).elim (fun h ↦ disjoint_left.mp (Clip76.disjoint hn) h hh) ht
  have inc : (s ∪ t) ∪ u ⊆ g ∪ v := by
    intro p hp
    rcases mem_union.mp hp with h|h
    · rcases mem_union.mp h with h|h
      · exact mem_union_left _ (Article169.Clip76.paid hn h)
      · exact mem_union_left _ (Article169.A76N18.fits hn h (by norm_num [A76N18.index,b170]))
    obtain ⟨ha,hout⟩ := mem_sdiff.mp h
    obtain ⟨hc,hl,_⟩ := mem_filter.mp (mem_sdiff.mp ha).1
    obtain ⟨hs,hr⟩ := mem_inter.mp hc
    by_cases hf : Fits b170 (N-p)
    · exact mem_union_left _ (mem_filter.mpr ⟨(mem_sdiff.mp hr).1,hf⟩)
    by_cases ht : Two (N-p)
    · exact mem_union_right _ (mem_filter.mpr ⟨hc,BG05.obstruction hn hc ht hf⟩)
    have hlive : p ∈ Angle.live N := mem_filter.mpr ⟨hr,(mem_filter.mp hs).2,ht⟩
    exact (hout (mem_filter.mpr ⟨ha,mem_filter.mpr
      ⟨hlive,hl.antisymm (Pricing.live_rank hn hlive).1⟩⟩)).elim
  have hcard : (s.card:ℝ) + t.card + u.card ≤ (D b170 N:ℝ) + OffDiagonal.count N := by
    have h : ((s ∪ t) ∪ u).card ≤ D b170 N + OffDiagonal.count N :=
      (card_le_card inc).trans ((card_union_le g v).trans (Nat.add_le_add le_rfl (BG05.high_count N)))
    rw [card_union_of_disjoint ds,card_union_of_disjoint st] at h
    exact_mod_cast h
  have hz : (∑ p ∈ z, score N p) ≤ due N :=
    (sum_le_sum fun _ _ ↦ le_max_left _ _).trans
      (sum_le_sum_of_subset_of_nonneg (show z ⊆ trios N from fun _ hp ↦ (mem_filter.mp hp).2)
        fun _ _ _ ↦ le_max_right _ _)
  have hu := Article169.BG09.sum_cap N u
  have ha : (∑ p ∈ candidates N, score N p) =
      (∑ p ∈ u, score N p) + (∑ p ∈ z, score N p) + ∑ p ∈ candidates N ∩ t, score N p := by
    rw [show u = a \ z from rfl,sum_sdiff_eq_sub (show z ⊆ a from filter_subset _ _),
      sub_add_cancel,show a = candidates N \ (candidates N ∩ t) from by
        ext x; simp only [a,mem_sdiff,mem_inter]; tauto,
      sum_sdiff_eq_sub inter_subset_left,sub_add_cancel]
  change Clip76.mass N + (s.card:ℝ) + t.card ≤
    (D b170 N:ℝ) + Clip76.burden N + (500/89) * (∑ p ∈ candidates N ∩ t, score N p)
  unfold Clip76.mass Clip76.burden
  rw [div_eq_mul_inv,show (0.178:ℝ)⁻¹ = 500/89 by norm_num]
  linarith only [ha,hu,hz,hcard]

/-- After paying the exact overlap the two short counts enter with
coefficient one. netCredit is nonnegative for .early and .both. -/
def fullCost (e : Plan) (N : ℕ) :=
  Short76.cost N + (OffDiagonal.count N:ℝ) + (A76N18.long N).card +
    (500/89) * (balance e N - netCredit e N)

theorem full_count (e : Plan) (hn : threshold ≤ N) (he : Even N) :
    (5.32993942932411734 - (500/89) * overhead e) * H N + 3.32 * (H N / Real.log N) -
      71.869843 * totalErr N - fullCost e N < (D b170 N:ℝ) := by
  unfold fullCost netCredit
  linarith only [exact_union hn, Fusion76.joined hn he, A76N18.short_lower hn he,
    burden e hn he, Band55.total_nonneg N]

/-- Explicit bound without the intersection or a credit on the right. -/
theorem full_early (hn : threshold ≤ N) (he : Even N) :
    4.860065361908387 * H N + 3.32 * (H N / Real.log N) - 71.869843 * totalErr N -
      (Short76.cost N + (OffDiagonal.count N:ℝ) + (A76N18.long N).card +
        (500/89) * balance .early N) < (D b170 N:ℝ) := by
  have h := full_count .early hn he
  rw [show overhead .early = 0.083637584 by norm_num [overhead,constant]] at h
  unfold fullCost at h
  linarith only [h,netCredit_nn .early hn rfl,P13.hpos (above hn)]

theorem full_matched (hn : threshold ≤ N) (he : Even N) :
    4.5936817439308589 * H N + 3.32 * (H N / Real.log N) - 71.869843 * totalErr N -
      (Short76.cost N + (OffDiagonal.count N:ℝ) + (A76N18.long N).card +
        signed .both N / 18) < (D b170 N:ℝ) := by
  have h := full_count .both hn he
  rw [show overhead .both = 0.131053868 by norm_num [overhead,constant]] at h
  unfold fullCost at h
  have hs := signed_upper .both hn
  rw [show (ratio .both : ℝ) = 0.178 / 18 by norm_num [ratio,Plan.matching]] at hs
  linarith only [h,hs,netCredit_nn .both hn rfl,P13.hpos (above hn)]

#print axioms full_early
#print axioms full_matched

/-- Geometric form of the paid region. Every plan clears triples
with two distinct prime factors strictly below N^0.24125. -/
def inner (N p : ℕ) := (N-p).primeFactors.filter fun q => V04.size N q < 0.24125

private theorem inner_level (hq : q ∈ inner N p) : level N q < 13 := by
  by_contra! h
  have hx := (V18.le_level_iff (by decide : 1 ≤ 13) (by decide)).mp h
  norm_num [edges,List.getD] at hx
  have hu := (mem_filter.mp hq).2
  unfold V04.size at hu
  linarith only [hx,hu]

private theorem inner_pivot (e : Plan) : ∀ j, j < 13 → pivot e j ≤ 0.2055 := by
  cases e <;> decide +kernel

theorem inner_cap (e : Plan) (hn : threshold ≤ N) (hp : p ∈ pending e N) :
    (inner N p).card ≤ 1 := by
  obtain ⟨ht,hl⟩ := mem_filter.mp hp
  have hu := two_low hn ht
  have hs : inner N p ⊆ lowFactors N p := by
    intro q hq
    exact mem_filter.mpr ⟨(mem_filter.mp hq).1,(inner_level hq).trans (by decide)⟩
  by_contra! hh
  have hc : (lowFactors N p).card = 2 := by
    have hi := card_le_card hs
    omega
  have eq : inner N p = lowFactors N p := eq_of_subset_of_card_le hs (by omega)
  have h : (∑ _q ∈ lowFactors N p, (0.089:ℝ)) ≤
      ∑ q ∈ lowFactors N p, (0.2945 - min (V04.size N q) (pivot e (level N q) : ℝ)) := by
    refine sum_le_sum fun q hq => ?_
    rw [← eq] at hq
    have hc' := (Rat.cast_le (K:=ℝ)).mpr (inner_pivot e _ (inner_level hq))
    push_cast at hc'
    exact le_sub_comm.mpr ((min_le_right _ _).trans (hc'.trans (by norm_num)))
  rw [sum_const,nsmul_eq_mul,hc,Nat.cast_ofNat] at h
  unfold left at hl
  linarith only [hl,h]

def covered (N : ℕ) := (trios N).filter fun p =>
  (∃ q ∈ (N-p).primeFactors, V04.size N q < 0.1345) ∨
    2 ≤ (inner N p).card ∨ p ∈ B76N20.rest N

/-- One payment for the union, without multiplicity or rank assumptions
on any other survivor. -/
theorem covered_paid (hn : threshold ≤ N) (he : Even N) :
    (∑ p ∈ covered N, max (score N p) 0) + credit .early N ≤
      0.083637584 * H N + 0.03575003575 * totalErr N := by
  let s := (covered N).filter fun p => 0 < score N p
  have hs : s ⊆ discharged .early N := by
    intro p hp
    obtain ⟨hp,hpos⟩ := mem_filter.mp hp
    obtain ⟨ht,hh⟩ := mem_filter.mp hp
    refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨ht,hpos⟩,fun hm => ?_⟩
    rcases hh with ⟨q,hq,hl⟩|hi|hr
    · exact hl.not_ge (factor_floor .early hn rfl hm hq)
    · exact (by decide : ¬ (2:ℕ) ≤ 1) (hi.trans (inner_cap .early hn hm))
    · exact (mem_sdiff.mp (old_subset .early hn hr)).2 hm
  have h := active_covered .early hn he hs
  rw [show overhead .early = 0.083637584 by norm_num [overhead,constant]] at h
  rw [show s = (covered N).filter (fun p => 0 < score N p) from rfl,sum_filter] at h
  refine le_trans (add_le_add (sum_le_sum fun p _ => ?_) le_rfl) h
  split
  · exact le_rfl
  · exact max_le (by linarith) le_rfl

#print axioms covered_paid
#print axioms matched_burden
#print axioms disjoint_long
end Article169.A77N20
