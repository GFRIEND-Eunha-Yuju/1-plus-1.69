import Positive76
import A76N18
import Route57.G19

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 20000000
set_option maxRecDepth 65536
open scoped Classical
namespace Article169.B76N20
open Finset Sift Tables Base57 BG19
open private Article169.Next75A18.limits from Next75A18
variable {N p : ℕ}

private def debit (i : ℕ) : ℕ :=
  [1895000,1750000,1600000,1517500,1427500,1277500,1107500,991875,
   962500,930000,747500,647500,532500,387500,317500,0].getD i 0

private theorem debit_le (hn : threshold ≤ N) (hp : p ∈ trios N)
    {q : ℕ} (hq : q ∈ lowFactors N p) :
    (debit (level N q) : ℝ) ≤ 10^7 * pay N q := by
  have hi := (mem_filter.mp hq).2
  have ha : q ∈ J12a.band N (level N q) :=
    mem_filter.mpr ⟨(mem_filter.mp ((low_eq hn hp) ▸ hq :
      q ∈ (G19.late N).filter fun q => q ∣ N-p)).1,rfl⟩
  have he := (Article169.Next75A18.limits hn hi ha).2
  have hb : (debit (level N q) : ℝ) ≤ 10^7 * (0.2945 - Range52.edge (level N q+1)) := by
    generalize level N q = i at hi ⊢
    interval_cases i <;> norm_num [debit, Range52.edge, Tables.edges, List.getD]
  have hh : y - V04.size N q ≤ pay N q := le_max_right _ _
  unfold y at hh
  linarith only [he,hb,hh]

private theorem discrete (hn : threshold ≤ N) (hp : p ∈ trios N) :
    (V20.low N (N-p)).length ≤ 2 ∧
    10^7 * score N p ≤ 1780000 - (((V20.low N (N-p)).map debit).sum : ℝ) := by
  let l := (N-p).primeFactorsList.dedup.filter (fun q => level N q < 16)
  have hl : l.Nodup := (List.nodup_dedup _).filter _
  have hset : l.toFinset = lowFactors N p := by
    ext q
    simp [l, lowFactors]
  have hperm : (V20.low N (N-p)).Perm (l.map (level N)) := by
    unfold V20.low marks
    refine ((List.perm_insertionSort _ _).filter _).trans ?_
    rw [List.filter_map]
    exact List.Perm.refl _
  constructor
  · rw [hperm.length_eq,List.length_map,← List.toFinset_card_of_nodup hl,hset]
    exact two_low hn hp
  have hd := sum_le_sum (s := lowFactors N p) (fun q hq => debit_le hn hp hq)
  rw [← mul_sum,← cost_low,← hset,List.sum_toFinset _ hl] at hd
  rw [(hperm.map debit).sum_eq,List.map_map,score,Nat.cast_list_sum,List.map_map]
  simp only [Function.comp_def] at hd ⊢
  linarith only [hd]

/-- Millionths of signed W.  The unpriced region is confined to double
low rows missing band 15, with unnormalized score at most 0.060. -/
private def schedule : List (List ℕ) :=
  [[0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 3786],
   [0, 0, 0, 0, 0, 11358],
   [0, 0, 0, 0, 0, 9868],
   [0, 0, 0, 0, 0, 11533],
   [0, 0, 0, 0, 23346, 13056],
   [0, 0, 0, 0, 22399, 14489],
   [0, 0, 0, 31226, 22676, 15357],
   [0, 0, 31469, 25323, 20076, 14738],
   [0, 0, 0, 27237, 21381, 15324],
   [0, 0, 0, 32558, 25779, 17710],
   [0, 0, 0, 32905, 26664, 18526],
   [0, 0, 30076, 27131, 23472, 17774],
   [0, 0, 0, 25365, 22610, 17827],
   [0, 0, 0, 0, 20642, 16999],
   [0, 0, 0, 0, 0, 15266]]

def rate (s : List ℕ) : ℕ :=
  match s with
  | [] => 9889
  | [i] => [0, 758, 3786, 4503, 5662, 7160, 8610, 9494, 9379, 9752, 11473, 12200, 12244, 12681, 12422, 12003].getD i 0
  | [i,j] => if 10 ≤ j then ((schedule.getD i []).getD (j-10) 0) else 0
  | _ => 0

private def good (s : List ℕ) : Prop :=
  let d := 1780000 - ((s.map debit).sum : ℤ)
  (0 < d → (s.length ≤ 1 ∨ 15 ∈ s ∨ 0 < rate s ∨ 600000 < d) →
    1000000 * d ≤ (rate s : ℤ) * units s) ∧
  (285000 < d → 0 < units s)
private instance (s : List ℕ) : Decidable (good s) := by unfold good; infer_instance

private theorem small : good [] ∧ (∀ i, i < 16 → good [i]) ∧
    (∀ i, i < 16 → ∀ j, j < 16 → i ≤ j → good [i,j]) := by decide +kernel

private theorem good_low (hn : threshold ≤ N) (hp : p ∈ trios N) :
    good (V20.low N (N-p)) := by
  have hl := (discrete hn hp).1
  have hs : (V20.low N (N-p)).Pairwise (· ≤ ·) :=
    (List.pairwise_insertionSort (· ≤ ·) _).sublist List.filter_sublist
  have hb : ∀ i ∈ V20.low N (N-p), i < 16 :=
    fun _ hi => of_decide_eq_true (List.mem_filter.mp hi).2
  generalize V20.low N (N-p) = s at hl hs hb ⊢
  match s with
  | [] => exact small.1
  | [i] => exact small.2.1 i (hb _ (by simp))
  | [i,j] =>
      exact small.2.2 i (hb _ (by simp)) j (hb _ (by simp))
        ((List.pairwise_cons.mp hs).1 j (by simp))
  | _::_::_::_ => simp at hl

def slice (N : ℕ) := (trios N).filter fun p =>
  0 < score N p ∧ ((V20.low N (N-p)).length ≤ 1 ∨
    15 ∈ V20.low N (N-p) ∨ 0 < rate (V20.low N (N-p)) ∨ 0.060 < score N p)

def signedFee (N p : ℕ) : ℝ :=
  (rate (V20.low N (N-p)) : ℝ) / 1000000 * W N (N-p)

theorem point (hn : threshold ≤ N) (hp : p ∈ slice N) :
    score N p ≤ signedFee N p := by
  obtain ⟨ht,hs,hh⟩ := mem_filter.mp hp
  have hd := (discrete hn ht).2
  have hg := good_low hn ht
  rw [signedFee,W,ite_eq_left (mem_filter.mp (mem_filter.mp ht).1).2.1,V20.units_low]
  generalize V20.low N (N-p) = s at hd hg hh ⊢
  let d := (1780000 : ℤ) - (s.map debit).sum
  have h : 10^7 * score N p ≤ (d:ℝ) := by
    unfold d
    rw [Int.cast_sub,Int.cast_natCast,Int.cast_ofNat]
    exact hd
  have hpos : 0 < d := by
    exact_mod_cast (show (0:ℝ) < d by linarith only [h,hs])
  have ha : s.length ≤ 1 ∨ 15 ∈ s ∨ 0 < rate s ∨ 600000 < d := by
    refine hh.imp_right (Or.imp_right (Or.imp_right fun hx => ?_))
    exact_mod_cast (show (600000:ℝ) < d by linarith only [h,hx])
  have hz : 1000000 * (d:ℝ) ≤ (rate s : ℝ) * (units s : ℝ) := by
    exact_mod_cast (show 1000000 * d ≤ (rate s : ℤ) * units s from hg.1 hpos ha)
  linarith only [h,hz]

theorem slice_upper (hn : threshold ≤ N) :
    (∑ p ∈ slice N, max (score N p) 0) ≤ ∑ p ∈ slice N, signedFee N p := by
  refine sum_le_sum fun p hp => ?_
  rw [max_eq_left (mem_filter.mp hp).2.1.le]
  exact point hn hp

def rest (N : ℕ) := (trios N \ slice N).filter fun p => 0 < score N p

theorem rest_support (hn : threshold ≤ N) (hp : p ∈ rest N) :
    (V20.low N (N-p)).length = 2 ∧ 15 ∉ V20.low N (N-p) ∧ score N p ≤ 0.060 := by
  obtain ⟨ht,hs⟩ := mem_filter.mp hp
  obtain ⟨ha,hb⟩ := mem_sdiff.mp ht
  have hh := (discrete hn ha).1
  simp only [slice,mem_filter,ha,hs,true_and,not_or,not_lt] at hb
  exact ⟨by omega,hb.2.1,hb.2.2.2⟩

theorem due_upper (hn : threshold ≤ N) :
    due N ≤ (∑ p ∈ slice N, signedFee N p) + 0.060 * (rest N).card := by
  have hf : slice N ⊆ trios N := filter_subset _ _
  have hr : (∑ p ∈ trios N \ slice N, max (score N p) 0) =
      ∑ p ∈ rest N, score N p := by
    rw [rest,sum_filter]
    refine sum_congr rfl fun p _ => ?_
    split
    · exact max_eq_left (by linarith)
    · exact max_eq_right (by linarith)
  rw [due,← sum_sdiff hf,hr,add_comm]
  refine add_le_add (slice_upper hn) ?_
  refine (sum_le_sum fun p hp => (rest_support hn hp).2.2).trans ?_
  rw [sum_const,nsmul_eq_mul,mul_comm]


/-- Remove all fees outside the actual slice, including higher ranks. -/
def outside (N : ℕ) := ∑ p ∈ Angle.live N \ slice N, V17.positive N (N-p)

def adjustment (N : ℕ) := ∑ p ∈ slice N,
  ((rate (V20.low N (N-p)) : ℝ) / 1000000 - 0.012681) * W N (N-p)

theorem signed_eq (hn : threshold ≤ N) :
    (∑ p ∈ slice N, W N (N-p)) = Top.total N - V17.saving N - outside N := by
  have hs : slice N ⊆ Angle.live N := (filter_subset _ _).trans (filter_subset _ _)
  have ht : (∑ p ∈ slice N, W N (N-p)) = ∑ p ∈ slice N, V17.positive N (N-p) := by
    refine sum_congr rfl fun p hp => (max_eq_left ?_).symm
    by_contra! hw
    have h := (mem_filter.mp hp).2.1.trans_le (point hn hp)
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (by positivity :
      0 ≤ (rate (V20.low N (N-p)) : ℝ) / 1000000) hw.le)) h
  rw [ht,V17.total_eq hn,outside,sum_sdiff_eq_sub hs]
  ring

theorem due_top (hn : threshold ≤ N) :
    due N ≤ 0.012681 * (Top.total N - V17.saving N - outside N) +
      adjustment N + 0.060 * (rest N).card := by
  rw [← signed_eq hn,adjustment,mul_sum,← sum_add_distrib]
  refine (due_upper hn).trans (add_le_add (sum_le_sum fun p _ => ?_) le_rfl)
  unfold signedFee
  exact le_of_eq (by ring)

/-- Only double lows can incur a surcharge above 0.012681. -/
theorem single_rate (s : List ℕ) (h : s.length ≤ 1) : rate s ≤ 12681 := by
  match s with
  | [] => decide
  | [i] =>
    by_cases hi : i < 16
    · interval_cases i <;> decide
    · simp only [rate,List.getD]
      rw [List.getElem?_eq_none (by simpa using le_of_not_gt hi)]
      decide
  | _::_::_ => simp at h

theorem zero_label : units [10,10] = 0 ∧
    1780000 - ([10,10].map debit).sum = 285000 := by decide +kernel

#print axioms due_upper
#print axioms due_top
end Article169.B76N20
