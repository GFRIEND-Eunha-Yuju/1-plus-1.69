import High100
import A100N14

/-! Rank-three remainder.  Separate the sorted low words before applying
the tariff.  All decisions on the finite price table are kernel checks. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 9000000
open scoped Classical
namespace Article169.A101N17
open Real Finset Tables Angle Pricing
open A99N02 (Triple Key triples rank3 shift digit label weight bill)
open A100N02 (actual remainder)
open A99N14 (basic dust)
open private Article169.BE12.words Article169.BE12.mem_words from Route56.E12
variable {N : ℕ} {t : Triple}

def rest (N : ℕ) := triples N \ actual N

def word (k : Key) : List ℕ :=
  ([k.1.1,k.2.1.1,k.2.2.1].insertionSort (· ≤ ·)).filter (· < 16)

lemma low_eq (ht : t ∈ triples N) :
    V20.low N (N - shift N t) = word (label N t) := by
  obtain ⟨a,b,c⟩ := t
  obtain ⟨_,hab,hbc,_⟩ := mem_filter.mp ht
  change a < b at hab
  change b < c at hbc
  have hd : [a,b,c].Nodup := by simp [hab.ne,hbc.ne,(hab.trans hbc).ne]
  rw [V20.low,marks,(A99N02.recover ht).2.2,(A99N02.recover ht).2.1,List.dedup_eq_self.mpr hd]
  rfl

lemma below {q : ℕ} (h : log q / log N < 0.2945) : level N q < 16 := by
  have he : ∀ i ∈ range 24, 15 ≤ i → (589/2000:ℚ) ≤ edges.getD (i+1) 0 := by
    decide +kernel
  have hs : ((range 24).filter fun i ↦ (edges.getD (i+1) 0:ℝ) ≤ log q / log N) ⊆ range 15 := by
    intro i hi
    obtain ⟨hi,hu⟩ := mem_filter.mp hi
    apply mem_range.mpr
    by_contra! hh
    have hl := Rat.cast_le (K:=ℝ) |>.mpr (he i hi hh)
    push_cast at hl
    linarith only [h,hl,hu]
  exact lt_of_le_of_lt (card_le_card hs) (by simp)

lemma rank_mem (ht : t ∈ triples N) : shift N t ∈ rank3 N := by
  obtain ⟨a,b,c⟩ := t
  exact (A99N02.recover ht).1

lemma nonempty (ht : t ∈ rest N) : word (label N t) ≠ [] := by
  obtain ⟨ht,hout⟩ := mem_sdiff.mp ht
  rw [← low_eq ht]
  intro h
  have hp := rank_mem ht
  apply hout
  refine mem_filter.mpr ⟨ht,mem_filter.mpr ⟨hp,(mem_filter.mp (mem_filter.mp hp).1).2.1.1,?_⟩⟩
  intro q hq
  by_contra! hu
  have hm : level N q ∈ V20.low N (N - shift N t) := by
    exact List.mem_filter.mpr ⟨(List.mem_insertionSort (· ≤ ·)).mpr
      (List.mem_map.mpr ⟨q,List.mem_dedup.mpr
        (Nat.mem_primeFactors_iff_mem_primeFactorsList.mp hq),rfl⟩),decide_eq_true (below hu)⟩
  simp [h] at hm

def amount (s : List ℕ) : ℝ := ((basic s + dust s : ℕ) : ℝ) / 10^7
def tariff (k : Key) := ∑ i ∈ range 20, bill k i

lemma tariff_eq (ht : t ∈ triples N) :
    pay (charge N) (N - shift N t) = tariff (label N t) := by
  obtain ⟨a,b,c⟩ := t
  rw [(A99N02.recover ht).2.2]
  exact sum_congr rfl fun _ hi ↦ A99N02.charge_eq ht hi

lemma tariff_nn (ht : t ∈ triples N) : 0 ≤ tariff (label N t) := by
  rw [← tariff_eq ht]
  exact sum_nonneg fun i _ ↦ charge_nonneg N i _

theorem price (ht : t ∈ triples N) :
    weight (label N t) = max (amount (word (label N t)) - tariff (label N t)) 0 := by
  obtain ⟨hp,h3⟩ := mem_filter.mp (rank_mem ht)
  have hw : V17.positive N (N - shift N t) = amount (word (label N t)) := by
    rw [← low_eq ht]
    exact (A99N14.weight3 hp h3).1
  have hh := tariff_nn ht
  rw [← hw,V17.positive,← max_sub_sub_right]
  obtain ⟨a,b,c⟩ := t
  rw [← A99N02.exact_weight ht,← tariff_eq ht,(A99N02.recover ht).2.2,U20.residual]
  rw [← tariff_eq ht,(A99N02.recover ht).2.2] at hh
  rw [max_assoc,max_eq_right (sub_nonpos.mpr hh)]

/-- First possible second index with strictly positive base on a sorted pair. -/
def first (i : ℕ) := [16,15,15,15,15,14,13,12,12,12,11,11,12,13,14,15].getD i 16

def mainWord : List ℕ → Bool
  | [_] => true
  | [i,j] => decide (first i ≤ j)
  | _ => false

def roundWord (s : List ℕ) : Bool :=
  decide (s ∈ [[1,1],[1,2],[1,6],[1,7],[1,11],[1,13],[2,6],[2,11],
    [3,6],[3,11],[4,6],[6,6],[6,7],[6,11]])

def pairWords := Article169.BE12.words 16 2

theorem census :
    pairWords.length = 136 ∧ (pairWords.filter mainWord).length = 41 ∧
    (pairWords.filter roundWord).length = 14 ∧
    (pairWords.filter (fun s ↦ !mainWord s && !roundWord s)).length = 81 := by
  decide +kernel

def spec (s : List ℕ) : Prop :=
    (mainWord s = false → basic s = 0) ∧
    (mainWord s = true → 0 < basic s ∧ dust s = 0) ∧
    (roundWord s = true → basic s = 0 ∧ dust s = 1 ∧ 15 ∉ s) ∧
    (roundWord s = false → dust s = 0) ∧
    basic s + dust s ≤ 148301887 ∧
    (s.length = 2 → basic s + dust s ≤ 116603774) ∧
    (15 ∉ s → basic s + dust s ≤ 117735849)

instance instSpec (s : List ℕ) : Decidable (spec s) := by unfold spec; infer_instance

private theorem table : ∀ n : Fin 3,
    (Article169.BE12.words 16 n.val).all (fun s ↦ decide (s ≠ [] → spec s)) = true := by
  decide +kernel

theorem classify (hn : threshold ≤ N) (ht : t ∈ rest N) : spec (word (label N t)) := by
  have hp := rank_mem (mem_sdiff.mp ht).1
  have he := nonempty ht
  rw [← low_eq (mem_sdiff.mp ht).1] at he ⊢
  let s := V20.low N (N - shift N t)
  have hs : s.Pairwise (· ≤ ·) :=
    (List.pairwise_insertionSort (· ≤ ·) _).sublist List.filter_sublist
  have hb : ∀ i ∈ s, i < 16 := fun _ h ↦ of_decide_eq_true (List.mem_filter.mp h).2
  have hl : s.length ≤ 2 := A100N14.support hn hp
  exact (of_decide_eq_true (List.all_eq_true.mp (table ⟨s.length,Nat.lt_succ_of_le hl⟩)
    s (Article169.BE12.mem_words (by decide) hs rfl hb))) he

theorem free (hn : threshold ≤ N) (ht : t ∈ rest N)
    (hm : mainWord (word (label N t)) = false) (hr : roundWord (word (label N t)) = false) :
    weight (label N t) = 0 := by
  obtain ⟨hb,_,_,hd,_⟩ := classify hn ht
  rw [price (mem_sdiff.mp ht).1,amount,hb hm,hd hr]
  simp only [Nat.add_zero,Nat.cast_zero,zero_div]
  exact max_eq_right (sub_nonpos.mpr (tariff_nn (mem_sdiff.mp ht).1))

lemma no_tariff (ht : t ∈ triples N) (ha : 15 ∉ word (label N t)) :
    tariff (label N t) = 0 := by
  rw [← low_eq ht] at ha
  rw [← tariff_eq ht]
  exact Z16.pay_eq_zero_of_no15 fun h ↦ ha (List.mem_filter.mpr ⟨h,by decide⟩)

theorem rounding (hn : threshold ≤ N) (ht : t ∈ rest N)
    (hr : roundWord (word (label N t)) = true) : weight (label N t) = 1e-7 := by
  obtain ⟨hb,hd,ha⟩ := (classify hn ht).2.2.1 hr
  rw [price (mem_sdiff.mp ht).1,amount,hb,hd,no_tariff (mem_sdiff.mp ht).1 ha]
  norm_num

def body (N : ℕ) := (rest N).filter fun t ↦ mainWord (word (label N t))
def specks (N : ℕ) := (rest N).filter fun t ↦ roundWord (word (label N t))

def net (k : Key) := max ((basic (word k):ℝ) / 10^7 - tariff k) 0

theorem body_price (hn : threshold ≤ N) (ht : t ∈ body N) :
    weight (label N t) = net (label N t) := by
  obtain ⟨ht,hm⟩ := mem_filter.mp ht
  rw [price (mem_sdiff.mp ht).1,amount,((classify hn ht).2.1 hm).2,Nat.add_zero]
  rfl

theorem split_exact (hn : threshold ≤ N) :
    remainder N = (∑ t ∈ body N, net (label N t)) + (specks N).card * (1e-7:ℝ) := by
  unfold body specks
  rw [← nsmul_eq_mul,← sum_const,sum_filter,sum_filter,← sum_add_distrib]
  refine sum_congr rfl fun t ht ↦ ?_
  change t ∈ rest N at ht
  by_cases hm : mainWord (word (label N t)) = true
  · have hr : ¬roundWord (word (label N t)) = true := by
      intro hr
      exact ((classify hn ht).2.1 hm).1.ne' ((classify hn ht).2.2.1 hr).1
    rw [ite_eq_left hm,ite_eq_right hr,add_zero]
    exact body_price hn (mem_filter.mpr ⟨ht,hm⟩)
  rw [ite_eq_right hm,zero_add]
  split
  · exact rounding hn ht (by assumption)
  · exact free hn ht (by simpa using hm) (by simpa using (by assumption :
      ¬roundWord (word (label N t)) = true))

theorem cap (hn : threshold ≤ N) (ht : t ∈ rest N) :
    weight (label N t) ≤ 14.8301887 ∧
    ((word (label N t)).length = 2 → weight (label N t) ≤ 11.6603774) ∧
    (15 ∉ word (label N t) → weight (label N t) ≤ 11.7735849) := by
  obtain ⟨_,_,_,_,h₁,h₂,h₃⟩ := classify hn ht
  have ht' := (mem_sdiff.mp ht).1
  rw [price ht',amount]
  have h := tariff_nn ht'
  refine ⟨max_le ?_ (by norm_num),fun he ↦ max_le ?_ (by norm_num),fun ha ↦ max_le ?_ (by norm_num)⟩
  · have hu := Nat.cast_le (α:=ℝ) |>.mpr h₁
    norm_num only [Nat.cast_ofNat] at hu
    linarith only [hu,h]
  · have hu := Nat.cast_le (α:=ℝ) |>.mpr (h₂ he)
    norm_num only [Nat.cast_ofNat] at hu
    linarith only [hu,h]
  · have hu := Nat.cast_le (α:=ℝ) |>.mpr (h₃ ha)
    norm_num only [Nat.cast_ofNat] at hu
    linarith only [hu,h]

/-- A genuine tariff slot in any coordinate, including repeated levels. -/
def tagged (k : Key) (j : ℕ) : Prop :=
  ∃ i ∈ range j, i ∈ k.1.2 ∨ i ∈ k.2.1.2 ∨ i ∈ k.2.2.2

lemma slot_nn (d : A99N02.Digit) (i : ℕ) : 0 ≤ A99N02.slot d i := by
  unfold A99N02.slot
  split <;> norm_num

lemma tariff_min {k : Key} {j u : ℕ} (h : tagged k j) (hj : j ≤ 20)
    (hu : ∀ i ∈ range j, u ≤ penalties.getD i 0) :
    (u:ℝ) / 10^7 ≤ tariff k := by
  obtain ⟨i,hi,hx⟩ := h
  have h₁ := slot_nn k.1 i
  have h₂ := slot_nn k.2.1 i
  have h₃ := slot_nn k.2.2 i
  have hs : 1 ≤ A99N02.slot k.1 i + (A99N02.slot k.2.1 i + A99N02.slot k.2.2 i) := by
    rcases hx with hx|hx|hx
    · rw [show A99N02.slot k.1 i = 1 from ite_eq_left hx]; linarith
    · rw [show A99N02.slot k.2.1 i = 1 from ite_eq_left hx]; linarith
    · rw [show A99N02.slot k.2.2 i = 1 from ite_eq_left hx]; linarith
  refine le_trans ?_ (single_le_sum (f:=bill k) ?_ (range_mono hj hi))
  · exact div_le_div_of_nonneg_right ((Nat.cast_le.mpr (hu i hi)).trans
      (le_mul_of_one_le_left (Nat.cast_nonneg _) hs)) (by norm_num)
  intro a _
  exact div_nonneg (mul_nonneg (add_nonneg (slot_nn _ _) (add_nonneg (slot_nn _ _) (slot_nn _ _)))
    (Nat.cast_nonneg _)) (by norm_num)

theorem tagged_free (ht : t ∈ rest N)
    (hs : word (label N t) = [1,15]) (hi : tagged (label N t) 5) :
    weight (label N t) = 0 := by
  have hh := tariff_min (u:=10188679) hi (by decide) (by decide +kernel)
  rw [price (mem_sdiff.mp ht).1,hs,amount,show basic [1,15] + dust [1,15] = 7924529 by decide]
  exact max_eq_right (by linarith only [hh])

/-- The secondary tariff removes [1,15] in slots 0 through 4.
The two further configurations can cost at most one rounding unit. -/
def erased (k : Key) : Prop := word k = [1,15] ∧ tagged k 5
def tiny (k : Key) : Prop :=
  (word k = [1,15] ∧ tagged k 19) ∨ (word k = [2,15] ∧ tagged k 1)

def paid (N : ℕ) := (body N).filter fun t ↦ ¬ erased (label N t)
def micro (N : ℕ) := (paid N).filter fun t ↦ tiny (label N t)
def core (N : ℕ) := (paid N).filter fun t ↦ ¬ tiny (label N t)

theorem micro_bound (ht : t ∈ micro N) : weight (label N t) ≤ 1e-7 := by
  obtain ⟨ht,hh⟩ := mem_filter.mp ht
  have ht' := (mem_sdiff.mp (mem_filter.mp (mem_filter.mp ht).1).1).1
  rw [price ht',amount]
  refine max_le ?_ (by norm_num)
  rcases hh with ⟨hs,hi⟩ | ⟨hs,hi⟩
  · have hh := tariff_min (u:=7924528) hi (by decide) (by decide +kernel)
    rw [hs,show basic [1,15] + dust [1,15] = 7924529 by decide]
    linarith only [hh]
  · have hh := tariff_min (u:=15849056) hi (by decide) (by decide +kernel)
    rw [hs,show basic [2,15] + dust [2,15] = 15849057 by decide]
    linarith only [hh]

theorem trimmed (hn : threshold ≤ N) :
    remainder N = (∑ t ∈ paid N, weight (label N t)) + (specks N).card * (1e-7:ℝ) := by
  rw [split_exact hn]
  apply congrArg (· + _)
  rw [← sum_congr (s₁:=body N) rfl (fun t ht ↦ body_price hn ht)]
  symm
  apply sum_subset (filter_subset _ _)
  intro t ht ho
  have he : erased (label N t) := by
    by_contra hn
    exact ho (mem_filter.mpr ⟨ht,hn⟩)
  exact tagged_free (mem_filter.mp ht).1 he.1 he.2

def corePrice (N : ℕ) := ∑ t ∈ core N, net (label N t)

theorem weighted (hn : threshold ≤ N) :
    remainder N ≤ corePrice N + (micro N).card * (1e-7:ℝ) + (specks N).card * (1e-7:ℝ) := by
  have hh : (∑ t ∈ core N, weight (label N t)) = corePrice N :=
    sum_congr rfl fun t ht ↦ body_price hn (mem_filter.mp (mem_filter.mp ht).1).1
  have hm := sum_le_sum (s:=micro N) fun t ht ↦ micro_bound ht
  rw [sum_const,nsmul_eq_mul] at hm
  rw [trimmed hn,← sum_filter_add_sum_filter_not (paid N) (fun t ↦ tiny (label N t))]
  change (∑ t ∈ micro N, weight (label N t)) + (∑ t ∈ core N, weight (label N t)) + _ ≤ _
  rw [hh,add_comm _ (corePrice N)]
  exact add_le_add (add_le_add le_rfl hm) le_rfl

theorem specks_bound (hn : threshold ≤ N) (he : Even N) :
    (specks N).card * (1e-7:ℝ) <
      0.0000003609191063649 * H N + 0.0000009 * Charge55.totalErr N := by
  have hs : (specks N).card ≤ (A100N14.marked N).card := by
    apply card_le_card_of_injOn (shift N)
    · intro t ht
      obtain ⟨ht,hr⟩ := mem_filter.mp ht
      have hu := (mem_sdiff.mp ht).1
      refine mem_filter.mpr ⟨rank_mem hu,?_⟩
      rw [low_eq hu,((classify hn ht).2.2.1 hr).2.1]
      decide
    exact A99N02.unique.mono (show specks N ⊆ triples N from
      fun _ ht ↦ (mem_sdiff.mp (mem_filter.mp ht).1).1)
  have hm := A100N14.marked_upper hn he
  rw [A100N14.marked_cost hn] at hm
  linarith only [hm,Nat.cast_le (α:=ℝ) |>.mpr hs]

/-- Charge both residual classes simultaneously, using a single copy of
each band count even when the two classes use the same index. -/
def light (N : ℕ) := micro N ∪ specks N

lemma light_mem (hn : threshold ≤ N) (ht : t ∈ light N) :
    t ∈ rest N ∧ 0 < A100N14.hits (word (label N t)) + (word (label N t)).count 2 := by
  rcases mem_union.mp ht with h|h
  · obtain ⟨hp,hh⟩ := mem_filter.mp h
    refine ⟨(mem_filter.mp (mem_filter.mp hp).1).1,?_⟩
    rcases hh with ⟨he,_⟩|⟨he,_⟩ <;> rw [he] <;> decide
  obtain ⟨ht,hr⟩ := mem_filter.mp h
  have hd := ((classify hn ht).2.2.1 hr).2.1
  have hh := (A100N14.price hn (rank_mem (mem_sdiff.mp ht).1)).1
  rw [low_eq (mem_sdiff.mp ht).1,hd] at hh
  exact ⟨ht,by omega⟩

theorem light_count (hn : threshold ≤ N) :
    ((micro N).card:ℝ) + (specks N).card ≤ A100N14.bands N + J12a.bandCount N 2 := by
  have hd : Disjoint (micro N) (specks N) := by
    refine disjoint_left.mpr fun t hm hs ↦ ?_
    have hb := (mem_filter.mp (mem_filter.mp hm).1).1
    obtain ⟨ht,hr⟩ := mem_filter.mp hs
    exact ((classify hn ht).2.1 (mem_filter.mp hb).2).1.ne' ((classify hn ht).2.2.1 hr).1
  have hu : light N ⊆ triples N := fun _ ht ↦ (mem_sdiff.mp (light_mem hn ht).1).1
  have hs : (light N).image (shift N) ⊆ V20.survivors N := by
    rw [R55.survivors_eq hn]
    intro p hp
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hp
    exact R55.live_subset hn (mem_filter.mp (rank_mem (hu ht))).1
  rw [← Nat.cast_add,← card_union_of_disjoint hd,A100N14.count_eq,BL14.bandCount_eq,
    ← sum_add_distrib]
  change ((light N).card:ℝ) ≤ _
  rw [← card_image_of_injOn (A99N02.unique.mono hu)]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs ?_)
  · rw [← mul_one (((light N).image (shift N)).card:ℝ),← nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro p hp
    have hv := hs hp
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hp
    simp only [BL14.hits,sum_boole,BN01.band_card hv (by decide : 2 < 16),low_eq (hu ht)]
    exact_mod_cast (show 1 ≤ A100N14.hits (word (label N t)) + (word (label N t)).count 2 from
      (light_mem hn ht).2)
  · intro p hp _
    simp only [BL14.hits,sum_boole]
    positivity

lemma band_two (hn : threshold ≤ N) (he : Even N) :
    J12a.bandCount N 2 ≤ 1.5430162978 * H N + 3 * Charge55.totalErr N := by
  have h := Rat.cast_le (K:=ℝ) |>.mpr
    (show 12.902353 * BE15.budget 2 ≤ 1.5430162978 by decide +kernel)
  push_cast at h
  refine (Integrated56.price hn he (by decide : 2 < 16)).trans (add_le_add ?_ le_rfl)
  have ha : (0:ℚ) ≤ BE15.budget 2 := by decide +kernel
  refine (mul_le_mul_of_nonneg_right (Integrated56.product hn he)
    (show (0:ℝ) ≤ BE15.budget 2 by exact_mod_cast ha)).trans ?_
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right h (P13.hpos (above hn)).le

theorem reduced (hn : threshold ≤ N) (he : Even N) :
    remainder N ≤ corePrice N + 5.179147361449e-7 * H N + 1.2e-6 * Charge55.totalErr N := by
  linarith only [weighted hn,light_count hn,A100N14.bands_upper hn he,band_two hn he]

/-- A counting interface requiring neither discrepancy nor distribution
estimates inside a low word. -/
def quote (k : Key) : ℝ :=
  if (word k).length = 2 then 11.6603774
  else if 15 ∈ word k then 14.8301887 else 11.7735849

def budget (N : ℕ) :=
  (∑ t ∈ core N, quote (label N t)) + ((micro N).card + ((specks N).card:ℝ)) * 1e-7

theorem count_bound (hn : threshold ≤ N) : remainder N ≤ budget N := by
  have hh : corePrice N ≤ ∑ t ∈ core N, quote (label N t) := by
    refine sum_le_sum fun t ht ↦ ?_
    have hb := (mem_filter.mp (mem_filter.mp ht).1).1
    rw [← body_price hn hb,quote]
    obtain ⟨h₁,h₂,h₃⟩ := cap hn (mem_filter.mp hb).1
    split
    · exact h₂ (by assumption)
    split
    · exact h₁
    exact h₃ (by assumption)
  unfold budget
  linarith only [weighted hn,hh]

/-- Direct substitution at the R100 high-sector interface. -/
theorem margin (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N +
      (8.53526470425464620765080 * H N + Rank100.credits N - A99N13.tailDebt N -
      corePrice N - ((micro N).card + ((specks N).card:ℝ)) * 1e-7) / 18 < (D b170 N:ℝ) := by
  linarith only [High100.margin hn he,weighted hn]

#print axioms below
#print axioms nonempty
#print axioms price
#print axioms census
#print axioms classify
#print axioms free
#print axioms rounding
#print axioms split_exact
#print axioms cap
#print axioms tagged_free
#print axioms micro_bound
#print axioms trimmed
#print axioms weighted
#print axioms specks_bound
#print axioms light_count
#print axioms reduced
#print axioms count_bound
#print axioms margin

end Article169.A101N17
