import Route59.Base59
import Route58.N16
import Route58.N12

/-! Additional credit from the full pair and triple tables. Separate the early prefix
from the remaining labels, keeping the positive fourth-order contribution of the prefix.
The tail is controlled by tests on one and two labels, independently of its length. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 15000000
set_option maxRecDepth 32768
open scoped Classical
namespace Article169.BP16
open Finset Sift Tables Book52
open private Article169.BE09.price Article169.BE09.coeff Article169.BE09.transpose
  Article169.BE09.lookup Article169.BE09.part Article169.BE09.step Article169.BE09.double
  Article169.BE09.nonneg Article169.BE09.sub_map Article169.BE09.single_exact from Route56.E09
open private Article169.BN16.floor_cost Article169.BN16.length_le from Route58.N16
variable {N p : ℕ}

/-- Increment above the switched ledger, in units of ten millionths. -/
def gain (e z : ℕ) : ℤ :=
  94572329 * (e.choose 2 : ℤ) + 75238993 * (z.choose 2 : ℤ) -
    74553785 * (e.choose 3 : ℤ) - 135534728 * (z.choose 3 : ℤ)

local notation "cf" => Article169.BE09.coeff
local notation "P" => Article169.BE09.part

private def pair (x : List ℕ) :=
  cf x + cf (x.map coarse) + BE10.debitPair true x

private def mix (f : List ℕ → ℤ) (k : ℕ) (u y : List ℕ) :=
  P (fun x ↦ f (x ++ y)) k u

private def base (u : List ℕ) :=
  P pair 2 u + P cf 3 u + P cf 4 u - gain u.length (u.count 0)

private def one (u y : List ℕ) := mix pair 1 u y + mix cf 2 u y

private def pen (y : List ℕ) : ℤ := if y == [3,3] then 1698114 else 0

private def cap (u : List ℕ) : ℤ :=
  ((1148 + 20 * u.count 0 + 34 * u.length : ℕ) / 154 : ℕ) - (u.length : ℤ)

private def two (u y : List ℕ) :=
  pair y + mix cf 1 u y - (cap u - 2) * pen y

private def share (u y : List ℕ) := base u + cap u * one u y

private def valid (u : List ℕ) : Prop :=
  2 ≤ cap u ∧ 0 ≤ base u ∧
  (∀ i ∈ List.range 16, 3 ≤ i → 0 ≤ share u [i]) ∧
  ∀ i ∈ List.range 16, 3 ≤ i → ∀ j ∈ List.range 16, i ≤ j →
    0 ≤ share u [i] + share u [j] + cap u * (cap u - 1) * two u [i,j]

private instance (u : List ℕ) : Decidable (valid u) := by unfold valid; infer_instance

private def cut (i : ℕ) := if i < 3 then 0 else 1

private def check (n : ℕ) : Prop :=
  ∀ u ∈ X01.enum cut n 1 0, 0 < gain u.length (u.count 0) → valid u

private instance (n : ℕ) : Decidable (check n) := by unfold check; infer_instance

private theorem split1 (f : List ℕ → ℤ) (u t : List ℕ) :
    P f 1 (u ++ t) = P f 1 u + P f 1 t := by
  simp [Article169.BE09.part, List.sublistsLen_one, add_comm]

private theorem split2 (f : List ℕ → ℤ) (u t : List ℕ) :
    P f 2 (u ++ t) = P f 2 u + P (mix f 1 u) 1 t + P f 2 t := by
  induction u with
  | nil =>
    unfold mix
    simp [Article169.BE09.part, List.map_const', List.sum_replicate]
  | cons a u ih =>
    have m : P (mix f 1 (a::u)) 1 t =
        P (mix f 1 u) 1 t + P (fun x ↦ f (a::x)) 1 t := by
      unfold mix
      simp only [Article169.BE09.part, List.sublistsLen_succ_cons, List.sublistsLen_zero,
        List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        List.cons_append, List.nil_append, add_zero, List.sum_map_add]
    rw [List.cons_append, Article169.BE09.step f 1, ih, split1, Article169.BE09.step f 1, m]
    ring

private theorem split3 (f : List ℕ → ℤ) (u t : List ℕ) :
    P f 3 (u ++ t) = P f 3 u + P (mix f 2 u) 1 t + P (mix f 1 u) 2 t + P f 3 t := by
  induction u with
  | nil =>
    unfold mix
    simp [Article169.BE09.part, List.map_const', List.sum_replicate]
  | cons a u ih =>
    have m (k n : ℕ) : P (mix f (k+1) (a::u)) n t =
        P (mix f (k+1) u) n t + P (mix (fun x ↦ f (a::x)) k u) n t := by
      unfold mix
      simp only [Article169.BE09.part, List.sublistsLen_succ_cons, List.map_append,
        List.sum_append, List.map_map, Function.comp_def, List.cons_append, List.sum_map_add]
    rw [List.cons_append, Article169.BE09.step f 2, ih, split2, Article169.BE09.step f 2,
      m 1 1, m 0 2, show mix (fun x ↦ f (a::x)) 0 u = (fun x ↦ f (a::x)) by
        funext x; simp [mix, Article169.BE09.part, List.sublistsLen_zero]]
    ring

private theorem exact_score (s : List ℕ) (hi : ∀ i ∈ s, i < 16) :
    units s = BE10.graded true s + BE10.extra s + P pair 2 s + P cf 3 s + P cf 4 s := by
  have he : s.filter (· < 16) = s := List.filter_eq_self.mpr fun i h ↦ decide_eq_true (hi i h)
  have hh : (s.filter fun i ↦ 16 ≤ i ∧ i < 24) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro i h e
    exact (hi i h).not_ge (of_decide_eq_true e).1
  rw [units, Article169.BE09.transpose]
  simp only [queries, he, hh, List.flatMap_cons, List.flatMap_nil, List.map_append,
    List.sum_append, List.map_nil, List.sum_nil, List.map_cons, List.sum_cons, add_zero,
    show cf [] = 180000000 by decide +kernel]
  have h0 : (List.map cf (if 0 ∈ s then [[2001]] else [])).sum =
      if 0 ∈ s then -53207547 else 0 := by split <;> decide +kernel
  rw [h0, Article169.BE09.sub_map]
  have ha := Article169.BE09.single_exact s hi
  unfold pair
  simp only [BE10.graded, BE10.extra, Article169.BE09.part, List.map_map,
    Function.comp_def, List.sum_map_add] at ha ⊢
  split_ifs <;> omega

private theorem late (t : List ℕ) (ht : ∀ i ∈ t, 3 ≤ i) :
    0 ≤ ((t.length : ℤ) - 2) * P pen 2 t + P cf 3 t := by
  have tab : ∀ r ∈ rows, r.key.length = 3 → (∀ i ∈ r.key, 3 ≤ i) →
      0 ≤ P pen 2 r.key + Article169.BE09.price r := by decide +kernel
  have h : 0 ≤ P (fun x ↦ P pen 2 x + cf x) 3 t := by
    apply List.sum_nonneg
    intro z hz
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
    obtain ⟨hs,hl⟩ := List.mem_sublistsLen.mp hx
    rcases Article169.BE09.lookup x with he | ⟨r,hr,rfl,he⟩
    · rw [he, add_zero]
      apply List.sum_nonneg
      intro a ha
      obtain ⟨y,_,rfl⟩ := List.mem_map.mp ha
      unfold pen
      split <;> decide
    · rw [he]
      exact tab r hr hl fun i hi ↦ ht i (hs.subset hi)
  have e := Article169.BE09.double pen 2 t
  norm_num only [Nat.cast_ofNat] at e
  rw [← e]
  simp only [Article169.BE09.part, List.sum_map_add] at h
  exact h

-- Allocate the surplus of the prefix across at most cap u later labels.
-- Each share occurs length - 1 times in the sum over unordered pairs.
private theorem tail_bound (u t : List ℕ) (hu : valid u) (hs : t.Pairwise (· ≤ ·))
    (hi : ∀ i ∈ t, 3 ≤ i ∧ i < 16) (hl : (t.length : ℤ) ≤ cap u) :
    0 ≤ base u + P (one u) 1 t + P (two u) 2 t := by
  obtain ⟨hc,hb,h1,h2⟩ := hu
  have hx : 0 ≤ P (share u) 1 t := by
    apply List.sum_nonneg
    intro x h
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp h
    obtain ⟨hm,hn⟩ := List.mem_sublistsLen.mp hy
    match y with
    | [i] =>
      obtain ⟨a,b⟩ := hi i (hm.subset List.mem_cons_self)
      exact h1 i (List.mem_range.mpr b) a
    | [] | _::_::_ => simp at hn
  have hy : 0 ≤ P (fun y ↦ P (share u) 1 y + cap u * (cap u - 1) * two u y) 2 t := by
    apply List.sum_nonneg
    intro x h
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp h
    obtain ⟨hm,hn⟩ := List.mem_sublistsLen.mp hy
    match y with
    | [i,j] =>
      obtain ⟨a,b⟩ := hi i (hm.subset List.mem_cons_self)
      have hj := (hi j (hm.subset (by simp))).2
      have hij := (List.pairwise_cons.mp (hs.sublist hm)).1 j List.mem_cons_self
      have e : P (share u) 1 [i,j] = share u [i] + share u [j] := by
        simp [Article169.BE09.part, add_comm]
      rw [e]
      exact h2 i (List.mem_range.mpr b) a j (List.mem_range.mpr hj) hij
    | [] | [_] | _::_::_::_ => simp at hn
  have hz : 0 ≤ ((t.length : ℤ) - 1) * P (share u) 1 t +
      cap u * (cap u - 1) * P (two u) 2 t := by
    rw [← show P (P (share u) 1) 2 t = ((t.length : ℤ) - 1) * P (share u) 1 t by
      simpa using Article169.BE09.double (share u) 1 t]
    simp only [Article169.BE09.part, List.sum_map_add, List.sum_map_mul_left] at hy
    exact hy
  have hw : 0 ≤ P (share u) 1 t + cap u * P (two u) 2 t := by
    apply nonneg_of_mul_nonneg_right _ (show 0 < cap u - 1 by omega)
    linarith only [hz, mul_le_mul_of_nonneg_right hl hx]
  have he : P (share u) 1 t = t.length * base u + cap u * P (one u) 1 t := by
    unfold share
    simp only [Article169.BE09.part, List.sum_map_add, List.sum_map_mul_left,
      List.map_const', List.sum_replicate, List.length_sublistsLen, Nat.choose_one_right,
      nsmul_eq_mul]
  apply nonneg_of_mul_nonneg_right _ (show 0 < cap u by omega)
  rw [he] at hw
  linarith only [hw,mul_le_mul_of_nonneg_right hl hb]

private theorem combine (u t : List ℕ) (hu : valid u) (hs : t.Pairwise (· ≤ ·))
    (hi : ∀ i ∈ t, 3 ≤ i ∧ i < 16) (hl : (t.length : ℤ) ≤ cap u) :
    gain u.length (u.count 0) ≤ P pair 2 (u ++ t) + P cf 3 (u ++ t) + P cf 4 (u ++ t) := by
  have hq : P cf 4 u ≤ P cf 4 (u ++ t) := by
    apply ((List.sublistsLen_sublist_of_sublist 4 (List.sublist_append_left u t)).map cf).sum_le_sum
    intro z hz
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
    exact Article169.BE09.nonneg (Or.inr (List.length_of_sublistsLen hx))
  have hp : 0 ≤ P pen 2 t := by
    apply List.sum_nonneg
    intro z hz
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hz
    unfold pen
    split <;> decide
  have h := tail_bound u t hu hs hi hl
  have ha : P (one u) 1 t = P (mix pair 1 u) 1 t + P (mix cf 2 u) 1 t := by
    unfold one
    simp only [Article169.BE09.part, List.sum_map_add]
  have hb : P (two u) 2 t = P pair 2 t + P (mix cf 1 u) 2 t - (cap u - 2) * P pen 2 t := by
    unfold two
    simp only [Article169.BE09.part, sub_eq_add_neg, ← neg_mul, List.sum_map_add,
      List.sum_map_mul_left]
  rw [ha,hb,base] at h
  rw [split2, split3]
  linarith only [h,hq,late t (fun i h ↦ (hi i h).1),mul_le_mul_of_nonneg_right hl hp]

private theorem decomp (s : List ℕ) (hs : s.Pairwise (· ≤ ·)) :
    ∃ u t : List ℕ, s = u ++ t ∧ (∀ i ∈ u, i < 3) ∧ (∀ i ∈ t, 3 ≤ i) := by
  induction s with
  | nil => exact ⟨[], [], rfl, by simp, by simp⟩
  | cons i s ih =>
    by_cases h : i < 3
    · obtain ⟨u,t,rfl,a,b⟩ := ih hs.tail
      exact ⟨i::u,t,rfl, List.forall_mem_cons.mpr ⟨h,a⟩,b⟩
    exact ⟨[],i::s,rfl,by simp,List.forall_mem_cons.mpr
      ⟨le_of_not_gt h, fun j hj ↦ (le_of_not_gt h).trans ((List.pairwise_cons.mp hs).1 j hj)⟩⟩

-- Only positive targets require a test. Each certificate checks sorted early prefixes
-- and at most 13 single labels and 91 pairs per prefix, never the whole tail.
private theorem cert2 : check 2 := by decide +kernel
private theorem cert3 : check 3 := by decide +kernel
private theorem cert4 : check 4 := by decide +kernel
private theorem cert5 : check 5 := by decide +kernel
private theorem cert6 : check 6 := by decide +kernel

private theorem hcheck (n : ℕ) (ha : 2 ≤ n) (hb : n ≤ 6) : check n := by
  interval_cases n
  · exact cert2
  · exact cert3
  · exact cert4
  · exact cert5
  · exact cert6

private theorem compare
    (s : List ℕ) (hs : s.Pairwise (· ≤ ·)) (hi : ∀ i ∈ s, i < 16)
    (hl : s.length ≤ 11) (hc : (s.map X08.pr).sum < 1149)
    (hg : 0 < gain (Duo55.hits s) (s.count 0)) :
    BE10.graded true s + BE10.extra s + gain (Duo55.hits s) (s.count 0) ≤ units s := by
  have hcost := Article169.BN16.floor_cost s hi
  obtain ⟨u,t,rfl,hu,ht⟩ := decomp s hs
  have he : Duo55.hits (u ++ t) = u.length := by
    rw [Duo55.hits,List.filter_append, List.filter_eq_self.mpr (fun i h ↦ decide_eq_true (hu i h)),
      List.filter_eq_nil_iff.mpr (fun i h e ↦ (ht i h).not_gt (of_decide_eq_true e)),
      List.append_nil]
  have hz : (u ++ t).count 0 = u.count 0 := by
    have hn : 0 ∉ t := fun h ↦ (by decide : ¬ 3 ≤ 0) (ht 0 h)
    rw [List.count_append, List.count_eq_zero.mpr hn,add_zero]
  rw [List.length_append] at hl
  rw [he,hz] at hg ⊢
  rw [he,hz,List.length_append] at hcost
  have bounds : ∀ i j : Fin 12, j.val ≤ i.val → 0 < gain i.val j.val → 2 ≤ i.val ∧ i.val ≤ 6 := by
    decide +kernel
  have hz' : u.count 0 ≤ u.length := List.count_le_length
  have hn := bounds ⟨u.length,by omega⟩ ⟨u.count 0,by omega⟩ hz' hg
  have hm : u ∈ X01.enum cut u.length 1 0 := by
    apply X01.mem_enum (hs.sublist (List.sublist_append_left u t)) rfl
    · exact fun i h ↦ ⟨Nat.zero_le _,(hu i h).trans (by decide)⟩
    · rw [List.sum_eq_zero (by
        intro z h
        obtain ⟨i,hi',rfl⟩ := List.mem_map.mp h
        exact ite_eq_left (hu i hi'))]
      decide
    · intro i j hij _
      unfold cut
      split_ifs <;> omega
  have hv := hcheck u.length hn.1 hn.2 u hm hg
  have hb : (t.length : ℤ) ≤ cap u := by unfold cap; omega
  have ha := combine u t hv (hs.sublist (List.sublist_append_right u t))
    (fun i h ↦ ⟨ht i h, hi i (List.mem_append_right _ h)⟩) hb
  rw [exact_score _ hi]
  omega

/-- Exact unused score, with the single switching charge already included. -/
def credit (s : List ℕ) := units s - (BE10.graded true s + BE10.extra s)

def refund (N : ℕ) : ℝ :=
  ∑ p ∈ V20.survivors N, (credit (V20.low N (N-p)) : ℝ) / 10^7

theorem dominates (hp : p ∈ V20.survivors N) :
    let s := V20.low N (N-p)
    (BN16.credit s : ℤ) ≤ credit s := by
  dsimp only [credit]
  have h := BN16.point hp
  dsimp only at h
  omega

theorem refund_ge (N : ℕ) : BN16.refund N ≤ refund N := by
  refine sum_le_sum fun p hp ↦ div_le_div_of_nonneg_right ?_ (by norm_num)
  exact_mod_cast dominates hp

/-- The full rebate is an identity, including at negative signed weights. -/
theorem ledger (hn : threshold ≤ N) :
    18 * sift N ordinary - Duo55.singles N - Base58.weighted N -
      5.3207547 * Base58.triples N + 5.3207547 * Third58.refund N + refund N =
      sumAP N (small N ordinary) (Joint.combined N) := by
  have he : (∑ p ∈ V20.survivors N, W N (N-p)) = ∑ p ∈ pool N, W N (N-p) :=
    sum_filter_of_ne fun p _ hp ↦ by_contra fun hr ↦ hp (by simp [W,hr])
  rw [BN03.trans hn,BD04.singles_eq hn,Book52.sift,J11a.rough_eq hn,
    Base58.triples,Third58.refund,refund,Joint.on_pool,← he]
  rw [show 18 * ((V20.survivors N).card : ℝ) = ∑ _ ∈ V20.survivors N, (18:ℝ) by
      rw [sum_const,nsmul_eq_mul,mul_comm],mul_sum,mul_sum,
      ← sum_sub_distrib,← sum_sub_distrib,← sum_sub_distrib,← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun p hp ↦ ?_
  rw [W,ite_eq_left (mem_filter.mp hp).2,V20.units_low,BN01.card hn hp,credit,← BN02.point_eq]
  push_cast
  ring

/-- Both early pairs and zero pairs contribute, subject to their own triple costs. -/
theorem point (hp : p ∈ V20.survivors N) :
    let s := V20.low N (N-p)
    gain (Duo55.hits s) (s.count 0) ≤ credit s := by
  dsimp only
  by_cases hg : 0 < gain (Duo55.hits (V20.low N (N-p))) ((V20.low N (N-p)).count 0)
  · obtain ⟨hu,hr⟩ := mem_filter.mp hp
    obtain ⟨ha,hb⟩ := mem_filter.mp (mem_filter.mp hu).1
    have hm := Nat.sub_lt (hb.pos.trans (mem_range.mp ha)) hb.pos
    have h := compare (V20.low N (N-p)) ((List.pairwise_insertionSort (· ≤ ·) _).sublist
      List.filter_sublist) (fun i hi ↦ of_decide_eq_true (List.mem_filter.mp hi).2)
      (Article169.BN16.length_le hp) (BD16.low_cost hm hr) hg
    apply le_sub_iff_add_le.mpr
    rw [add_comm]
    exact h
  exact (le_of_not_gt hg).trans ((Int.natCast_nonneg _).trans (dominates hp))

theorem moments (hn : threshold ≤ N) :
    9.4572329 * Duo55.moments N +
      7.5238993 * (∑ p ∈ V20.survivors N, ((Anchor57.start N p).card.choose 2 : ℝ)) -
      7.4553785 * (∑ p ∈ V20.survivors N, ((Duo55.hits (V20.low N (N-p))).choose 3 : ℝ)) -
      13.5534728 * Base58.triples N ≤ refund N := by
  rw [Duo55.moments,Base58.triples,refund,mul_sum,mul_sum,mul_sum,mul_sum,
    ← sum_add_distrib,← sum_sub_distrib,← sum_sub_distrib]
  refine sum_le_sum fun p hp ↦ ?_
  rw [BN01.card hn hp]
  have h := Int.cast_le (R := ℝ) |>.mpr (point hp)
  dsimp only [gain] at h
  push_cast at h
  linarith only [h]

theorem refund_lower (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    6.5859993881769 * H N < refund N := by
  linarith only [moments hn,BG08.explicit_lower hn he,BN08.explicit_lower hn he,
    BN17.explicit000 hn he,BN17.explicit_all hn he,Band55.small_error hn hb,P13.hpos (above hn)]

theorem full (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    55.7618313031846 * H N + 5.3207547 * Third58.refund N <
      sumAP N (small N ordinary) (Joint.combined N) := by
  rw [← ledger hn]
  linarith only [Integrated56.root hn he hb,BE15.singles hn he hb,BN05.pair_bound hn he,
    BN17.explicit000 hn he,Band55.small_error hn hb,refund_lower hn he hb,P13.hpos (above hn)]

theorem lower (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    55.7618313031846 * H N < sumAP N (small N ordinary) (Joint.combined N) := by
  have hr : 0 ≤ Third58.refund N := sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  linarith only [full hn he hb,hr]

theorem pooled (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    Joint.Pooled N 2.143587109261 := by
  refine ⟨(small N ordinary).card,?_⟩
  rw [Joint.full_lower]
  unfold R
  linarith only [lower hn he hb,P13.hpos (above hn)]

theorem gap (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    Top.total N + 18 * (OffDiagonal.count N:ℝ) + BG12.credit N + 5.3207547 * Third58.refund N -
      sumAP N (small N ordinary) (Joint.combined N) < 141.7730197158774 * H N := by
  linarith only [full hn he hb,BN12.joint_sharp hn he hb]

theorem count (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N)
    (h : Sharp54.bill N - 5.3207547 * Third58.refund N ≤ 55.76176939654 * H N) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  unfold Sharp54.bill at h
  exact lt_of_lt_of_le (by linarith only [h,full hn he hb,P13.hpos (above hn)])
    (Sharp54.account hn)

open Filter in
theorem eventual : ∀ᶠ N : ℕ in atTop, Even N →
    6.5859993881769 * H N < refund N ∧
    55.7618313031846 * H N + 5.3207547 * Third58.refund N <
      sumAP N (small N ordinary) (Joint.combined N) ∧ Joint.Pooled N 2.143587109261 := by
  filter_upwards [Prefix54.eventual,eventually_ge_atTop threshold] with N hb hn he
  exact ⟨refund_lower hn he hb,full hn he hb,pooled hn he hb⟩

end Article169.BP16
