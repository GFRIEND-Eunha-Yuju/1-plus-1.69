import Route60.Pool60

/-! Reprice the 01 channel against both triple charges.  In units of 10^-7
the changes to (01, all triples, 000) are (+5659440, +5659439, -14148598).
The prefix/tail argument below adapts Route60.Q16 to this new target.
Only the prefixes escaping both the zero floor and BQ16.point require tests. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 32768
open scoped Classical
namespace Article169.R64A02
open Finset Sift Tables Book52 Charge55
open private Article169.BE09.coeff Article169.BE09.part Article169.BE09.double
  Article169.BE09.nonneg from Route56.E09
open private Article169.BN16.floor_cost Article169.BN16.length_le from Route58.N16
open private Article169.BP16.pair Article169.BP16.mix Article169.BP16.one Article169.BP16.two
  Article169.BP16.pen Article169.BP16.cap Article169.BP16.cut Article169.BP16.split2
  Article169.BP16.split3 Article169.BP16.late Article169.BP16.exact_score
  Article169.BP16.decomp from Route59.P16
variable {N p : ℕ}

local notation "cf" => Article169.BE09.coeff
local notation "P" => Article169.BE09.part
local notation "pair" => Article169.BP16.pair
local notation "mix" => Article169.BP16.mix
local notation "one" => Article169.BP16.one
local notation "two" => Article169.BP16.two
local notation "pen" => Article169.BP16.pen
local notation "cap" => Article169.BP16.cap

open private Article169.BQ16.hits from Route60.Q16


/-- Pair entries are in order 00, 01, 02, 11, 12, 22. The two costs are
charged on all early triples and on pure zero triples, respectively. -/
def gain (e z x y : ℕ) : ℤ :=
  169811322 * (z.choose 2 : ℤ) + 154539938 * (z : ℤ) * x + 155507861 * (z : ℤ) * y +
  207169813 * (x.choose 2 : ℤ) + 98490564 * (x : ℤ) * y + 94572329 * (y.choose 2 : ℤ) -
  129961327 * (e.choose 3 : ℤ) - 56983482 * (z.choose 3 : ℤ)

private def target (u : List ℕ) := gain u.length (u.count 0) (u.count 1) (u.count 2)

private def base (u : List ℕ) :=
  P pair 2 u + P cf 3 u + P cf 4 u - target u

private def share (u y : List ℕ) := base u + cap u * one u y

private def valid (u : List ℕ) : Prop :=
  2 ≤ cap u ∧ 0 ≤ base u ∧
  (∀ i ∈ List.range 16, 3 ≤ i → 0 ≤ share u [i]) ∧
  ∀ i ∈ List.range 16, 3 ≤ i → ∀ j ∈ List.range 16, i ≤ j →
    0 ≤ share u [i] + share u [j] + cap u * (cap u - 1) * two u [i,j]

private instance (u : List ℕ) : Decidable (valid u) := by unfold valid; infer_instance

private def check (n : ℕ) : Prop :=
  ∀ u ∈ X01.enum Article169.BP16.cut n 1 0,
    max 0 (BQ16.gain u.length (u.count 0) (u.count 1) (u.count 2)) < target u → valid u

private instance (n : ℕ) : Decidable (check n) := by unfold check; infer_instance

-- The allocation of the new surplus follows BP16.tail_bound; the R59
-- functions on one and two tail labels are unchanged.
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
    target u ≤ P pair 2 (u ++ t) + P cf 3 (u ++ t) + P cf 4 (u ++ t) := by
  have hq : P cf 4 u ≤ P cf 4 (u ++ t) := by
    apply ((List.sublistsLen_sublist_of_sublist 4 (List.sublist_append_left u t)).map cf).sum_le_sum
    intro z hz
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
    exact Article169.BE09.nonneg (Or.inr (List.length_of_sublistsLen hx))
  have hp : 0 ≤ P pen 2 t := by
    apply List.sum_nonneg
    intro z hz
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hz
    unfold Article169.BP16.pen
    split <;> decide
  have h := tail_bound u t hu hs hi hl
  have ha : P (one u) 1 t = P (mix pair 1 u) 1 t + P (mix cf 2 u) 1 t := by
    unfold Article169.BP16.one
    simp only [Article169.BE09.part, List.sum_map_add]
  have hb : P (two u) 2 t = P pair 2 t + P (mix cf 1 u) 2 t - (cap u - 2) * P pen 2 t := by
    unfold Article169.BP16.two
    simp only [Article169.BE09.part, sub_eq_add_neg, ← neg_mul, List.sum_map_add,
      List.sum_map_mul_left]
  rw [ha,hb,base] at h
  rw [Article169.BP16.split2, Article169.BP16.split3]
  linarith only [h,hq,Article169.BP16.late t (fun i h ↦ (hi i h).1),mul_le_mul_of_nonneg_right hl hp]


-- No search over the long tail.  The ten exceptional sorted words have
-- multiplicities 2 through 5 and are checked by kernel reduction.
private theorem cert2 : check 2 := by decide +kernel
private theorem cert3 : check 3 := by decide +kernel
private theorem cert4 : check 4 := by decide +kernel
private theorem cert5 : check 5 := by decide +kernel

private theorem hcheck (n : ℕ) (ha : 2 ≤ n) (hb : n ≤ 5) : check n := by
  interval_cases n
  · exact cert2
  · exact cert3
  · exact cert4
  · exact cert5

private theorem short_only : ∀ z x y : Fin 12, z.val + x.val + y.val ≤ 11 →
    max 0 (BQ16.gain (z.val + x.val + y.val) z.val x.val y.val) <
      gain (z.val + x.val + y.val) z.val x.val y.val →
      2 ≤ z.val + x.val + y.val ∧ z.val + x.val + y.val ≤ 5 := by
  decide +kernel

/-- Each survivor pays for the six pair types with multiplicities of distinct positions. -/
theorem point (hp : p ∈ V20.survivors N) :
    let s := V20.low N (N-p)
    gain (Duo55.hits s) (s.count 0) (s.count 1) (s.count 2) ≤ BP16.credit s := by
  have hh := BQ16.point hp
  have h0 := (Int.natCast_nonneg _).trans (BP16.dominates hp)
  have hl := Article169.BN16.length_le hp
  obtain ⟨hu,hr⟩ := mem_filter.mp hp
  obtain ⟨ha,hb⟩ := mem_filter.mp (mem_filter.mp hu).1
  have hm := Nat.sub_lt (hb.pos.trans (mem_range.mp ha)) hb.pos
  have hc := BD16.low_cost hm hr
  have hs : (V20.low N (N-p)).Pairwise (· ≤ ·) :=
    (List.pairwise_insertionSort (· ≤ ·) _).sublist List.filter_sublist
  have hi : ∀ i ∈ V20.low N (N-p), i < 16 :=
    fun i h ↦ of_decide_eq_true (List.mem_filter.mp h).2
  dsimp only at hh ⊢
  generalize V20.low N (N-p) = s at hh h0 hl hc hs hi ⊢
  by_cases hg : gain (Duo55.hits s) (s.count 0) (s.count 1) (s.count 2) ≤
      max 0 (BQ16.gain (Duo55.hits s) (s.count 0) (s.count 1) (s.count 2))
  · exact hg.trans (max_le h0 hh)
  replace hg := lt_of_not_ge hg
  have hcost := Article169.BN16.floor_cost s hi
  obtain ⟨u,t,rfl,hu',ht⟩ := Article169.BP16.decomp s hs
  have he : Duo55.hits (u ++ t) = u.length := by
    rw [Duo55.hits,List.filter_append, List.filter_eq_self.mpr (fun i h ↦ decide_eq_true (hu' i h)),
      List.filter_eq_nil_iff.mpr (fun i h e ↦ (ht i h).not_gt (of_decide_eq_true e)),
      List.append_nil]
  have hz (i : ℕ) (hi' : i < 3) : (u ++ t).count i = u.count i := by
    have hn : i ∉ t := fun h ↦ hi'.not_ge (ht i h)
    rw [List.count_append, List.count_eq_zero.mpr hn,add_zero]
  rw [List.length_append] at hl
  rw [he,hz 0 (by decide),hz 1 (by decide),hz 2 (by decide)] at hg ⊢
  rw [he,hz 0 (by decide),List.length_append] at hcost
  have hl' := Article169.BQ16.hits (u ++ t)
  rw [he,hz 0 (by decide),hz 1 (by decide),hz 2 (by decide)] at hl'
  have hn : 2 ≤ u.length ∧ u.length ≤ 5 := by
    rw [hl'] at hg ⊢
    exact short_only ⟨u.count 0,by omega⟩ ⟨u.count 1,by omega⟩ ⟨u.count 2,by omega⟩
      (by dsimp; omega) hg
  have hm : u ∈ X01.enum Article169.BP16.cut u.length 1 0 := by
    apply X01.mem_enum (hs.sublist (List.sublist_append_left u t)) rfl
    · exact fun i h ↦ ⟨Nat.zero_le _,(hu' i h).trans (by decide)⟩
    · rw [List.sum_eq_zero (by
        intro z h
        obtain ⟨i,hi',rfl⟩ := List.mem_map.mp h
        exact ite_eq_left (hu' i hi'))]
      decide
    · intro i j hij _
      unfold Article169.BP16.cut
      split_ifs <;> omega
  have hv := hcheck u.length hn.1 hn.2 u hm hg
  have hb : (t.length : ℤ) ≤ cap u := by unfold Article169.BP16.cap; omega
  have ha := combine u t hv (hs.sublist (List.sublist_append_right u t))
    (fun i h ↦ ⟨ht i h, hi i (List.mem_append_right _ h)⟩) hb
  rw [BP16.credit,Article169.BP16.exact_score _ hi]
  unfold target at ha
  omega

open BQ16

theorem moments (hn : threshold ≤ N) :
    16.9811322 * (∑ p ∈ V20.survivors N, ((Anchor57.start N p).card.choose 2 : ℝ)) +
      15.4539938 * cross N 0 1 + 15.5507861 * cross N 0 2 +
      20.7169813 * diag N 1 + 9.8490564 * cross N 1 2 + 9.4572329 * diag N 2 -
      12.9961327 * (∑ p ∈ V20.survivors N, ((Duo55.hits (V20.low N (N-p))).choose 3 : ℝ)) -
      5.6983482 * Base58.triples N ≤ BP16.refund N := by
  simp only [BQ16.diag,BQ16.cross,Base58.triples,BP16.refund,mul_sum,← sum_add_distrib,← sum_sub_distrib]
  refine sum_le_sum fun p hp ↦ ?_
  simp only [countAt,BN01.card hn hp, BN01.band_card hp (by decide : 0 < 16),
    BN01.band_card hp (by decide : 1 < 16),
    BN01.band_card hp (by decide : 2 < 16)]
  have h := Int.cast_le (R := ℝ) |>.mpr (R64A02.point hp)
  dsimp only [R64A02.gain] at h
  push_cast at h
  linarith only [h]


/-- Allocate the common price to all pairs, then to both mixed channels.
The four remaining coefficients use the individual lower bounds. -/
theorem grouped (hn : threshold ≤ N) :
    9.4572329 * Duo55.moments N + 7.5238993 *
      (∑ p ∈ V20.survivors N, ((Anchor57.start N p).card.choose 2 : ℝ)) +
      5.9967609 * Base60.mixed N + 0.0967923 * cross N 0 2 +
      11.2597484 * diag N 1 + 0.3918235 * cross N 1 2 -
      12.9961327 * (∑ p ∈ V20.survivors N, ((Duo55.hits (V20.low N (N-p))).choose 3 : ℝ)) -
      5.6983482 * Base58.triples N ≤ BP16.refund N := by
  rw [← BQ07.identity hn,BQ16.mixed_eq,BQ16.sidePairs_eq]
  linarith only [R64A02.moments hn]

theorem rebate (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    11.742827878018 * H N < BP16.refund N := by
  linarith only [R64A02.grouped hn,BQ08.mixed_lower hn he,BP08.explicit_lower hn he,
    BQ13.mixed_eq N,BQ11.explicit_lower hn he,Pool60.second N,BQ11.explicit_two hn he,
    BQ16.pair11 hn he,BQ16.pair12 hn he,BP17.explicit000 hn he,
    BP17.explicit_all hn he,Band55.small_error hn hb,P13.hpos (above hn)]

theorem full (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    60.91901641810 * H N + 5.3207547 * Third58.refund N <
      sumAP N (small N ordinary) (Joint.combined N) := by
  rw [← BP16.ledger hn]
  linarith only [Integrated56.root hn he hb,BE15.singles hn he hb,BN05.pair_bound hn he,
    BP17.explicit000 hn he,Band55.small_error hn hb,rebate hn he hb,P13.hpos (above hn)]

open Filter in
theorem eventual : ∀ᶠ N : ℕ in atTop, Even N →
    11.742827878018 * H N < BP16.refund N ∧
    60.91901641810 * H N + 5.3207547 * Third58.refund N <
      sumAP N (small N ordinary) (Joint.combined N) := by
  filter_upwards [Prefix54.eventual,eventually_ge_atTop threshold] with N hb hn he
  exact ⟨rebate hn he hb,R64A02.full hn he hb⟩

theorem count (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N)
    (h : Sharp54.bill N - 5.3207547 * Third58.refund N ≤ 60.91895451145 * H N) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  unfold Sharp54.bill at h
  exact lt_of_lt_of_le (by linarith only [h,R64A02.full hn he hb,P13.hpos (above hn)])
    (Sharp54.account hn)

#print axioms Article169.R64A02.point
#print axioms Article169.R64A02.grouped
#print axioms Article169.R64A02.rebate
#print axioms Article169.R64A02.eventual
#print axioms Article169.R64A02.count
end Article169.R64A02
