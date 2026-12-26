import Route58.Base58
import Route58.Third58
import Route58.N05
import Route58.N08
import Route58.N17

/-! Exact additional credit for complements whose low labels are all zero.
Mixed words with exactly two zeroes and at most five early labels supply a uniform gain.
The third-order correction to the switch is already included in the comparison. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 7200000
set_option maxRecDepth 32768
open scoped Classical
namespace Article169.BN16
open Finset Sift Tables Book52
variable {N p : ℕ}

/-- Additional credit in ledger units, indexed by the number of zero labels. -/
def gain (j : ℕ) : ℕ :=
  [0, 0, 169811322, 477735853, 892075480, 1381132090, 1913207570,
    2456603807, 2979622688, 3450566100, 3837735930, 4109434065].getD j 0

def credit (s : List ℕ) : ℕ :=
  if s = List.replicate s.length 0 then gain s.length
  else if s.count 0 = 2 ∧ Duo55.hits s ≤ 5 then 58301887 else 0

def refund (N : ℕ) : ℝ :=
  ∑ p ∈ V20.survivors N, (credit (V20.low N (N-p)) : ℝ) / 10^7

theorem refund_nonneg (N : ℕ) : 0 ≤ refund N :=
  sum_nonneg fun _ _ => by positivity

/-- All possible lengths for rough complements, including the endpoints. -/
private theorem certificate : ∀ n : Fin 12,
    let s := List.replicate n.val (0 : ℕ)
    BE10.graded true s + BE10.extra s + (gain n.val : ℤ) = Pattern.score s := by
  decide +kernel

theorem pure_eq {j : ℕ} (hj : j ≤ 11) :
    let s := List.replicate j (0 : ℕ)
    BE10.graded true s + BE10.extra s + (gain j : ℤ) = units s := by
  simpa only [Pattern.score_eq] using certificate ⟨j,Nat.lt_succ_of_le hj⟩

private theorem length_le (hp : p ∈ V20.survivors N) :
    (V20.low N (N-p)).length ≤ 11 := by
  obtain ⟨hu,hr⟩ := mem_filter.mp hp
  obtain ⟨ha,hb⟩ := mem_filter.mp (mem_filter.mp hu).1
  have hm := Nat.sub_lt (hb.pos.trans (mem_range.mp ha)) hb.pos
  have hN : 4 ≤ N := by
    have := hb.two_le
    have := hr.1
    omega
  unfold V20.low
  refine (List.length_filter_le _ _).trans ?_
  rw [marks,List.length_insertionSort,List.length_map]
  exact (List.dedup_sublist _).length_le.trans (Q05.rough_length hN hm hr)

/-- A second zero has a fixed residual value on short words. -/
private theorem pair_floor (l : List (List ℕ)) :
    (l.map (BD18.debitPair false)).sum + 58301887 * (l.count [0,0]:ℤ) ≤
      (l.map (BE10.debitPair true)).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons]
    by_cases h : a = [0,0]
    · subst a
      rw [List.count_cons_self, show BD18.debitPair false [0,0] = 48113209 by rfl,
        show BE10.debitPair true [0,0] = 106415096 by rfl]
      omega
    have hle : BD18.debitPair false a ≤ BE10.debitPair true a := by
      unfold BD18.debitPair
      split <;> first | decide | exact (BE10.debitPair_bounds true _).1
    rw [List.count_cons]
    simp only [beq_iff_eq,h,ite_false,add_zero]
    omega

private theorem floor_cost (s : List ℕ) (hi : ∀ i ∈ s, i < 16) :
    154 * s.length ≤ (s.map X08.pr).sum + 20 * s.count 0 + 34 * Duo55.hits s := by
  unfold Duo55.hits
  induction s with
  | nil => simp
  | cons i s ih =>
    have hj := hi i (by simp)
    specialize ih fun j h => hi j (List.mem_cons_of_mem i h)
    by_cases hz : i = 0
    · subst i
      simp only [List.length_cons,List.map_cons,List.sum_cons,List.count_cons_self,
        List.filter_cons,decide_eq_true (by decide : 0 < 3),ite_true,show X08.pr 0 = 100 by rfl]
      omega
    by_cases he : i < 3
    · have hb : 120 ≤ X08.pr i := X08.pr_mono 1 i (by omega) (by omega)
      simp [he,hz] at *
      omega
    · have hb : 154 ≤ X08.pr i := X08.pr_mono 3 i (by omega) (by omega)
      simp [he,hz] at *
      omega

private def tails := (X01.enum X08.pr 6 949 1).filter (fun t => Duo55.hits t ≤ 3)

/-- First compare the pair tariffs. Only the remaining words require the full signed table. -/
private def valid (t : List ℕ) : Bool :=
  let s := 0 :: 0 :: t
  decide (BE10.graded true s + 58301887 ≤ BD18.graded true s) ||
    decide (BE10.graded true s + BE10.extra s + 58301887 ≤ Pattern.score s)

private theorem eight : tails.all valid = true := by decide +kernel

private theorem two_zero (s : List ℕ) (hs : s.Pairwise (· ≤ ·))
    (hi : ∀ i ∈ s, i < 16) (hb : (s.map X08.pr).sum < 1149)
    (hz : s.count 0 = 2) (he : Duo55.hits s ≤ 5) :
    BE10.graded true s + BE10.extra s + 58301887 ≤ units s := by
  by_cases h : s.length ≤ 7
  · have h₁ := BE09.graded_with_zero false h hi
    have h₂ := pair_floor (s.sublistsLen 2)
    rw [BN01.count,hz,show Nat.choose 2 2 = 1 by decide] at h₂
    unfold BE10.graded BE10.extra
    unfold BD18.graded at h₁
    omega
  have hc := floor_cost s hi
  have hn : s.length = 8 := by omega
  obtain ⟨t,rfl⟩ : ∃ t, s = 0 :: 0 :: t := by
    match s with
    | [] | [_] => simp at hn
    | i :: j :: t =>
      have hi0 := List.count_pos_iff.mp (show 0 < (i::j::t).count 0 by omega)
      have h0 : i = 0 := by
        rcases List.mem_cons.mp hi0 with h|h
        · exact h.symm
        · exact Nat.eq_zero_of_le_zero ((List.pairwise_cons.mp hs).1 _ h)
      subst i
      rw [List.count_cons_self] at hz
      have h1 := List.count_pos_iff.mp (show 0 < (j::t).count 0 by omega)
      have h2 : j = 0 := by
        rcases List.mem_cons.mp h1 with h|h
        · exact h.symm
        · exact Nat.eq_zero_of_le_zero ((List.pairwise_cons.mp hs.tail).1 _ h)
      exact ⟨t,by rw [h2]⟩
  simp only [List.length_cons,List.map_cons,List.sum_cons,List.count_cons_self,
    show X08.pr 0 = 100 by rfl] at hn hb hz
  have ht : t ∈ tails := by
    apply List.mem_filter.mpr
    refine ⟨X01.mem_enum hs.tail.tail (by omega) ?_ (by omega) X08.pr_mono,?_⟩
    · intro i hi'
      have hlt := hi i (by simp [hi'])
      have hne : 0 ∉ t := List.count_eq_zero.mp (by omega)
      have : i ≠ 0 := fun h => hne (h ▸ hi')
      omega
    · unfold Duo55.hits at he ⊢
      simp at he ⊢
      omega
  have hvalid := List.all_eq_true.mp eight t ht
  simp only [valid,Bool.or_eq_true,decide_eq_true_eq] at hvalid
  rcases hvalid with ha | ha
  · have h₁ := BE09.graded_with_zero true (s := 0::0::t) hn.le hi
    unfold BE10.extra
    omega
  · rwa [Pattern.score_eq] at ha

/-- On pure zero words this comparison is an equality, even for negative weights. -/
theorem point (hp : p ∈ V20.survivors N) :
    let s := V20.low N (N-p)
    BE10.graded true s + BE10.extra s + (credit s : ℤ) ≤ units s := by
  dsimp only
  unfold credit
  split
  · rename_i h
    simpa only [← h] using (pure_eq (length_le hp)).le
  · split
    · rename_i h
      obtain ⟨hu,hr⟩ := mem_filter.mp hp
      obtain ⟨ha,hb⟩ := mem_filter.mp (mem_filter.mp hu).1
      have hm := Nat.sub_lt (hb.pos.trans (mem_range.mp ha)) hb.pos
      exact two_zero _ ((List.pairwise_insertionSort (· ≤ ·) _).sublist List.filter_sublist)
        (fun i hi => of_decide_eq_true (List.mem_filter.mp hi).2) (BD16.low_cost hm hr) h.1 h.2
    · simpa using Switch56.point hp

/-- The credit is additional to the triples avoiding the first zero. -/
theorem revised_point (hp : p ∈ V20.survivors N) :
    let s := V20.low N (N-p)
    180000000 - (s.map Duo55.fee).sum - ((s.sublistsLen 2).map Base58.tariff).sum -
      53207547 * ((s.count 0).choose 3 : ℤ) +
      53207547 * ((s.count 0 - 1).choose 3 : ℤ) + (credit s : ℤ) ≤ units s := by
  dsimp only
  rw [BN02.point_eq]
  exact point hp

/-- The comparison is with the actual signed sieve on the whole pool. -/
theorem signed (N : ℕ) :
    (∑ p ∈ V20.survivors N, (((BE10.graded true (V20.low N (N-p)) +
      BE10.extra (V20.low N (N-p)) : ℤ) : ℝ) / 10^7)) + refund N ≤
      sumAP N (small N ordinary) (Joint.combined N) := by
  have he : (∑ p ∈ V20.survivors N, W N (N-p)) = ∑ p ∈ pool N, W N (N-p) :=
    sum_filter_of_ne fun p _ hp => by_contra fun hr => hp (by simp [W,hr])
  rw [Joint.on_pool,← he,refund,← sum_add_distrib]
  refine sum_le_sum fun p hp => ?_
  rw [W,ite_eq_left (mem_filter.mp hp).2,V20.units_low,← add_div]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  exact_mod_cast point hp

/-- Both refunds are retained under the revised pair tariff. -/
theorem ledger (hn : threshold ≤ N) :
    18 * sift N ordinary - Duo55.singles N - Base58.weighted N -
      5.3207547 * Base58.triples N + 5.3207547 * Third58.refund N + refund N ≤
      sumAP N (small N ordinary) (Joint.combined N) := by
  refine le_trans (le_of_eq (congrArg (· + refund N) ?_)) (signed N)
  rw [BN03.trans hn,BD04.singles_eq hn,Book52.sift,J11a.rough_eq hn,
    Base58.triples,Third58.refund]
  rw [show 18 * ((V20.survivors N).card : ℝ) = ∑ _ ∈ V20.survivors N, (18:ℝ) by
      rw [sum_const,nsmul_eq_mul,mul_comm],mul_sum,mul_sum,
      ← sum_sub_distrib,← sum_sub_distrib,← sum_sub_distrib,← sum_add_distrib]
  refine sum_congr rfl fun p hp => ?_
  rw [BN01.card hn hp,← BN02.point_eq]
  push_cast
  ring

theorem saving (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    55.474 * H N - Base58.weighted N + 5.3207547 * Third58.refund N + refund N <
      sumAP N (small N ordinary) (Joint.combined N) := by
  refine lt_of_lt_of_le ?_ (ledger hn)
  linarith only [Integrated56.root hn he hb,BE15.singles hn he hb,
    Third58.third hn he hb,P13.hpos (above hn)]

/-- The extra credit is at least the short-word saving whenever there are
two zeroes and at most five factors in the first three bands. -/
theorem credit_two {s : List ℕ} (hz : s.count 0 = 2) (he : Duo55.hits s ≤ 5) :
    58301887 ≤ credit s := by
  unfold credit
  split
  · rename_i h
    have hl : s.length = 2 := by
      have hc := congrArg (fun t : List ℕ => t.count 0) h
      simpa [hz] using hc.symm
    rw [hl]
    decide +kernel
  · exact le_of_eq (ite_eq_left (show s.count 0 = 2 ∧ Duo55.hits s ≤ 5 from ⟨hz,he⟩)).symm

private theorem moment_point {s : List ℕ} (hl : s.length ≤ 11) :
    5.8301887 * (((s.count 0).choose 2 : ℝ) -
      3 * ((s.count 0).choose 3 : ℝ) - ((Duo55.hits s).choose 3 : ℝ) / 20) ≤
      (credit s : ℝ) / 10^7 := by
  have ht : ∀ z e : Fin 12, ¬ (z.val = 2 ∧ e.val ≤ 5) →
      20 * z.val.choose 2 ≤ 60 * z.val.choose 3 + e.val.choose 3 := by decide +kernel
  by_cases h : s.count 0 = 2 ∧ Duo55.hits s ≤ 5
  · have hc : (58301887:ℝ) ≤ credit s := by exact_mod_cast credit_two h.1 h.2
    rw [h.1,show Nat.choose 2 2 = 1 by decide,show Nat.choose 2 3 = 0 by decide]
    push_cast
    linarith only [hc,Nat.cast_nonneg (α:=ℝ) ((Duo55.hits s).choose 3)]
  have hz : s.count 0 < 12 := Nat.lt_succ_of_le (List.count_le_length.trans hl)
  have he : Duo55.hits s < 12 := Nat.lt_succ_of_le ((List.length_filter_le _ _).trans hl)
  have hnat : 20 * (s.count 0).choose 2 ≤ 60 * (s.count 0).choose 3 + (Duo55.hits s).choose 3 :=
    ht ⟨_,hz⟩ ⟨_,he⟩ h
  have hr : 20 * ((s.count 0).choose 2 : ℝ) ≤
      60 * ((s.count 0).choose 3 : ℝ) + ((Duo55.hits s).choose 3 : ℝ) := by exact_mod_cast hnat
  linarith only [hr,Nat.cast_nonneg (α:=ℝ) (credit s)]

/-- The pair lower bound and the two triple upper bounds force positive credit. -/
theorem refund_lower (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    0.776643828608 * H N < refund N := by
  have h : 5.8301887 * ((∑ p ∈ V20.survivors N, ((Anchor57.start N p).card.choose 2 : ℝ)) -
      3 * Base58.triples N -
      (∑ p ∈ V20.survivors N, ((Duo55.hits (V20.low N (N-p))).choose 3 : ℝ)) / 20) ≤
      refund N := by
    rw [Base58.triples,mul_sum,Finset.sum_div,← sum_sub_distrib,← sum_sub_distrib,mul_sum]
    refine sum_le_sum fun p hp => ?_
    rw [BN01.card hn hp]
    exact moment_point (length_le hp)
  linarith only [h,BN08.lower_strong hn he hb,BN17.bound000 hn he hb,
    BN17.bound hn he hb,P13.hpos (above hn)]

/-- Keep the full additional credit as well as the third-order switch refund. -/
theorem full (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    49.15116960964 * H N + 5.3207547 * Third58.refund N + refund N <
      sumAP N (small N ordinary) (Joint.combined N) := by
  linarith only [ledger hn,Integrated56.root hn he hb,BE15.singles hn he hb,
    BN17.explicit000 hn he,BN05.pair_bound hn he,Band55.small_error hn hb,P13.hpos (above hn)]

theorem lower (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    49.92781343824 * H N + 5.3207547 * Third58.refund N <
      sumAP N (small N ordinary) (Joint.combined N) := by
  linarith only [full hn he hb,refund_lower hn he hb,P13.hpos (above hn)]

theorem pooled (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    Joint.Pooled N 2.467699213 := by
  refine ⟨(small N ordinary).card,?_⟩
  rw [Joint.full_lower]
  have hh : 0 ≤ Third58.refund N := sum_nonneg fun _ _ => Nat.cast_nonneg _
  unfold R
  linarith only [lower hn he hb,hh,P13.hpos (above hn)]

open Filter in
theorem eventual : ∀ᶠ N : ℕ in atTop, Even N →
    49.92781343824 * H N + 5.3207547 * Third58.refund N <
      sumAP N (small N ordinary) (Joint.combined N) ∧ Joint.Pooled N 2.467699213 := by
  filter_upwards [Prefix54.eventual,eventually_ge_atTop threshold] with N hb hn he
  exact ⟨lower hn he hb,pooled hn he hb⟩

end Article169.BN16
