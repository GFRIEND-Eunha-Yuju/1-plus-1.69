import Route60.Base60

/-! Six pair credits with the two third-order costs. We use the R59 prefix expansion
and its old lower bound, testing only prefixes that need a larger credit. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 32768
open scoped Classical
namespace Article169.BQ16
open Finset Sift Tables Book52 Charge55
open private Article169.BE09.coeff Article169.BE09.part Article169.BE09.double
  Article169.BE09.nonneg from Route56.E09
open private Article169.BN16.floor_cost Article169.BN16.length_le from Route58.N16
open private Article169.BP16.pair Article169.BP16.mix Article169.BP16.one Article169.BP16.two
  Article169.BP16.pen Article169.BP16.cap Article169.BP16.cut Article169.BP16.split2
  Article169.BP16.split3 Article169.BP16.late Article169.BP16.exact_score
  Article169.BP16.decomp from Route59.P16
variable {N p i j : ℕ}

local notation "cf" => Article169.BE09.coeff
local notation "P" => Article169.BE09.part
local notation "pair" => Article169.BP16.pair
local notation "mix" => Article169.BP16.mix
local notation "one" => Article169.BP16.one
local notation "two" => Article169.BP16.two
local notation "pen" => Article169.BP16.pen
local notation "cap" => Article169.BP16.cap

/-- Pair entries are in order 00, 01, 02, 11, 12, 22. The two costs are
charged on all early triples and on pure zero triples, respectively. -/
def gain (e z x y : ℕ) : ℤ :=
  169811322 * (z.choose 2 : ℤ) + 148880498 * (z : ℤ) * x + 155507861 * (z : ℤ) * y +
  207169813 * (x.choose 2 : ℤ) + 98490564 * (x : ℤ) * y + 94572329 * (y.choose 2 : ℤ) -
  124301888 * (e.choose 3 : ℤ) - 71132080 * (z.choose 3 : ℤ)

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
    max 0 (BP16.gain u.length (u.count 0)) < target u → valid u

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

private theorem hits (s : List ℕ) :
    Duo55.hits s = s.count 0 + s.count 1 + s.count 2 := by
  unfold Duo55.hits
  induction s with
  | nil => rfl
  | cons a s ih =>
    rcases a with _ | (_ | (_ | a))
    all_goals simp at *
    all_goals omega

-- A test uses at most thirteen late singletons and ninety-one late pairs.
-- The guard skips every prefix already covered by BP16.point or nonnegativity.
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

private theorem short_only : ∀ z x y : Fin 12, z.val + x.val + y.val ≤ 11 →
    max 0 (BP16.gain (z.val + x.val + y.val) z.val) <
      gain (z.val + x.val + y.val) z.val x.val y.val →
      2 ≤ z.val + x.val + y.val ∧ z.val + x.val + y.val ≤ 6 := by
  decide +kernel

/-- Each survivor pays for the six pair types with multiplicities of distinct positions. -/
theorem point (hp : p ∈ V20.survivors N) :
    let s := V20.low N (N-p)
    gain (Duo55.hits s) (s.count 0) (s.count 1) (s.count 2) ≤ BP16.credit s := by
  have hh := BP16.point hp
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
      max 0 (BP16.gain (Duo55.hits s) (s.count 0))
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
  have hl' := hits (u ++ t)
  rw [he,hz 0 (by decide),hz 1 (by decide),hz 2 (by decide)] at hl'
  have hn : 2 ≤ u.length ∧ u.length ≤ 6 := by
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

/-- The pair moments count distinct positions, even for repeated labels. -/
def countAt (N p i : ℕ) := ((J12a.band N i).filter fun q ↦ q ∣ N-p).card
def diag (N i : ℕ) := ∑ p ∈ V20.survivors N, ((countAt N p i).choose 2 : ℝ)
def cross (N i j : ℕ) := ∑ p ∈ V20.survivors N, (countAt N p i : ℝ) * countAt N p j

theorem moments (hn : threshold ≤ N) :
    16.9811322 * (∑ p ∈ V20.survivors N, ((Anchor57.start N p).card.choose 2 : ℝ)) +
      14.8880498 * cross N 0 1 + 15.5507861 * cross N 0 2 +
      20.7169813 * diag N 1 + 9.8490564 * cross N 1 2 + 9.4572329 * diag N 2 -
      12.4301888 * (∑ p ∈ V20.survivors N, ((Duo55.hits (V20.low N (N-p))).choose 3 : ℝ)) -
      7.113208 * Base58.triples N ≤ BP16.refund N := by
  simp only [diag,cross,Base58.triples,BP16.refund,mul_sum,← sum_add_distrib,← sum_sub_distrib]
  refine sum_le_sum fun p hp ↦ ?_
  simp only [countAt,BN01.card hn hp, BN01.band_card hp (by decide : 0 < 16),
    BN01.band_card hp (by decide : 1 < 16),
    BN01.band_card hp (by decide : 2 < 16)]
  have h := Int.cast_le (R := ℝ) |>.mpr (point hp)
  dsimp only [gain] at h
  push_cast at h
  linarith only [h]

open Real GoldbachBelowTwo.Sieve
open private Article169.BG08.constant_lower from Route57.G08
open private Article169.BN08.tangent from Route58.N08
open private Article169.BF15.gap Article169.BF15.gap_bounds Article169.BF15.edge
  Article169.BF15.spanQ Article169.BF15.start Article169.BF15.first Article169.BF15.zero
  Article169.BF15.limit Article169.BF15.moments_bound Article169.BF15.local_nonneg from Route56.F15
attribute [local irreducible] Mertens52.eps
local notation "offset" => Article169.BF15.gap
local notation "spanQ" => Article169.BF15.spanQ
local notation "startQ" => Article169.BF15.start
local notation "boundQ" => Article169.BF15.limit

-- End values are rounded down and include the lower-sieve error allowance.
-- The logarithmic secant between them is integrated with BF15.moments_bound.
private def high (i j : ℕ) : ℚ :=
  ((([[96037117,93765084,91222498,87732288],[93765084,90501111,86917936,82045285],
      [91222498,86917936,82230263,75871307],[87732288,82045285,75871307,67483809]] :
    List (List ℕ)).getD i []).getD j 0 : ℚ) / 10^8

private def slope (i j : ℕ) := (high i j - high (i+1) (j+1)) / (spanQ i + spanQ j)
private def logLB (a : ℚ) :=
  ∑ n ∈ range 10, ((a-2)/a) ^ (2*n+1) / (2*(n:ℚ)+1)

private theorem corners : ∀ i ∈ range 4, ∀ j ∈ range 4, 2 ≤ startQ i j ∧ startQ i j ≤ 4 ∧
    startQ i j * (high i j + 1/10^6) ≤ 3.562144 * (2 * logLB (startQ i j)) := by
  decide +kernel

private def good (r v : ℝ) := 2 ≤ r ∧ r ≤ 4 ∧ r * (v + 1/10^6) ≤ 3.562144 * log (r-1)

private theorem vertex (hi : i < 4) (hj : j < 4) : good (startQ i j) (high i j) := by
  obtain ⟨ha,hb,hc⟩ := corners i (mem_range.mpr hi) j (mem_range.mpr hj)
  have hl : 2 ≤ (startQ i j : ℝ) := by exact_mod_cast ha
  refine ⟨hl,by exact_mod_cast hb,?_⟩
  let a := (startQ i j : ℝ)
  have h : 2 ≤ a := hl
  have hp : 0 < a := by linarith
  have ht := Real.sum_range_le_log_div (div_nonneg (sub_nonneg.mpr h) hp.le)
    ((div_lt_one hp).mpr (by linarith : a - 2 < a)) 10
  rw [show (1 + (a-2)/a)/(1 - (a-2)/a) = a - 1 by
    rw [div_eq_iff (sub_ne_zero.mpr (ne_of_gt ((div_lt_one hp).mpr (by linarith))) : 1 - (a-2)/a ≠ 0)]
    field_simp
    ring] at ht
  have hc' := (Rat.cast_le (K := ℝ)).mpr hc
  unfold logLB at hc'
  push_cast at hc'
  unfold a at ht
  linarith only [ht,hc']

private theorem line {r u l m b : ℝ} (hm : 0 ≤ m) (hu : 0 ≤ u) (hb : u ≤ b)
    (ha : good r l) (hz : good (r - 11.49*b) (l - m*b)) :
    good (r - 11.49*u) (l - m*u) := by
  rcases (hu.trans hb).eq_or_lt with h | h
  · rw [show u = 0 by linarith only [hu,hb,h], mul_zero, mul_zero, sub_zero, sub_zero]
    exact ha
  obtain ⟨hr,hr',ha⟩ := ha
  obtain ⟨hs,_,hz⟩ := hz
  have ht : 2 ≤ r - 11.49*u := by linarith only [hb,hs]
  refine ⟨ht, by linarith only [hu,hr'], ?_⟩
  have hp : 0 < r - 11.49*u - 1 := by linarith
  have hl : (b-u)*log (r-1) + u*log (r-11.49*b-1) ≤ b*log (r-11.49*u-1) := by
    apply le_of_mul_le_mul_left _ hp
    linarith only [mul_le_mul_of_nonneg_left
      (Article169.BN08.tangent hp (by linarith only [hr] : 0 < r-1)) (sub_nonneg.mpr hb),
      mul_le_mul_of_nonneg_left
        (Article169.BN08.tangent hp (by linarith only [hs] : 0 < r-11.49*b-1)) hu]
  apply le_of_mul_le_mul_left _ h
  linarith only [mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hb),
    mul_le_mul_of_nonneg_left hz hu,hl,
    mul_nonneg (mul_nonneg (mul_nonneg hm hu) (sub_nonneg.mpr hb)) h.le]

private theorem slopes : ∀ i ∈ range 3, ∀ j ∈ range 3,
    0 ≤ slope i j ∧ startQ i j - 11.49 * (spanQ i + spanQ j) = startQ (i+1) (j+1) ∧
    high i j - slope i j * (spanQ i + spanQ j) = high (i+1) (j+1) := by decide +kernel

private theorem factor {q : ℕ} (hn : threshold ≤ N) (hi : i < 3) (hj : j < 3)
    (hp : p ∈ J12a.band N i) (hq : q ∈ J12a.band N j) (hne : p ≠ q) :
    (high i j : ℝ) - slope i j * (offset N i p + offset N j q) ≤
      Kernel53.factor false N ordinary (BE07.radius N {p,q}) := by
  obtain ⟨hx,hx'⟩ := Article169.BF15.gap_bounds hn hi hp
  obtain ⟨hy,hy'⟩ := Article169.BF15.gap_bounds hn hj hq
  obtain ⟨hm,hr,hv⟩ := slopes i (mem_range.mpr hi) j (mem_range.mpr hj)
  have hr' := congrArg (Rat.cast : ℚ → ℝ) hr
  have hv' := congrArg (Rat.cast : ℚ → ℝ) hv
  push_cast at hr' hv'
  have hvx := line ((Rat.cast_nonneg (K := ℝ)).mpr hm) (add_nonneg hx hy)
    (add_le_add hx' hy') (vertex (by omega : i < 4) (by omega : j < 4))
    (by rw [hr',hv']; exact vertex (by omega) (by omega))
  obtain ⟨ha,hb,hc⟩ := hvx
  let t := (startQ i j:ℝ) - 11.49 * (offset N i p + offset N j q)
  have ht : 0 < t := lt_of_lt_of_le (by norm_num : (0:ℝ) < 2) ha
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have hp' := (Prime55.facts hn (mem_filter.mp hp).1).1.pos
  have hq' := (Prime55.facts hn (mem_filter.mp hq).1).1.pos
  have hz := (S10.z_gt_one_iff hn).mpr (by norm_num [ordinary] : 0 < ordinary)
  have hs : t ≤ log (Kernel53.level N ordinary (BE07.radius N {p,q})) /
      log (Core53.z N ordinary) := by
    rw [le_div_iff₀ (log_pos hz)]
    have hd : 0 < BE07.radius N {p,q} := by
      rw [BE07.radius,modulus,prod_pair hne,Nat.cast_mul]
      positivity
    refine le_trans ?_ (log_le_log hd (le_max_right _ _))
    rw [BE07.radius,modulus,prod_pair hne,Nat.cast_mul,log_div (by positivity) (by positivity),
      log_mul (by positivity) (by positivity),Core53.z,log_rpow (zero_lt_one.trans hN),
      log_rpow (zero_lt_one.trans hN)]
    unfold t Article169.BF15.start Article169.BF15.gap ordinary
    push_cast
    have hl := log_pos hN
    exact le_of_eq (by field_simp; ring)
  have hh : (high i j:ℝ) - slope i j * (offset N i p + offset N j q) + 1/10^6 ≤
      buchstabf cBuchstab t := by
    rw [buchstabf_eq_on_2_4 _ ha hb, le_div_iff₀ ht, mul_comm]
    exact hc.trans (mul_le_mul_of_nonneg_right Article169.BG08.constant_lower
      (log_nonneg (by linarith only [ha])))
  have h := sub_le_sub (hh.trans (buchstabf_monotoneOn cBuchstab_pos
    (Set.mem_Ioi.mpr ht) (Set.mem_Ioi.mpr (ht.trans_le hs)) hs)) Positive54.eps_small
  rw [add_sub_cancel_right] at h
  exact h

private def penalty (N i j : ℕ) (x : ℕ × ℕ) :=
  (slope i j : ℝ) * (offset N i x.1 + offset N j x.2) * Z13.a x.1 * Z13.a x.2

private def budget (i j : ℕ) :=
  slope i j * (boundQ i * BL09.width j + BL09.width i * boundQ j)

private def delta (N i j : ℕ) (t : Finset ℕ) :=
  ((high i j:ℝ) - Kernel53.factor false N ordinary (BE07.radius N t)) *
    (1 / ((modulus t).totient:ℝ))

private theorem early (hi : i < 3) (hp : p ∈ J12a.band N i) : p ∈ Duo55.early N :=
  mem_filter.mpr ⟨(mem_filter.mp hp).1,(mem_filter.mp hp).2.trans_lt hi⟩

private theorem compare {q : ℕ} (hn : threshold ≤ N) (hi : i < 3) (hj : j < 3)
    (hp : p ∈ J12a.band N i) (hq : q ∈ J12a.band N j) (hnq : p ≠ q) :
    delta N i j {p,q} ≤ penalty N i j (p,q) := by
  have hv : 1 / ((modulus {p,q}).totient : ℝ) = Z13.a p * Z13.a q := by
    have hpr : ∀ r ∈ ({p,q} : Finset ℕ), r.Prime := by
      intro r hr
      simp only [mem_insert, mem_singleton] at hr
      rcases hr with rfl | rfl
      · exact BD05.early_prime N _ (early hi hp)
      · exact BD05.early_prime N _ (early hj hq)
    rw [← Z13.rho_eq hpr, Y05.rho, prod_pair hnq]
  rw [delta,hv,penalty,mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (mul_nonneg (Article169.BF15.local_nonneg (early hi hp))
    (Article169.BF15.local_nonneg (early hj hq)))
  dsimp only
  linarith only [factor hn hi hj hp hq hnq]

private theorem integral (hn : threshold ≤ N) (hi : i < 3) (hj : j < 3) :
    (∑ x ∈ J12a.band N i ×ˢ J12a.band N j, penalty N i j x) ≤ (budget i j : ℝ) := by
  have he : (∑ x ∈ J12a.band N i ×ˢ J12a.band N j, penalty N i j x) =
      (slope i j:ℝ) * (Article169.BF15.first N i * Article169.BF15.zero N j +
        Article169.BF15.zero N i * Article169.BF15.first N j) := by
    unfold Article169.BF15.first Article169.BF15.zero
    rw [sum_product,sum_mul,sum_mul,← sum_add_distrib,mul_sum]
    refine sum_congr rfl fun p _ ↦ ?_
    simp only [mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun q _ ↦ ?_
    unfold penalty
    dsimp only
    ring
  rw [he]
  obtain ⟨hi0,hiu,hi1,hiv⟩ := Article169.BF15.moments_bound hn hi
  obtain ⟨hj0,hju,hj1,hjv⟩ := Article169.BF15.moments_bound hn hj
  unfold budget
  push_cast
  exact mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul hiv hju hj0 (hi1.trans hiv)) (mul_le_mul hiu hjv hj1 (hi0.trans hiu)))
    ((Rat.cast_nonneg (K := ℝ)).mpr (slopes i (mem_range.mpr hi) j (mem_range.mpr hj)).1)

private def acts (N : ℕ) (t : Finset ℕ) :=
  V04.restricted N ordinary (fun _ ↦ 1) (modulus t)

private theorem price (hn : threshold ≤ N) (he : Even N) {S : Finset (Finset ℕ)}
    (hs : S ⊆ Duo55.duo N) {L U B : ℚ}
    (hm : (L:ℝ) ≤ ∑ t ∈ S, 1 / ((modulus t).totient:ℝ))
    (hd : (∑ t ∈ S, delta N i j t) ≤ (U:ℝ))
    (hc : 0 ≤ high i j ∧ 0 ≤ high i j * L - U ∧ B ≤ 12.9023388 * (high i j * L - U)) :
    (B:ℝ) * H N - 3 * totalErr N ≤ ∑ t ∈ S, acts N t := by
  have herr : (∑ t ∈ S, BG08.loss N (BE07.radius N) t) ≤ 3 * totalErr N := by
    rw [show (3 : ℝ) = 1 + 2 by norm_num]
    exact BM17.mixed_abs_sum (D := BE07.radius N) hn (fun _ ht ↦ BD08.fits_some hn (hs ht))
      (fun _ ht ↦ BE07.support hn (hs ht)) false (by norm_num)
      (fun _ _ ↦ BL17.beta_le_two hn he _ _)
  have hf : ((high i j * L - U : ℚ):ℝ) ≤ ∑ t ∈ S,
      Kernel53.factor false N ordinary (BE07.radius N t) * (1 / ((modulus t).totient:ℝ)) := by
    simp only [delta,sub_mul,sum_sub_distrib,← mul_sum] at hd
    push_cast
    linarith only [hd,mul_le_mul_of_nonneg_left hm ((Rat.cast_nonneg (K := ℝ)).mpr hc.1)]
  have hx := mul_le_mul (BG08.base_lower hn he) hf ((Rat.cast_nonneg (K := ℝ)).mpr hc.2.1)
    (mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le)
  have hmain : (B:ℝ) * H N ≤ ∑ t ∈ S,
      Ideal53.price false N (modulus t) ordinary (BE07.radius N t) (T09.X N) := by
    have h := (Rat.cast_le (K := ℝ)).mpr hc.2.2
    rw [Rat.cast_mul,show ((12.9023388:ℚ):ℝ) = 12.9023388 by norm_num] at h
    refine (mul_le_mul_of_nonneg_right h (P13.hpos (above hn)).le).trans ?_
    rw [mul_right_comm]
    refine hx.trans_eq ?_
    rw [mul_sum]
    exact sum_congr rfl fun t _ ↦ by unfold Ideal53.price; ring
  refine (sub_le_sub hmain herr).trans ?_
  rw [← sum_sub_distrib]
  refine sum_le_sum fun t _ ↦ le_trans ?_
    (Test53.tests hn he (by norm_num [ordinary] : 0 < ordinary) (modulus t) (BE07.radius N t)).1
  rw [BG08.loss,sub_le_comm,abs_sub_comm]
  exact le_abs_self _

private def keys (N i j : ℕ) := (J12a.band N i ×ˢ J12a.band N j).image
  fun x ↦ ({x.1,x.2} : Finset ℕ)

private theorem apart {q : ℕ} (hne : i ≠ j) (hp : p ∈ J12a.band N i)
    (hq : q ∈ J12a.band N j) : p ≠ q := by
  rintro rfl
  exact hne ((mem_filter.mp hp).2.symm.trans (mem_filter.mp hq).2)

private theorem inject (hne : i ≠ j) (N : ℕ) :
    Set.InjOn (fun x : ℕ × ℕ ↦ ({x.1,x.2} : Finset ℕ))
      ↑(J12a.band N i ×ˢ J12a.band N j) := by
  rintro ⟨p,q⟩ h ⟨r,s⟩ h' e
  obtain ⟨hp,hq⟩ := mem_product.mp h
  obtain ⟨hr,hs⟩ := mem_product.mp h'
  change ({p,q} : Finset ℕ) = {r,s} at e
  have h1 : p ∈ ({r,s} : Finset ℕ) := e ▸ mem_insert_self _ _
  have h2 : q ∈ ({r,s} : Finset ℕ) := e ▸ mem_insert_of_mem (mem_singleton_self _)
  simp only [mem_insert,mem_singleton] at h1 h2
  exact Prod.ext (h1.resolve_right (apart hne hp hs)) (h2.resolve_left (apart hne hr hq).symm)

private theorem cross_eq (hi : i < 3) (hj : j < 3) (hne : i ≠ j) (N : ℕ) :
    cross N i j = ∑ t ∈ keys N i j, acts N t := by
  rw [keys,sum_image (inject hne N)]
  simp only [acts,← Prime55.count_eq,S14.count,← sum_boole]
  rw [sum_comm (s := J12a.band N i ×ˢ J12a.band N j)]
  refine sum_congr rfl fun p _ ↦ ?_
  unfold countAt
  rw [sum_boole,← Nat.cast_mul,← card_product]
  congr 2
  ext ⟨r,s⟩
  simp only [mem_product,mem_filter]
  by_cases h : r ∈ J12a.band N i ∧ s ∈ J12a.band N j
  · have hpr : ∀ q ∈ ({r,s} : Finset ℕ), q.Prime := by
      simp [BD05.early_prime N r (early hi h.1),BD05.early_prime N s (early hj h.2)]
    rw [modulus,← Q10.forall_dvd_iff_prod_dvd _ _ hpr]
    simp [h.1,h.2]
  · tauto

private theorem off_bound (hn : threshold ≤ N) (he : Even N)
    (hi : i < 3) (hj : j < 3) (hne : i ≠ j) {L B : ℚ}
    (hl : (L:ℝ) ≤ ∑ p ∈ J12a.band N i, ∑ q ∈ J12a.band N j, 1 / ((p*q).totient:ℝ))
    (hc : 0 ≤ high i j ∧ 0 ≤ high i j * L - budget i j ∧
      B ≤ 12.9023388 * (high i j * L - budget i j)) :
    (B:ℝ) * H N - 3 * totalErr N ≤ cross N i j := by
  rw [cross_eq hi hj hne]
  refine price hn he ?_ ?_ ?_ hc
  · intro t ht
    obtain ⟨⟨p,q⟩,hx,rfl⟩ := mem_image.mp ht
    obtain ⟨hp,hq⟩ := mem_product.mp hx
    refine mem_powersetCard.mpr ⟨?_, card_eq_two.mpr ⟨p,q,apart hne hp hq,rfl⟩⟩
    intro r hr
    rcases mem_insert.mp hr with h | h
    · rw [h]; exact early hi hp
    · rw [mem_singleton.mp h]; exact early hj hq
  · rw [keys,sum_image (inject hne N),sum_product]
    refine hl.trans_eq (sum_congr rfl fun p hp ↦ sum_congr rfl fun q hq ↦ ?_)
    dsimp only
    rw [modulus,prod_pair (apart hne hp hq)]
  · rw [keys,sum_image (inject hne N)]
    refine le_trans (sum_le_sum ?_) (integral hn hi hj)
    rintro ⟨p,q⟩ h
    obtain ⟨hp,hq⟩ := mem_product.mp h
    exact compare hn hi hj hp hq (apart hne hp hq)

private theorem diag_eq (N : ℕ) (hi : i < 3) :
    diag N i = ∑ t ∈ (J12a.band N i).powersetCard 2, acts N t := by
  simp only [diag,countAt,acts,← Prime55.count_eq, S14.count, ← sum_boole]
  rw [sum_comm (s := (J12a.band N i).powersetCard 2)]
  refine sum_congr rfl fun p _ ↦ ?_
  rw [sum_boole, ← card_powersetCard]
  have hpr (q : ℕ) (hq : q ∈ J12a.band N i) := BD05.early_prime N q (early hi hq)
  congr 2
  ext t
  rw [mem_filter, mem_powersetCard, mem_powersetCard]
  constructor
  · rintro ⟨hs,hc⟩
    have h : t ⊆ J12a.band N i := hs.trans (filter_subset _ _)
    exact ⟨⟨h,hc⟩,(Q10.forall_dvd_iff_prod_dvd t _ (fun q hq ↦ hpr q (h hq))).mp
      (fun _ hq ↦ (mem_filter.mp (hs hq)).2)⟩
  · rintro ⟨⟨hs,hc⟩,hd⟩
    have h := (Q10.forall_dvd_iff_prod_dvd t _ (fun q hq ↦ hpr q (hs hq))).mpr hd
    exact ⟨fun q hq ↦ mem_filter.mpr ⟨hs hq,h q hq⟩,hc⟩

private theorem ordered (hn : threshold ≤ N) (hi : i < 3) :
    2 * (∑ t ∈ (J12a.band N i).powersetCard 2, delta N i i t) ≤ (budget i i:ℝ) := by
  let S := J12a.band N i ×ˢ J12a.band N i
  let g := fun z : ℕ × ℕ ↦ ({z.1,z.2} : Finset ℕ)
  have hz : ∀ z ∈ S, 0 ≤ penalty N i i z := by
    rintro ⟨p,q⟩ h
    obtain ⟨hp,hq⟩ := mem_product.mp h
    have hl := (Article169.BF15.gap_bounds hn hi hp).1
    have hr := (Article169.BF15.gap_bounds hn hi hq).1
    exact mul_nonneg (mul_nonneg (mul_nonneg
      ((Rat.cast_nonneg (K := ℝ)).mpr (slopes i (mem_range.mpr hi) i (mem_range.mpr hi)).1)
      (add_nonneg hl hr)) (Article169.BF15.local_nonneg (early hi hp)))
      (Article169.BF15.local_nonneg (early hi hq))
  rw [mul_sum]
  refine le_trans (b := ∑ t ∈ (J12a.band N i).powersetCard 2,
    ∑ z ∈ S with g z = t, penalty N i i z) (sum_le_sum ?_) ?_
  · intro t ht
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp ht
    obtain ⟨p,q,hpq,rfl⟩ := card_eq_two.mp hc
    have hp := hs (mem_insert_self _ _)
    have hq := hs (mem_insert_of_mem (mem_singleton_self _))
    have sub : {(p,q),(q,p)} ⊆ S.filter (fun z ↦ g z = {p,q}) := by
      intro z hz'
      rcases mem_insert.mp hz' with rfl | hz'
      · exact mem_filter.mpr ⟨mem_product.mpr ⟨hp,hq⟩,rfl⟩
      · rw [mem_singleton.mp hz']
        exact mem_filter.mpr ⟨mem_product.mpr ⟨hq,hp⟩,pair_comm _ _⟩
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f := penalty N i i) sub
      (fun z h _ ↦ hz z (mem_filter.mp h).1))
    rw [sum_pair (show (p,q) ≠ (q,p) by simp [hpq]), two_mul]
    refine add_le_add (compare hn hi hi hp hq hpq) ?_
    rw [pair_comm p q]
    exact compare hn hi hi hq hp hpq.symm
  · rw [sum_fiberwise_eq_sum_filter]
    exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun z h _ ↦ hz z h)).trans
      (integral hn hi hi)

private theorem same_bound (hn : threshold ≤ N) (he : Even N) (hi : i < 3) {L B : ℚ}
    (hl : (L:ℝ) ≤ Z10.layer (J12a.band N i) 2)
    (hc : 0 ≤ high i i ∧ 0 ≤ high i i * L - budget i i / 2 ∧
      B ≤ 12.9023388 * (high i i * L - budget i i / 2)) :
    (B:ℝ) * H N - 3 * totalErr N ≤ diag N i := by
  rw [diag_eq N hi]
  refine price hn he ?_ hl ?_ hc
  · intro t ht
    obtain ⟨hs,hc'⟩ := mem_powersetCard.mp ht
    exact mem_powersetCard.mpr ⟨fun _ h ↦ early hi (hs h),hc'⟩
  · rw [Rat.cast_div,Rat.cast_ofNat]
    linarith only [ordered hn hi]

theorem pair01 (hn : threshold ≤ N) (he : Even N) :
    0.28327506759 * H N - 3 * totalErr N ≤ cross N 0 1 := by
  have h := off_bound (i := 0) (j := 1) hn he (by decide) (by decide) (by decide)
    (L := 0.0242778175) (B := 0.28327506759)
    (le_trans (by norm_num) (BD11.pair01 hn)) (by decide +kernel)
  rw [show ((0.28327506759:ℚ):ℝ) = 0.28327506759 by norm_num] at h
  exact h

theorem pair02 (hn : threshold ≤ N) (he : Even N) :
    0.24841061356 * H N - 3 * totalErr N ≤ cross N 0 2 := by
  have h := off_bound (i := 0) (j := 2) hn he (by decide) (by decide) (by decide)
    (L := 0.0221930076) (B := 0.24841061356)
    (le_trans (by norm_num) (BD11.pair02 hn)) (by decide +kernel)
  rw [show ((0.24841061356:ℚ):ℝ) = 0.24841061356 by norm_num] at h
  exact h

theorem pair11 (hn : threshold ≤ N) (he : Even N) :
    0.09332563122 * H N - 3 * totalErr N ≤ diag N 1 := by
  have h := same_bound (i := 1) hn he (by decide)
    (L := 0.0083664899) (B := 0.09332563122)
    (le_trans (by norm_num) (BD11.pair11 hn)) (by decide +kernel)
  rw [show ((0.09332563122:ℚ):ℝ) = 0.09332563122 by norm_num] at h
  exact h

theorem pair12 (hn : threshold ≤ N) (he : Even N) :
    0.16086108533 * H N - 3 * totalErr N ≤ cross N 1 2 := by
  have h := off_bound (i := 1) (j := 2) hn he (by decide) (by decide) (by decide)
    (L := 0.0152960681) (B := 0.16086108533)
    (le_trans (by norm_num) (BD11.pair12 hn)) (by decide +kernel)
  rw [show ((0.16086108533:ℚ):ℝ) = 0.16086108533 by norm_num] at h
  exact h

theorem pair22 (hn : threshold ≤ N) (he : Even N) :
    0.06765492539 * H N - 3 * totalErr N ≤ diag N 2 := by
  have h := same_bound (i := 2) hn he (by decide)
    (L := 0.0069912741) (B := 0.06765492539)
    (le_trans (by norm_num) (BD11.pair22 hn)) (by decide +kernel)
  rw [show ((0.06765492539:ℚ):ℝ) = 0.06765492539 by norm_num] at h
  exact h

private theorem side_eq (hp : p ∈ V20.survivors N) :
    Base60.b N p = countAt N p 1 + countAt N p 2 := by
  have h : Base60.a N p = (V20.low N (N-p)).count 0 := BN01.band_card hp (by decide : 0 < 16)
  rw [Base60.b,Base60.h,hits,h,countAt,countAt,BN01.band_card hp (by decide : 1 < 16),
    BN01.band_card hp (by decide : 2 < 16)]
  omega

theorem mixed_eq (N : ℕ) : Base60.mixed N = cross N 0 1 + cross N 0 2 := by
  rw [Base60.mixed,cross,cross,← sum_add_distrib]
  refine sum_congr rfl fun p hp ↦ ?_
  rw [side_eq hp,Nat.cast_add,mul_add]
  rfl

theorem sidePairs_eq (N : ℕ) : Base60.sidePairs N = diag N 1 + cross N 1 2 + diag N 2 := by
  rw [Base60.sidePairs,diag,diag,cross,← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun p hp ↦ ?_
  rw [side_eq hp]
  have h (x y : ℕ) : (x+y).choose 2 = x.choose 2 + x*y + y.choose 2 := by
    induction y with
    | zero => simp
    | succ y ih =>
      rw [← Nat.add_assoc, Nat.choose_succ_succ, Nat.choose_one_right, ih,
        Nat.choose_succ_succ y 1, Nat.choose_one_right, Nat.mul_succ,
        show Nat.succ 1 = 2 from rfl]
      omega
  rw [h]
  push_cast
  rfl

theorem mixed (hn : threshold ≤ N) (he : Even N) :
    0.53168568115 * H N - 6 * totalErr N ≤ Base60.mixed N := by
  rw [mixed_eq]
  linarith only [pair01 hn he,pair02 hn he]

theorem sidePairs (hn : threshold ≤ N) (he : Even N) :
    0.32184164194 * H N - 9 * totalErr N ≤ Base60.sidePairs N := by
  rw [sidePairs_eq]
  linarith only [pair11 hn he,pair12 hn he,pair22 hn he]

/-- Regroup the six coefficients so the two R60 moment bounds can be upgraded separately. -/
theorem grouped (hn : threshold ≤ N) :
    16.9811322 * (∑ p ∈ V20.survivors N, ((Anchor57.start N p).card.choose 2 : ℝ)) +
      14.8880498 * Base60.mixed N + 0.6627363 * cross N 0 2 +
      9.4572329 * Base60.sidePairs N + 11.2597484 * diag N 1 + 0.3918235 * cross N 1 2 -
      12.4301888 * (∑ p ∈ V20.survivors N, ((Duo55.hits (V20.low N (N-p))).choose 3 : ℝ)) -
      7.113208 * Base58.triples N ≤ BP16.refund N := by
  rw [mixed_eq,sidePairs_eq]
  linarith only [moments hn]

theorem refund_lower (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    11.670094266271 * H N < BP16.refund N := by
  linarith only [grouped hn,BP08.explicit_lower hn he,mixed hn he,sidePairs hn he,
    pair02 hn he,pair11 hn he,pair12 hn he,BP17.explicit000 hn he,
    BP17.explicit_all hn he,Band55.small_error hn hb,P13.hpos (above hn)]

theorem full (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    60.846282806373 * H N + 5.3207547 * Third58.refund N <
      sumAP N (small N ordinary) (Joint.combined N) := by
  rw [← BP16.ledger hn]
  linarith only [Integrated56.root hn he hb,BE15.singles hn he hb,BN05.pair_bound hn he,
    BP17.explicit000 hn he,Band55.small_error hn hb,refund_lower hn he hb,
    P13.hpos (above hn)]

theorem lower (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    60.846282806373 * H N < sumAP N (small N ordinary) (Joint.combined N) := by
  have hr : 0 ≤ Third58.refund N := sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  linarith only [full hn he hb,hr]

theorem pooled (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    Joint.Pooled N 1.861117581307 := by
  refine ⟨(small N ordinary).card,?_⟩
  rw [Joint.full_lower]
  unfold R
  linarith only [lower hn he hb,P13.hpos (above hn)]

theorem gap (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    Top.total N + 18 * (OffDiagonal.count N:ℝ) + 5.3207547 * Third58.refund N -
      sumAP N (small N ordinary) (Joint.combined N) < 135.177640193627 * H N := by
  linarith only [full hn he hb,BP12.joint_sharp hn he hb]

theorem count (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N)
    (h : Sharp54.bill N - 5.3207547 * Third58.refund N ≤ 60.846220899728 * H N) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  unfold Sharp54.bill at h
  exact lt_of_lt_of_le (by linarith only [h,full hn he hb,P13.hpos (above hn)])
    (Sharp54.account hn)

open Filter in
theorem eventual : ∀ᶠ N : ℕ in atTop, Even N →
    60.846282806373 * H N + 5.3207547 * Third58.refund N <
      sumAP N (small N ordinary) (Joint.combined N) ∧ Joint.Pooled N 1.861117581307 := by
  filter_upwards [Prefix54.eventual,eventually_ge_atTop threshold] with N hb hn he
  exact ⟨full hn he hb,pooled hn he hb⟩

end Article169.BQ16
