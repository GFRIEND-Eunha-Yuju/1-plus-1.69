import Close78
import A78N17

/-! Subtract a square of a signed linear statistic of late labels *before*
testing singleton and pair inequalities. This charges the adverse mixed
pairs against the diagonals with the same early list, with no independence
hypothesis. Integer ledger units are 10^-7. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 210000000
set_option maxRecDepth 65536
open scoped Classical
namespace Article169.A79N17
open Finset Sift Tables Book52 Charge55
section Comb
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

open Tail74 (hold tailCap reserve reserve_eq)
open private Article169.Tail74.leftPair Article169.Tail74.single Article169.Tail74.tailPair from Tail74Base
open private Article169.BE09.step from Route56.E09
local notation "pair" => Article169.Tail74.leftPair
local notation "mix" => Article169.BP16.mix
local notation "pen" => Article169.BP16.pen
local notation "cap" => Tail74.tailCap

/-- Keep the six early pair coefficients and the four reserved rows.
The seven revised triple prices are charged on the very same survivor. -/
def gain (e z x y : ℕ) : ℤ :=
  169811322 * (z.choose 2 : ℤ) + 158540880 * (z : ℤ) * x + 155507861 * (z : ℤ) * y +
  207169813 * (x.choose 2 : ℤ) + 98490564 * (x : ℤ) * y + 94572329 * (y.choose 2 : ℤ) -
  47094340 * (e.choose 3:ℤ) - 44297121 * (z:ℤ) * ((e-z).choose 2:ℤ) -
  221732637 * (z.choose 3:ℤ) - 35245711 * (z:ℤ) * (x.choose 2:ℤ) -
  113335897 * (x:ℤ) * (z.choose 2:ℤ) - 51283021 * (x.choose 3:ℤ) -
  12301886 * (x:ℤ) * (y.choose 2:ℤ) - 58924511 * (y:ℤ) * (z.choose 2:ℤ) -
  33698116 * (y:ℤ) * (x.choose 2:ℤ)

private def target (u : List ℕ) := gain u.length (u.count 0) (u.count 1) (u.count 2)

private def oldTarget (u : List ℕ) :=
  Tail74.gain u.length (u.count 0) (u.count 1) (u.count 2)

-- Entries are the intercept and six slopes indexed by 3,4,5,6,7 and ≥8.
-- Only these three early lists need an additional square.
private def vec (u : List ℕ) : List ℤ :=
  if u == [0,0,0] then [-217,-59,-33,101,85,36,73]
  else if u == [0,0,0,2] then [139,37,-4,-95,-77,-21,23]
  else if u == [0,0,1,2] then [2,-6,16,0,0,0,0]
  else []

private def shift (u : List ℕ) : ℤ := (vec u).getD 0 0
private def slope (u : List ℕ) (i : ℕ) : ℤ := (vec u).getD (min (i-2) 6) 0
private def bias (a : ℤ) (f : ℕ → ℤ) : List ℕ → ℤ
  | [i] => 1000 * (2 * a * f i + f i * f i)
  | _ => 0
private def interaction (f : ℕ → ℤ) : List ℕ → ℤ
  | [i,j] => 2000 * f i * f j
  | _ => 0
private def s1 (u y : List ℕ) :=
  Article169.Tail74.single u y - bias (shift u) (slope u) y
private def s2 (u y : List ℕ) :=
  Article169.Tail74.tailPair u y - interaction (slope u) y
local notation "one" => s1
local notation "two" => s2

private def base (u : List ℕ) :=
  P pair 2 u + P cf 3 u + P cf 4 u - target u - 1000 * (shift u)^2

private def share (u y : List ℕ) := base u + cap u * one u y

private def valid (u : List ℕ) : Prop :=
  2 ≤ cap u ∧ 0 ≤ base u ∧
  (∀ i ∈ List.range 16, 3 ≤ i → (u.map X08.pr).sum + X08.pr i ≤ 1148 → 0 ≤ share u [i]) ∧
  ∀ i ∈ List.range 16, 3 ≤ i → ∀ j ∈ List.range 16, i ≤ j →
    (u.map X08.pr).sum + (X08.pr i + X08.pr j) ≤ 1148 →
    0 ≤ share u [i] + share u [j] + cap u * (cap u - 1) * two u [i,j]

private instance (u : List ℕ) : Decidable (valid u) := by unfold valid; infer_instance

def check (n : ℕ) : Prop :=
  ∀ u ∈ X01.enum Article169.BP16.cut n 1 0,
    (u.map X08.pr).sum ≤ 1148 → oldTarget u < target u → valid u

instance (n : ℕ) : Decidable (check n) := by unfold check; infer_instance

private theorem cert3 : check 3 := by decide +kernel
private theorem cert4 : check 4 := by decide +kernel
private theorem cert5 : check 5 := by decide +kernel
private theorem cert6 : check 6 := by decide +kernel
private theorem cert7 : check 7 := by decide +kernel
private theorem cert8 : check 8 := by decide +kernel
private theorem cert9 : check 9 := by decide +kernel
private theorem cert10 : check 10 := by decide +kernel
private theorem cert11 : check 11 := by decide +kernel
private theorem cert0 : check 0 := by decide +kernel
private theorem cert1 : check 1 := by decide +kernel
private theorem cert2 : check 2 := by decide +kernel

private theorem hcheck (n : ℕ) (hb : n ≤ 11) : check n := by
  interval_cases n
  · exact cert0
  · exact cert1
  · exact cert2
  · exact cert3
  · exact cert4
  · exact cert5
  · exact cert6
  · exact cert7
  · exact cert8
  · exact cert9
  · exact cert10
  · exact cert11

-- A linearly shifted square expands into one constant, singleton terms,
-- and unordered pair terms. This accounts for repeated labels as well.
private theorem square (a : ℤ) (f : ℕ → ℤ) (t : List ℕ) :
    1000 * a^2 + P (bias a f) 1 t + P (interaction f) 2 t =
    1000 * (a + (t.map f).sum)^2 := by
  induction t with
  | nil => simp [Article169.BE09.part]
  | cons i t ih =>
    have e : P (fun x ↦ interaction f (i :: x)) 1 t = 2000 * f i * (t.map f).sum := by
      simp only [Article169.BE09.part, List.sublistsLen_one, List.map_map, Function.comp_def,
        interaction,List.sum_map_mul_left]
      simp
    rw [Article169.BE09.step (bias a f) 0,Article169.BE09.step (interaction f) 1,e,
      List.map_cons,List.sum_cons]
    have h : P (fun x ↦ bias a f (i :: x)) 0 t = 1000 * (2 * a * f i + f i * f i) := by
      simp [Article169.BE09.part,List.sublistsLen_zero,bias]
    rw [h]
    linarith only [ih]

-- Apply the Tail74 double-counting argument to the corrected tables.
private theorem tail_bound (u t : List ℕ) (hu : valid u) (hs : t.Pairwise (· ≤ ·))
    (hi : ∀ i ∈ t, 3 ≤ i ∧ i < 16) (hl : (t.length : ℤ) ≤ cap u)
    (hw : (u.map X08.pr).sum + (t.map X08.pr).sum ≤ 1148) :
    0 ≤ base u + P (one u) 1 t + P (two u) 2 t := by
  obtain ⟨hc,hb,h1,h2⟩ := hu
  have cost (w : List ℕ) (hm : w.Sublist t) :
      (u.map X08.pr).sum + (w.map X08.pr).sum ≤ 1148 :=
    le_trans (Nat.add_le_add_left ((hm.map X08.pr).sum_le_sum
      (fun _ _ ↦ Nat.zero_le _)) _) hw
  have hx : 0 ≤ P (share u) 1 t := by
    apply List.sum_nonneg
    intro x h
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp h
    obtain ⟨hm,hn⟩ := List.mem_sublistsLen.mp hy
    match y with
    | [i] =>
      obtain ⟨a,b⟩ := hi i (hm.subset List.mem_cons_self)
      apply h1 i (List.mem_range.mpr b) a
      simpa using cost [i] hm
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
      apply h2 i (List.mem_range.mpr b) a j (List.mem_range.mpr hj) hij
      simpa using cost [i,j] hm
    | [] | [_] | _::_::_::_ => simp at hn
  have hz : 0 ≤ ((t.length : ℤ) - 1) * P (share u) 1 t +
      cap u * (cap u - 1) * P (two u) 2 t := by
    rw [← show P (P (share u) 1) 2 t = ((t.length : ℤ) - 1) * P (share u) 1 t by
      simpa using Article169.BE09.double (share u) 1 t]
    simp only [Article169.BE09.part, List.sum_map_add, List.sum_map_mul_left] at hy
    exact hy
  have hw₁ : 0 ≤ P (share u) 1 t + cap u * P (two u) 2 t := by
    apply nonneg_of_mul_nonneg_right _ (show 0 < cap u - 1 by omega)
    linarith only [hz, mul_le_mul_of_nonneg_right hl hx]
  have he : P (share u) 1 t = t.length * base u + cap u * P (one u) 1 t := by
    unfold share
    simp only [Article169.BE09.part, List.sum_map_add, List.sum_map_mul_left,
      List.map_const', List.sum_replicate, List.length_sublistsLen, Nat.choose_one_right,
      nsmul_eq_mul]
  apply nonneg_of_mul_nonneg_right _ (show 0 < cap u by omega)
  rw [he] at hw₁
  linarith only [hw₁,mul_le_mul_of_nonneg_right hl hb]

private theorem combine (u t : List ℕ) (hu : valid u) (hs : t.Pairwise (· ≤ ·))
    (hi : ∀ i ∈ t, 3 ≤ i ∧ i < 16) (hl : (t.length : ℤ) ≤ cap u)
    (hw : (u.map X08.pr).sum + (t.map X08.pr).sum ≤ 1148) :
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
  have h := tail_bound u t hu hs hi hl hw

  have ha : P (Article169.Tail74.single u) 1 t =
      P (mix pair 1 u) 1 t + P (mix cf 2 u) 1 t := by
    unfold Article169.Tail74.single
    simp only [Article169.BE09.part, List.sum_map_add]
  have hb : P (Article169.Tail74.tailPair u) 2 t =
      P pair 2 t + P (mix cf 1 u) 2 t - (cap u - 2) * P pen 2 t := by
    unfold Article169.Tail74.tailPair
    simp only [Article169.BE09.part, sub_eq_add_neg, ← neg_mul, List.sum_map_add,
      List.sum_map_mul_left]
  have sd (f g : List ℕ → ℤ) (k : ℕ) : P (fun y ↦ f y - g y) k t = P f k t - P g k t := by
    unfold Article169.BE09.part
    generalize t.sublistsLen k = xs
    induction xs with
    | nil => simp
    | cons x xs ih =>
      rw [List.map_cons, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons,
        List.sum_cons, ih]
      ring
  unfold s1 s2 at h
  rw [sd,sd,ha,hb,base] at h
  rw [Article169.BP16.split2, Article169.BP16.split3]
  linarith only [h,hq,Article169.BP16.late t (fun i h ↦ (hi i h).1),
    mul_le_mul_of_nonneg_right hl hp,square (shift u) (slope u) t,
    sq_nonneg (shift u + (t.map (slope u)).sum)]

/-- Use the previous pointwise certificate where it dominates.
All other early lists pass the corrected singleton and pair tests. -/
theorem point (hp : p ∈ V20.survivors N) :
    let s := V20.low N (N-p)
    gain (Duo55.hits s) (s.count 0) (s.count 1) (s.count 2) + P hold 2 s ≤ BP16.credit s := by
  have prev := Tail74.point hp
  dsimp only at prev
  have hl := Article169.BN16.length_le hp
  obtain ⟨hu,hr⟩ := mem_filter.mp hp
  obtain ⟨ha,hb⟩ := mem_filter.mp (mem_filter.mp hu).1
  have hm := Nat.sub_lt (hb.pos.trans (mem_range.mp ha)) hb.pos
  have hc := BD16.low_cost hm hr
  have hs : (V20.low N (N-p)).Pairwise (· ≤ ·) :=
    (List.pairwise_insertionSort (· ≤ ·) _).sublist List.filter_sublist
  have hi : ∀ i ∈ V20.low N (N-p), i < 16 :=
    fun i h ↦ of_decide_eq_true (List.mem_filter.mp h).2
  dsimp only
  generalize V20.low N (N-p) = s at hl hc hs hi prev ⊢
  obtain ⟨u,t,rfl,hu',ht⟩ := Article169.BP16.decomp s hs
  have he : Duo55.hits (u ++ t) = u.length := by
    rw [Duo55.hits,List.filter_append, List.filter_eq_self.mpr (fun i h ↦ decide_eq_true (hu' i h)),
      List.filter_eq_nil_iff.mpr (fun i h e ↦ (ht i h).not_gt (of_decide_eq_true e)),
      List.append_nil]
  have hz (i : ℕ) (hi' : i < 3) : (u ++ t).count i = u.count i := by
    have hn : i ∉ t := fun h ↦ hi'.not_ge (ht i h)
    rw [List.count_append, List.count_eq_zero.mpr hn,add_zero]
  rw [List.length_append] at hl
  rw [he,hz 0 (by decide),hz 1 (by decide),hz 2 (by decide)]
  rw [List.map_append,List.sum_append] at hc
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
  by_cases h3 : oldTarget u < target u
  swap
  · rw [he,hz 0 (by decide),hz 1 (by decide),hz 2 (by decide)] at prev
    exact le_trans (add_le_add (le_of_not_gt h3) le_rfl) prev
  have hv := hcheck u.length (by omega) u hm (by omega) h3
  have hb : (t.length : ℤ) ≤ tailCap u := by
    have hw := Article169.BN16.floor_cost t (fun i h ↦ hi i (List.mem_append_right _ h))
    have hzero : t.count 0 = 0 := List.count_eq_zero.mpr (fun h ↦ (by decide : ¬ 3 ≤ 0) (ht 0 h))
    have hnil : Duo55.hits t = 0 := by
      rw [Duo55.hits, List.filter_eq_nil_iff.mpr
        (fun i h e ↦ (ht i h).not_gt (of_decide_eq_true e))]
      rfl
    unfold tailCap
    omega
  have ha := combine u t hv (hs.sublist (List.sublist_append_right u t))
    (fun i h ↦ ⟨ht i h, hi i (List.mem_append_right _ h)⟩) hb (by omega)
  rw [BP16.credit,Article169.BP16.exact_score _ hi]
  have hp : P Article169.Tail74.leftPair 2 (u ++ t) =
      P Article169.BP16.pair 2 (u ++ t) - P hold 2 (u ++ t) := by
    unfold Article169.BE09.part
    generalize (u ++ t).sublistsLen 2 = xs
    induction xs with
    | nil => simp
    | cons x xs ih =>
      rw [List.map_cons,List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,List.sum_cons,
          ih,Article169.Tail74.leftPair]
      ring
  rw [hp] at ha
  unfold target at ha
  omega

open BQ16

open Fine66

/-- Transpose the survivor bound without replacing any prime sum by an average. -/
theorem moments (hn : threshold ≤ N) :
    16.9811322 * (∑ p ∈ V20.survivors N, ((Anchor57.start N p).card.choose 2 : ℝ)) +
      15.8540880 * cross N 0 1 + 15.5507861 * cross N 0 2 +
      20.7169813 * diag N 1 + 9.8490564 * cross N 1 2 + 9.4572329 * diag N 2 -
      4.7094340 * (∑ p ∈ V20.survivors N, ((Duo55.hits (V20.low N (N-p))).choose 3 : ℝ)) -
      4.4297121 * BQ14.sideTriples N - 22.1732637 * Base58.triples N -
      3.5245711 * tri N 0 1 - 11.3335897 * tri N 1 0 -
      5.1283021 * cube N 1 - 1.2301886 * tri N 1 2 -
      5.8924511 * tri N 2 0 - 3.3698116 * tri N 2 1 + reserve N ≤ BP16.refund N := by
  rw [reserve_eq hn]
  simp only [BQ16.diag,BQ16.cross,Base58.triples,tri,cube,BQ14.sideTriples,BP16.refund,mul_sum,← sum_add_distrib,← sum_sub_distrib]
  refine sum_le_sum fun p hp ↦ ?_
  simp only [Base60.b, Base60.h, Base60.a, countAt,BN01.card hn hp, BN01.band_card hp (by decide : 0 < 16),
    BN01.band_card hp (by decide : 1 < 16),
    BN01.band_card hp (by decide : 2 < 16)]
  have h := Int.cast_le (R := ℝ) |>.mpr (point hp)
  dsimp only [gain] at h
  push_cast at h
  linarith only [h]

#print axioms point
#print axioms moments

end Comb

section Prices
variable {N : ℕ}
open private Article169.R70A16.code Article169.R70A16.loss from R70A16
open Filter Real
open A78N17 (price00 plus00 plus_nonneg root_lower)
open private Article169.Next75A17.fee from Next75A17
open private Article169.BE15.by_level Article169.BE15.rate_upper from Route56.E15
open private Article169.Next75A17.base Article169.Next75A17.base_id Article169.Next75A17.full
  Article169.Next75A17.together from Next75A17
open private Article169.A77N17.reserve Article169.A77N17.new01 Article169.A77N17.new02
  Article169.A77N17.new11 Article169.A77N17.new12 Article169.A77N17.new22 from A77N17
open Next75A17 (pairErr tripleErr pureErr cap)
open B76N17 (singleErr)
set_option maxHeartbeats 70000000
open private Article169.Side75A17.side_explicit_local Article169.Side75A17.tri01_local
  Article169.Side75A17.tri10_local Article169.Side75A17.cube1_local Article169.Side75A17.tri12_local
  Article169.Side75A17.tri20_local Article169.Side75A17.tri21_local from Side75A17

section SignedSingle
open BD15 (rate)
private def delta (N q : ℕ) :=
  Kernel53.test true N q ordinary (R70A12.wide N q) (Kernel53.realAP N) -
    Ideal53.price true N q ordinary (R70A12.wide N q) (T09.X N)

/-- Preserve each signed singleton discrepancy at its own tariff. -/
def singleCredit (N : ℕ) :=
  ∑ q ∈ G19.late N, (14.8301887 * |delta N q| - rate (Tables.level N q) * delta N q)

theorem singleCredit_nonneg (N : ℕ) : 0 ≤ singleCredit N := by
  apply sum_nonneg
  intro q _
  exact sub_nonneg.mpr ((mul_le_mul_of_nonneg_left (le_abs_self _) (BD19.rate_nonneg _)).trans
    (mul_le_mul_of_nonneg_right (Article169.BE15.rate_upper _) (abs_nonneg _)))

theorem single_price (hn : threshold ≤ N) (he : Even N) :
    Duo55.singles N + singleCredit N ≤
      13.674564456348 * (T09.X N * Q11.density (small N ordinary)) +
      14.8301887 * singleErr N := by
  have hm := R70A12.main_upper hn he
  refine le_trans ?_ (add_le_add hm le_rfl)
  simp only [Duo55.singles, Band55.count_band]
  change (∑ i ∈ range 16, rate i * ∑ q ∈ J12a.band N i, S14.count N q) + singleCredit N ≤ _
  rw [Article169.BE15.by_level hn (S14.count N)]
  unfold singleCredit singleErr
  rw [mul_sum,← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun q hq ↦ ?_
  have hp : Ideal53.price true N q ordinary (R70A12.wide N q) (T09.X N) =
      scalar N (R70A12.wide N q) / ((q:ℝ)-1) := by
    rw [Ideal53.price, Nat.totient_prime (Prime55.facts hn hq).1,
      Nat.cast_sub (Prime55.facts hn hq).1.one_le,Nat.cast_one,div_mul_eq_mul_div]
    rfl
  rw [Prime55.count_eq]
  unfold delta excess
  rw [hp]
  refine le_trans (add_le_add (mul_le_mul_of_nonneg_left
    (Test53.tests hn he (by norm_num [ordinary] : 0 < ordinary) q (R70A12.wide N q)).2
    (BD19.rate_nonneg (Tables.level N q))) le_rfl) (le_of_eq ?_)
  ring

end SignedSingle

private theorem price_point (k : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    4.4297121 * (if 4 ≤ k ∧ k ≤ 6 then x else 0) +
    3.5245711 * (if k = 6 then x else 0) + 11.3335897 * (if k = 9 then x else 0) +
    5.1283021 * (if k = 3 then x else 0) + 1.2301886 * (if k = 1 then x else 0) +
    5.8924511 * (if k = 8 then x else 0) + 3.3698116 * (if k = 2 then x else 0)
      ≤ 11.3335897 * x := by
  by_cases hk : k ≤ 9
  · interval_cases k <;> norm_num <;> linarith only [hx]
  · simp only [ite_eq_right (by omega : ¬ (4 ≤ k ∧ k ≤ 6)),
      ite_eq_right (by omega : k ≠ 6),ite_eq_right (by omega : k ≠ 9),
      ite_eq_right (by omega : k ≠ 3),ite_eq_right (by omega : k ≠ 1),
      ite_eq_right (by omega : k ≠ 8),ite_eq_right (by omega : k ≠ 2)]
    linarith only [hx]

private theorem local_loss (N : ℕ) :
    4.4297121 * Article169.R70A16.loss N (fun k ↦ 4 ≤ k ∧ k ≤ 6) +
    3.5245711 * Article169.R70A16.loss N (fun k ↦ k = 6) + 11.3335897 * Article169.R70A16.loss N (fun k ↦ k = 9) +
    5.1283021 * Article169.R70A16.loss N (fun k ↦ k = 3) + 1.2301886 * Article169.R70A16.loss N (fun k ↦ k = 1) +
    5.8924511 * Article169.R70A16.loss N (fun k ↦ k = 8) + 3.3698116 * Article169.R70A16.loss N (fun k ↦ k = 2) +
    11.3335897 * pureErr N ≤ 11.3335897 * tripleErr N := by
  simp only [pureErr, Article169.R70A16.loss, tripleErr, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun t _ ↦ ?_
  by_cases hc : Article169.R70A16.code N t = 12
  · rw [hc]
    norm_num
  · rw [ite_eq_right hc, mul_zero, add_zero]
    exact price_point _ _ (abs_nonneg _)

def splitSaving (N : ℕ) :=
  27.4940184 * (Next75A17.cap N - Base58.triples N + pureErr N) +
  16.1604287 * (tripleErr N - pureErr N)

theorem splitSaving_nonneg (hn : threshold ≤ N) (he : Even N) : 0 ≤ splitSaving N := by
  obtain ⟨h,h'⟩ := Next75A17.pure_bounds hn he
  unfold splitSaving
  linarith only [h',(le_max_right _ _).trans h]

/-- Do not spend the maximal pair price at every occupied label. -/
def pairCredit (N : ℕ) := 11.6603773 * pairErr N - (
    11.6603773 * Article169.Next75A17.fee N 0 + 10.8679245 * Article169.Next75A17.fee N 1 + 10.0754717 * Article169.Next75A17.fee N 4 +
    10.0754717 * Article169.Next75A17.fee N 2 + 9.2830189 * Article169.Next75A17.fee N 5 + 8.490566 * Article169.Next75A17.fee N 8 +
    1.8370622 * Article169.Next75A17.fee N 14 + 4.2307288 * Article169.Next75A17.fee N 15 + 5.0943396 * Article169.Next75A17.fee N 16 +
    4.8490566 * Article169.Next75A17.fee N 17)

theorem pairCredit_nonneg (N : ℕ) : 0 ≤ pairCredit N :=
  sub_nonneg.mpr (Article169.Next75A17.together N)

private theorem shared (hn : threshold ≤ N) (he : Even N) :
    10.773594877588378431124400000 * Article169.Next75A17.base N +
      (12.656683214676258474301901056 / 3) * (T09.X N * Q11.density (small N ordinary)) +
      5.3207547 * Third58.refund N + singleCredit N + pairCredit N +
      4.709434 * A78N06.tripleSlack N + 23.3207546 * plus00 N + 18 * R70A12.markedErr N - 14.8301887 * singleErr N +
      27.4940184 * (Next75A17.cap N - Base58.triples N) + 11.3335897 * pureErr N -
      18.00000000000018 * totalErr N - 11.6603773 * pairErr N - 16.0430237 * tripleErr N ≤ Budget64.S N := by
  have h00 : 0.01651472386280223624 * (T09.X N * Q11.density (small N ordinary)) + 2 * plus00 N -
      Article169.Next75A17.fee N 0 ≤ ∑ p ∈ V20.survivors N, ((Anchor57.start N p).card.choose 2 : ℝ) :=
    price00 hn he
  unfold Next75A17.cap Budget64.S pairCredit A78N06.tripleSlack
  rw [← BP16.ledger hn, R64A01.price hn]
  linarith only [moments hn, Article169.A77N17.reserve hn he, h00,
    Article169.A77N17.new01 hn he, Article169.A77N17.new02 hn he,
    Article169.A77N17.new11 hn he, Article169.A77N17.new12 hn he, Article169.A77N17.new22 hn he,
    Article169.Side75A17.side_explicit_local hn he, Article169.Side75A17.tri01_local hn he, Article169.Side75A17.tri10_local hn he,
    Article169.Side75A17.cube1_local hn he, Article169.Side75A17.tri12_local hn he, Article169.Side75A17.tri20_local hn he, Article169.Side75A17.tri21_local hn he,
    root_lower hn he, single_price hn he, Article169.Next75A17.full hn he,
    local_loss N]

/-- The separate charges expose both actual errors and the pure-triple credit. -/
theorem directional (hn : threshold ≤ N) (he : Even N) :
    65.207200516529793855 * (H N + 0.999999999999 * (H N / log N)) +
      5.3207547 * Third58.refund N + singleCredit N + pairCredit N +
      4.709434 * A78N06.tripleSlack N + 23.3207546 * plus00 N + 18 * R70A12.markedErr N - 14.8301887 * singleErr N +
      27.4940184 * (Next75A17.cap N - Base58.triples N) + 11.3335897 * pureErr N -
      18.00000000000018 * totalErr N - 11.6603773 * pairErr N - 16.0430237 * tripleErr N ≤ Budget64.S N := by
  have h := shared hn he
  have hid := Article169.Next75A17.base_id N
  linarith only [h, hid, R71A08.base_tight hn he, P13.hpos (above hn),
    div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)]

theorem sieve_signed (hn : threshold ≤ N) (he : Even N) :
    65.207200516529793855 * (H N + 0.999999999999 * (H N / Real.log N)) +
      5.3207547 * Third58.refund N + singleCredit N + pairCredit N +
      4.709434 * A78N06.tripleSlack N + 23.3207546 * plus00 N + splitSaving N +
      20.5430751 * pairErr N + 17.3732637 * singleErr N +
      32.203452400000322034524 * A77N10.windowErr N -
      18.00000000000018 * totalErr N - 14.203452400000322034524 * R70A12.markedErr N ≤
      Budget64.S N := by
  unfold splitSaving
  linarith only [directional hn he,A77N10.joint_error hn he,A77N10.partition N]

theorem floor_bound (hn : threshold ≤ N) (he : Even N) :
    65.207200516529793855 * H N - 32.203452400000502034524 * totalErr N ≤ Budget64.S N := by
  have hf : 0 ≤ Third58.refund N := sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  have hp : 0 ≤ pairErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  have hs : 0 ≤ singleErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  linarith only [sieve_signed hn he, R70A12.marked_le N, hf,hp,hs, singleCredit_nonneg N, plus_nonneg N,
    pairCredit_nonneg N,A78N06.tripleSlack_nonneg hn he,splitSaving_nonneg hn he,
    A77N10.window_nonneg N,div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)]

theorem sieve_lower (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    65.207200516529793854 * H N < Budget64.S N := by
  linarith only [floor_bound hn he,Band55.small_error hn hb,P13.hpos (above hn)]

theorem eventual : ∀ᶠ N : ℕ in atTop, Even N →
    65.207200516529793854 * H N < Budget64.S N ∧
    Joint.Pooled N 1.618844375186156682 ∧ Budget64.rowFee N ≤ 1.618844375186156682 ∧
    Joint.Pooled N 1.699998 := by
  filter_upwards [Prefix54.eventual,eventually_ge_atTop threshold] with N hb hn he
  have hp := P13.hpos (above hn)
  have hs := sieve_lower hn he hb
  have hj : Joint.Pooled N 1.618844375186156682 := by
    refine ⟨(small N ordinary).card, ?_⟩
    rw [Joint.full_lower]
    unfold Budget64.S at hs
    unfold R
    linarith only [hs,hp]
  exact ⟨hs,hj,(Budget64.exact_rows hn _).mp hj,Sieve77.pooled_of_error hn he
    (by linarith only [hp,Band55.small_error hn hb])⟩

#print axioms directional
#print axioms sieve_signed
#print axioms eventual

def returned (N : ℕ) :=
  pairCredit N + 4.709434 * A78N06.tripleSlack N + splitSaving N +
  5.3207547 * Third58.refund N + singleCredit N + 23.3207546 * A78N17.plus00 N +
    20.5430751 * pairErr N + 17.3732637 * singleErr N +
    32.203452400000322034524 * A77N10.windowErr N

theorem returned_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ returned N := by
  have hf : 0 ≤ Third58.refund N := sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  have hp : 0 ≤ pairErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  have hs : 0 ≤ singleErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  have h := A78N17.plus_nonneg N
  have ht := A77N10.window_nonneg N
  have hc := singleCredit_nonneg N
  have hd := pairCredit_nonneg N
  have he1 := A78N06.tripleSlack_nonneg hn he
  have he2 := splitSaving_nonneg hn he
  unfold returned
  positivity

/-- Explicit at the article threshold, without an effective prefix assumption. -/
theorem pooled_signed (hn : threshold ≤ N) (he : Even N) :
    Joint.Pooled N (1.618844375186156682 +
      (18.00000000000018 * totalErr N + 14.203452400000322034524 * R70A12.markedErr N -
        65.207200516464 * (H N / Real.log N) - returned N) / (18 * H N)) := by
  apply (Budget64.exact_rows hn _).mpr
  have hp := P13.hpos (above hn)
  have hs := sieve_signed hn he
  unfold Budget64.rowFee R returned
  have hl := div_nonneg hp.le (log_natCast_nonneg N)
  generalize H N / log N = L at hl hs ⊢
  field_simp
  linarith only [hs,hp,hl]

theorem pooled (hn : threshold ≤ N) (he : Even N)
    (h : 18.00000000000018 * totalErr N + 14.203452400000322034524 * R70A12.markedErr N ≤
      1.460765246649179739 * H N + 65.207200516464 * (H N / Real.log N) + returned N) :
    Joint.Pooled N 1.699998 := by
  refine ⟨(small N ordinary).card, ?_⟩
  rw [Joint.full_lower]
  have hs := sieve_signed hn he
  unfold Budget64.S at hs
  unfold R
  unfold returned at h
  have hp := P13.hpos (above hn)
  linarith only [hs,h,hp,div_nonneg hp.le (Real.log_natCast_nonneg N)]

theorem pooled_of_error (hn : threshold ≤ N) (he : Even N)
    (h : totalErr N ≤ 0.045360516894429522 * H N) : Joint.Pooled N 1.699998 := by
  refine ⟨(small N ordinary).card, ?_⟩
  rw [Joint.full_lower]
  have hs := floor_bound hn he
  unfold Budget64.S at hs
  unfold R
  linarith only [hs,h,P13.hpos (above hn)]

theorem pooled_of_grid (hn : threshold ≤ N) (he : Even N)
    (h : A78N12.residual N ≤ 0.030870645894429522 * H N) :
    Joint.Pooled N 1.699998 ∧ Budget64.rowFee N ≤ 1.699998 := by
  have hp := pooled_of_error hn he (by linarith only [A78N12.total hn he,h])
  exact ⟨hp,(Budget64.exact_rows hn _).mp hp⟩

#print axioms single_price
#print axioms floor_bound
#print axioms pooled_signed
#print axioms pooled
#print axioms pooled_of_grid

/- After cancelling the overlap of the two sides of the ledger, use the
same certificate against A78N06.bill. The first row of the pair table now
has weight 10.5141733, so its favourable discrepancy is counted twice
at precisely this reduced weight. -/
open A78N06 (common pairSaving tripleSlack upperSaving rankSaving)
open private Article169.A78N06.block_cross Article169.A78N06.fee_nonneg from A78N06
open private Article169.A77N17.new04 Article169.A77N17.new05 Article169.A77N17.new06
  Article169.A77N17.new07 from A77N17

private theorem common_shared (hn : threshold ≤ N) (he : Even N) :
    8.9391567900117044360978 * Article169.Next75A17.base N +
      (12.599895487024940351140202176 / 3) * (T09.X N * Q11.density (small N ordinary)) +
      5.3207547 * Third58.refund N + singleCredit N + 21.0283466 * plus00 N + 18 * R70A12.markedErr N - 14.8301887 * singleErr N +
      27.4940184 * (Next75A17.cap N - Base58.triples N) + 11.3335897 * pureErr N -
      18.00000000000018 * totalErr N - 11.6603773 * pairErr N - 16.0430237 * tripleErr N +
      pairSaving N + 4.709434 * tripleSlack N ≤ Budget64.S N - common N := by
  have h00 : 0.01651472386280223624 * (T09.X N * Q11.density (small N ordinary)) + 2 * plus00 N -
      Article169.Next75A17.fee N 0 ≤ ∑ p ∈ V20.survivors N, ((Anchor57.start N p).card.choose 2 : ℝ) :=
    price00 hn he
  unfold Next75A17.cap Budget64.S pairSaving tripleSlack
  rw [← BP16.ledger hn, R64A01.price hn]
  have hTail := moments hn
  unfold Tail74.reserve at hTail
  unfold common
  rw [← BQ07.identity hn,BQ16.mixed_eq,BQ16.sidePairs_eq,
    ← Article169.A78N06.block_cross (by decide : 4 ∈ Ico 3 12),← Article169.A78N06.block_cross (by decide : 5 ∈ Ico 3 12),
    ← Article169.A78N06.block_cross (by decide : 6 ∈ Ico 3 12),← Article169.A78N06.block_cross (by decide : 7 ∈ Ico 3 12)]
  linarith only [hTail,Article169.A77N17.new04 hn he,Article169.A77N17.new05 hn he,Article169.A77N17.new06 hn he,Article169.A77N17.new07 hn he,h00,
    Article169.A78N06.fee_nonneg N 0,Article169.A78N06.fee_nonneg N 1,Article169.A78N06.fee_nonneg N 2,Article169.A78N06.fee_nonneg N 4,Article169.A78N06.fee_nonneg N 5,
    Article169.A78N06.fee_nonneg N 8,Article169.A78N06.fee_nonneg N 14,Article169.A78N06.fee_nonneg N 15,Article169.A78N06.fee_nonneg N 16,Article169.A78N06.fee_nonneg N 17,
    Article169.A77N17.new01 hn he, Article169.A77N17.new02 hn he,
    Article169.A77N17.new11 hn he, Article169.A77N17.new12 hn he, Article169.A77N17.new22 hn he,
    Article169.Side75A17.side_explicit_local hn he, Article169.Side75A17.tri01_local hn he, Article169.Side75A17.tri10_local hn he,
    Article169.Side75A17.cube1_local hn he, Article169.Side75A17.tri12_local hn he, Article169.Side75A17.tri20_local hn he, Article169.Side75A17.tri21_local hn he,
    root_lower hn he, single_price hn he, Article169.Next75A17.full hn he,
    local_loss N]

/-- The separate charges expose both actual errors and the pure-triple credit. -/
theorem common_directional (hn : threshold ≤ N) (he : Even N) :
    63.128530907122055560 * (H N + 0.999999999999 * (H N / log N)) +
      5.3207547 * Third58.refund N + singleCredit N + 21.0283466 * plus00 N + 18 * R70A12.markedErr N - 14.8301887 * singleErr N +
      27.4940184 * (Next75A17.cap N - Base58.triples N) + 11.3335897 * pureErr N -
      18.00000000000018 * totalErr N - 11.6603773 * pairErr N - 16.0430237 * tripleErr N +
      pairSaving N + 4.709434 * tripleSlack N ≤ Budget64.S N - common N := by
  have h := common_shared hn he
  have hid := Article169.Next75A17.base_id N
  linarith only [h, hid, R71A08.base_tight hn he, P13.hpos (above hn),
    div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)]

theorem common_signed (hn : threshold ≤ N) (he : Even N) :
    63.128530907122055560 * (H N + 0.999999999999 * (H N / Real.log N)) +
      5.3207547 * Third58.refund N + singleCredit N + 21.0283466 * plus00 N + 20.5430751 * pairErr N + 17.3732637 * singleErr N +
      32.203452400000322034524 * A77N10.windowErr N -
      18.00000000000018 * totalErr N - 14.203452400000322034524 * R70A12.markedErr N +
      pairSaving N + 4.709434 * tripleSlack N + splitSaving N ≤
      Budget64.S N - common N := by
  unfold splitSaving
  linarith only [common_directional hn he,A77N10.joint_error hn he,A77N10.partition N]

def bonus (N : ℕ) :=
  63.1285309070589270 * (H N / log N) +
  5.3207547 * Third58.refund N + singleCredit N + 21.0283466 * plus00 N +
  20.5430751 * pairErr N + 17.3732637 * singleErr N +
  19.734225190370322034524 * A77N10.windowErr N +
  14.203452400000322034524 * (totalErr N - R70A12.markedErr N) +
  pairSaving N + splitSaving N + 4.709434 * tripleSlack N + upperSaving N + rankSaving N

theorem bonus_nonneg (hn : threshold ≤ N) (he : Even N) : 0 ≤ bonus N := by
  have hf : 0 ≤ Third58.refund N := sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  have hp : 0 ≤ pairErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  have hs : 0 ≤ singleErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  unfold bonus A78N06.upperSaving
  linarith only [hf,hp,hs,singleCredit_nonneg N,plus_nonneg N,A77N10.window_nonneg N,
    R70A12.marked_le N,A78N06.pairSaving_lower N,splitSaving_nonneg hn he,
    A78N06.tripleSlack_nonneg hn he,A78N06.room_nonneg hn he,A78N06.rankSaving_nonneg N,
    div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)]

theorem marked_local (hn : threshold ≤ N) (he : Even N) :
    20.757930364834015363027 * H N - 32.203452400000502034524 * totalErr N -
      5.051954500000050519545 * A77N10.restErr N -
      Sieve76.marked N + Ledger77.refund N + bonus N < 18 * (Article169.D b170 N:ℝ) := by
  have h := A78N06.bill hn he
  rw [B76N06.low,A76N10.split_low] at h
  have ht := Ledger77.account hn
  unfold Pool76.bill at ht
  unfold bonus Sieve76.marked
  linarith only [common_signed hn he,A77N10.empty_local hn he,ht,h,P13.hpos (above hn),
    div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)]

theorem marked (hn : threshold ≤ N) (he : Even N) :
    20.757930364834015363027 * H N - 37.255406900000552554069 * totalErr N -
      Sieve76.marked N + Ledger77.refund N + bonus N < 18 * (Article169.D b170 N:ℝ) := by
  linarith only [marked_local hn he,A77N10.partition N,A77N10.window_nonneg N,
    R70A12.marked_le N]

theorem marked_eventual : ∀ᶠ N : ℕ in atTop, Even N →
    20.757930364834015363026 * H N - Sieve76.marked N + Ledger77.refund N +
      bonus N < 18 * (Article169.D b170 N:ℝ) := by
  filter_upwards [Prefix54.eventual,eventually_ge_atTop threshold] with N hb hn he
  linarith only [marked hn he,Band55.small_error hn hb,P13.hpos (above hn)]

theorem count_of_marked (hn : threshold ≤ N) (he : Even N)
    (h : Sieve76.marked N + 37.255406900000552554069 * totalErr N ≤
      20.757868458190015363027 * H N + Ledger77.refund N + bonus N) :
    (3439258:ℝ)/10^12 * H N < (Article169.D b170 N:ℝ) := by
  linarith only [h,marked hn he]

#print axioms common_signed
#print axioms bonus_nonneg
#print axioms marked
#print axioms marked_eventual
#print axioms count_of_marked
end Prices

end Article169.A79N17
