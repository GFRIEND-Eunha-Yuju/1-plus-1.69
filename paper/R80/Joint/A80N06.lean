import Close79
import A79N10
import A79N17

/-! Jointly allocate the signed early triples and the upper pair tariffs.
Keep the entire A79N06 reserve and add eleven nonnegative pair charges.
The tail argument uses the shifted squares of A79N17 with new integral
coefficients, on eight early words. The same certificate covers
the deficit of a signed coupon price. Early.count discharges all rows
with an early label, and Early.cut89 also settles levels 8 and 9. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 460000000
open scoped Classical
namespace Article169.A80N06
namespace Reserve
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

private def hit (k : ℤ) (a : List ℕ) (v : List ℕ) := if v = a then k else 0
def extra (v : List ℕ) : ℤ :=
  hit 2030106 [1,4] v +
  hit 11751768 [1,5] v +
  hit 907224 [1,7] v +
  hit 6323865 [2,4] v +
  hit 11751768 [2,5] v +
  hit 9224635 [2,6] v +
  hit 15668417 [2,7] v +
  hit 547375 [3,4] v +
  hit 508478 [3,5] v +
  hit 1710033 [4,5] v +
  hit 2238 [5,5] v
def hold (v : List ℕ) := A79N06.Reserve.hold v + extra v
private def leftPair (v : List ℕ) := Article169.BP16.pair v - hold v
local notation "pair" => leftPair
local notation "mix" => Article169.BP16.mix
private def single (u y : List ℕ) := mix pair 1 u y + mix cf 2 u y
local notation "pen" => Article169.BP16.pen
def tailCap (u : List ℕ) : ℤ := ↑(max 2 ((1148 - (u.map X08.pr).sum) / 154))
local notation "cap" => tailCap
private def tailPair (u y : List ℕ) :=
  pair y + mix cf 1 u y - (cap u - 2) * pen y

open private Article169.BQ16.hits from Route60.Q16

open private Article169.BE09.step from Route56.E09
def gain (e z x y : ℕ) : ℤ :=
  169811322 * (z.choose 2 : ℤ) + 158540880 * (z : ℤ) * x + 155507861 * (z : ℤ) * y +
  207169813 * (x.choose 2 : ℤ) + 98490564 * (x : ℤ) * y + 94572329 * (y.choose 2 : ℤ) -
  47094340 * (e.choose 3:ℤ) - 44887091 * (z:ℤ) * ((e-z).choose 2:ℤ) -
  304738637 * (z.choose 3:ℤ) - 31686664 * (z:ℤ) * (x.choose 2:ℤ) -
  124425897 * (x:ℤ) * (z.choose 2:ℤ) - 51283021 * (x.choose 3:ℤ) -
  12311548 * (x:ℤ) * (y.choose 2:ℤ) - 60358184 * (y:ℤ) * (z.choose 2:ℤ) -
  33693284 * (y:ℤ) * (x.choose 2:ℤ)

open private Article169.A79N10.one from A79N10

/-- A signed price of the single-hit coupon. Its negative part on a
multiple-hit word is supplied by the same pointwise certificate. -/
def quoteRow (e z x y : ℕ) : ℤ :=
  (Article169.A79N10.one z x y : ℤ) -
  (63396226 * (z.choose 2 : ℤ) + 71320755 * (z:ℤ) * x +
   79245283 * (z:ℤ) * y + 79245284 * (x.choose 2:ℤ) +
   59249106 * (x:ℤ) * y + 63411874 * (y.choose 2:ℤ)) +
  38990340 * (e.choose 3:ℤ) + 21107525 * (z:ℤ) * ((e-z).choose 2:ℤ) +
  56103996 * (z.choose 3:ℤ) + 64025939 * (x:ℤ) * (z.choose 2:ℤ) +
  50579735 * (x.choose 3:ℤ) + 71953057 * (y:ℤ) * (z.choose 2:ℤ) +
  4380627 * (y:ℤ) * (x.choose 2:ℤ)

def pad (e z x y : ℕ) : ℤ :=
  max 0 ((if e = 1 then (Article169.A79N10.one z x y:ℤ) else 0) - quoteRow e z x y)

def payment (N : ℕ) : ℝ :=
  ∑ p ∈ V20.survivors N, (pad (Duo55.hits (V20.low N (N-p)))
    ((V20.low N (N-p)).count 0) ((V20.low N (N-p)).count 1)
    ((V20.low N (N-p)).count 2) : ℝ) / 10^7

theorem payment_nonneg (N : ℕ) : 0 ≤ payment N := by
  unfold payment
  refine sum_nonneg fun p _ ↦ div_nonneg ?_ (by norm_num)
  rw [← Int.cast_zero (R := ℝ)]
  exact Int.cast_le.mpr (le_max_left _ _)

private def target (u : List ℕ) :=
  gain u.length (u.count 0) (u.count 1) (u.count 2) + pad u.length (u.count 0) (u.count 1) (u.count 2)

-- Intercept and slopes for tail labels 3,4,5,6,7 and all higher labels.
private def vec (u : List ℕ) : List ℤ :=
  if u == [0, 0, 1] then [363, 0, 0, 0, 0, -242, 0]
  else if u == [0, 0, 2] then [-1472, 0, 0, 0, 511, 751, 0]
  else if u == [2, 2, 2, 2, 2, 2, 2] then [-5486, 2388, 3957, 1719, 0, 0, 0]
  else if u == [1, 2, 2, 2, 2, 2, 2] then [-2155, 1497, 1547, 0, 0, 0, 0]
  else if u == [0, 0, 0] then [-157, -206, -804, 245, 0, 0, 0]
  else if u == [0, 0, 1, 1] then [-30, 589, 10, -739, 0, 0, 0]
  else if u == [0, 0, 2, 2] then [-722, 0, 0, 181, 241, 411, 0]
  else if u == [0, 0, 1, 2] then [-1530, 681, 99, 0, 888, 760, 0]
  else []

private def shift (u : List ℕ) : ℤ := (vec u).getD 0 0
private def slope (u : List ℕ) (i : ℕ) : ℤ := (vec u).getD (min (i-2) 6) 0
private def bias (a : ℤ) (f : ℕ → ℤ) : List ℕ → ℤ
  | [i] => 10 * (2 * a * f i + f i * f i)
  | _ => 0
private def interaction (f : ℕ → ℤ) : List ℕ → ℤ
  | [i,j] => 20 * f i * f j
  | _ => 0
private def s1 (u y : List ℕ) :=
  single u y - bias (shift u) (slope u) y
private def s2 (u y : List ℕ) :=
  tailPair u y - interaction (slope u) y
local notation "one" => s1
local notation "two" => s2

private def base (u : List ℕ) :=
  P pair 2 u + P cf 3 u + P cf 4 u - target u - 10 * (shift u)^2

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
    (u.map X08.pr).sum ≤ 1148 → valid u

instance (n : ℕ) : Decidable (check n) := by unfold check; infer_instance
-- A linearly shifted square expands into one constant, singleton terms,
-- and unordered pair terms. This accounts for repeated labels as well.
private theorem square (a : ℤ) (f : ℕ → ℤ) (t : List ℕ) :
    10 * a^2 + P (bias a f) 1 t + P (interaction f) 2 t =
    10 * (a + (t.map f).sum)^2 := by
  induction t with
  | nil => simp [Article169.BE09.part]
  | cons i t ih =>
    have e : P (fun x ↦ interaction f (i :: x)) 1 t = 20 * f i * (t.map f).sum := by
      simp only [Article169.BE09.part, List.sublistsLen_one, List.map_map, Function.comp_def,
        interaction,List.sum_map_mul_left]
      simp
    rw [Article169.BE09.step (bias a f) 0,Article169.BE09.step (interaction f) 1,e,
      List.map_cons,List.sum_cons]
    have h : P (fun x ↦ bias a f (i :: x)) 0 t = 10 * (2 * a * f i + f i * f i) := by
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

  have ha : P (single u) 1 t =
      P (mix pair 1 u) 1 t + P (mix cf 2 u) 1 t := by
    unfold single
    simp only [Article169.BE09.part, List.sum_map_add]
  have hb : P (tailPair u) 2 t =
      P pair 2 t + P (mix cf 1 u) 2 t - (cap u - 2) * P pen 2 t := by
    unfold tailPair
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

private theorem cert0 : check 0 := by decide +kernel
private theorem cert1 : check 1 := by decide +kernel
private theorem cert2 : check 2 := by decide +kernel
private theorem cert3 : check 3 := by decide +kernel
private theorem cert4 : check 4 := by decide +kernel
private theorem cert5 : check 5 := by decide +kernel
private theorem cert6 : check 6 := by decide +kernel
private theorem cert7 : check 7 := by decide +kernel
private theorem cert8 : check 8 := by decide +kernel
private theorem cert9 : check 9 := by decide +kernel
private theorem cert10 : check 10 := by decide +kernel
private theorem cert11 : check 11 := by decide +kernel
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

/-- The corrected triple minorant retains every R79 pair charge. -/
theorem point (hp : p ∈ V20.survivors N) :
    let s := V20.low N (N-p)
    gain (Duo55.hits s) (s.count 0) (s.count 1) (s.count 2) +
    pad (Duo55.hits s) (s.count 0) (s.count 1) (s.count 2) + P hold 2 s ≤ BP16.credit s := by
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
  generalize V20.low N (N-p) = s at hl hc hs hi ⊢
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
  have hv := hcheck u.length (by omega) u hm (by omega)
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
  have hp : P leftPair 2 (u ++ t) =
      P Article169.BP16.pair 2 (u ++ t) - P hold 2 (u ++ t) := by
    unfold Article169.BE09.part
    generalize (u ++ t).sublistsLen 2 = xs
    induction xs with
    | nil => simp
    | cons x xs ih =>
      rw [List.map_cons,List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,List.sum_cons,
          ih,leftPair]
      ring
  rw [hp] at ha
  unfold target at ha
  omega

/-- Contributions formerly paid as mixed and middle pairs. -/
def mixedPart (N : ℕ) : ℝ :=
  0.2030106 * BQ16.cross N 1 4 +
  1.1751768 * BQ16.cross N 1 5 +
  0.0907224 * BQ16.cross N 1 7 +
  0.6323865 * BQ16.cross N 2 4 +
  1.1751768 * BQ16.cross N 2 5 +
  0.9224635 * BQ16.cross N 2 6 +
  1.5668417 * BQ16.cross N 2 7

def middlePart (N : ℕ) : ℝ :=
  0.0547375 * BQ16.cross N 3 4 +
  0.0508478 * BQ16.cross N 3 5 +
  0.1710033 * BQ16.cross N 4 5 +
  0.0002238 * BQ16.diag N 5

def returned (N : ℕ) := mixedPart N + middlePart N

private theorem sum_hit (k : ℤ) (a : List ℕ) (vs : List (List ℕ)) :
    (vs.map (hit k a)).sum = k * (vs.count a : ℤ) := by
  induction vs with
  | nil => simp
  | cons v vs ih =>
    rw [List.map_cons,List.sum_cons,ih,List.count_cons]
    by_cases h : v = a <;> simp [hit,beq_iff_eq,h]; ring

private theorem extra_eq (N : ℕ) :
    returned N = ∑ p ∈ V20.survivors N,
      (Article169.BE09.part extra 2 (V20.low N (N-p)):ℝ) / 10^7 := by
  unfold returned mixedPart middlePart
  simp only [BQ16.cross,BQ16.diag,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun p hp ↦ ?_
  have hs : (V20.low N (N-p)).Pairwise (· ≤ ·) :=
    (List.pairwise_insertionSort (· ≤ ·) _).sublist List.filter_sublist
  have pc (i j : ℕ) (h : i < j) (hj : j < 16) :
      ((V20.low N (N-p)).sublistsLen 2).count [i,j] =
        BQ16.countAt N p i * BQ16.countAt N p j := by
    rw [← J01a.count_queries_pair_eq_sublistsLen _ (h.trans hj) hj,
      J01a.count_queries_pair _ hs h hj,BQ16.countAt,BQ16.countAt,
      BN01.band_card hp (h.trans hj),BN01.band_card hp hj]
  have dc (i : ℕ) (hi : i < 16) :
      ((V20.low N (N-p)).sublistsLen 2).count [i,i] =
        (BQ16.countAt N p i).choose 2 := by
    rw [← J01a.count_queries_pair_eq_sublistsLen _ hi hi,
      J01a.count_queries_diagonal _ hi,BQ16.countAt,BN01.band_card hp hi]
  unfold Article169.BE09.part extra
  simp only [List.sum_map_add,sum_hit,
    pc 1 4 (by decide) (by decide),
    pc 1 5 (by decide) (by decide),
    pc 1 7 (by decide) (by decide),
    pc 2 4 (by decide) (by decide),
    pc 2 5 (by decide) (by decide),
    pc 2 6 (by decide) (by decide),
    pc 2 7 (by decide) (by decide),
    pc 3 4 (by decide) (by decide),
    pc 3 5 (by decide) (by decide),
    pc 4 5 (by decide) (by decide),
    dc 5 (by decide)]
  push_cast
  ring

open private Article169.A79N06.Reserve.balance from A79N06
private theorem balance (hn : threshold ≤ N) :
    Tail74.reserve N + A79N06.Reserve.returned N + returned N = ∑ p ∈ V20.survivors N,
      (Article169.BE09.part hold 2 (V20.low N (N-p)):ℝ) / 10^7 := by
  rw [Article169.A79N06.Reserve.balance hn,extra_eq,← sum_add_distrib]
  refine sum_congr rfl fun p _ ↦ ?_
  unfold Article169.BE09.part hold
  rw [List.sum_map_add,Int.cast_add,add_div]

open BQ16

open Fine66

theorem moments (hn : threshold ≤ N) :
    16.9811322 * (∑ p ∈ V20.survivors N, ((Anchor57.start N p).card.choose 2 : ℝ)) +
      15.8540880 * cross N 0 1 + 15.5507861 * cross N 0 2 +
      20.7169813 * diag N 1 + 9.8490564 * cross N 1 2 + 9.4572329 * diag N 2 -
      4.7094340 * (∑ p ∈ V20.survivors N, ((Duo55.hits (V20.low N (N-p))).choose 3 : ℝ)) -
      4.4887091 * BQ14.sideTriples N - 30.4738637 * Base58.triples N -
      3.1686664 * tri N 0 1 - 12.4425897 * tri N 1 0 -
      5.1283021 * cube N 1 - 1.2311548 * tri N 1 2 -
      6.0358184 * tri N 2 0 - 3.3693284 * tri N 2 1 + payment N +
      (Tail74.reserve N + A79N06.Reserve.returned N + returned N) ≤ BP16.refund N := by
  rw [balance hn]
  simp only [payment,BQ16.diag,BQ16.cross,Base58.triples,tri,cube,BQ14.sideTriples,BP16.refund,mul_sum,← sum_add_distrib,← sum_sub_distrib]
  refine sum_le_sum fun p hp ↦ ?_
  simp only [Base60.b, Base60.h, Base60.a, countAt,BN01.card hn hp, BN01.band_card hp (by decide : 0 < 16),
    BN01.band_card hp (by decide : 1 < 16),
    BN01.band_card hp (by decide : 2 < 16)]
  have h := Int.cast_le (R := ℝ) |>.mpr (point hp)
  dsimp only [gain] at h
  push_cast at h
  linarith only [h]

end Reserve

open Filter Finset Real Sift Thin Tables Angle Pricing Charge55 GoldbachBelowTwo.Sieve BQ16
open Next75A17 (pairErr tripleErr pureErr cap)
open B76N17 (singleErr)
variable {N i j p q : ℕ} {t : Finset ℕ}
open private Article169.BQ16.keys Article169.BQ16.apart Article169.BQ16.inject
  Article169.BQ16.acts from Route60.Q16
open private Article169.B76N06.pr Article169.B76N06.cross_eq Article169.B76N06.fits
  Article169.B76N06.support Article169.B76N06.hd Article169.B76N06.mixed_eq
  Article169.B76N06.coeff Article169.B76N06.mulFee Article169.B76N06.prices
  Article169.B76N06.fee Article169.B76N06.unitsDue
  Article169.B76N06.point from B76N06
open private Article169.BQ12.counts from Route60.Q12
open private Article169.BQ12.single Article169.BQ12.labels
  Article169.BQ12.incl from Route60.Q12
open R66A20

open private Article169.R66A20.label from R66A20
open private Article169.Side75A17.side_explicit_local Article169.Side75A17.tri01_local
  Article169.Side75A17.tri10_local Article169.Side75A17.cube1_local Article169.Side75A17.tri12_local
  Article169.Side75A17.tri20_local Article169.Side75A17.tri21_local from Side75A17
open private Article169.Next75A17.base Article169.Next75A17.base_id Article169.Next75A17.fee
  Article169.Next75A17.price00 Article169.Next75A17.full
  from Next75A17
open private Article169.A77N17.new04 Article169.A77N17.new05 Article169.A77N17.new06
  Article169.A77N17.new07 Article169.A77N17.new01 Article169.A77N17.new02
  Article169.A77N17.new11 Article169.A77N17.new12 Article169.A77N17.new22
  Article169.A77N17.root_lower from A77N17

open A78N06 (common pairSaving splitSaving oneErr room upperSaving rankSaving saving
  saving_nonneg tripleSlack pairSaving_lower)
open private Article169.A78N06.block_cross Article169.A78N06.fee_nonneg Article169.A78N06.one_nn
  Article169.A78N06.local_pool Article169.A78N06.singleton_cost Article169.A78N06.prefix_le
  Article169.A78N06.log_upper Article169.A78N06.reprice Article169.A78N06.net from A78N06

open private Article169.R70A16.code Article169.R70A16.loss from R70A16
open A79N06 (rowCredit pricedErr)
open private Article169.A79N06.net Article169.A79N06.reprice from A79N06
private theorem price_point (k : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    4.4887091 * (if 4 ≤ k ∧ k ≤ 6 then x else 0) +
    3.1686664 * (if k = 6 then x else 0) + 12.4425897 * (if k = 9 then x else 0) +
    5.1283021 * (if k = 3 then x else 0) + 1.2311548 * (if k = 1 then x else 0) +
    6.0358184 * (if k = 8 then x else 0) + 3.3693284 * (if k = 2 then x else 0)
      ≤ 12.4425897 * x := by
  by_cases hk : k ≤ 9
  · interval_cases k <;> norm_num <;> linarith only [hx]
  · simp only [ite_eq_right (by omega : ¬ (4 ≤ k ∧ k ≤ 6)),
      ite_eq_right (by omega : k ≠ 6),ite_eq_right (by omega : k ≠ 9),
      ite_eq_right (by omega : k ≠ 3),ite_eq_right (by omega : k ≠ 1),
      ite_eq_right (by omega : k ≠ 8),ite_eq_right (by omega : k ≠ 2)]
    linarith only [hx]

private theorem local_loss (N : ℕ) :
    4.4887091 * Article169.R70A16.loss N (fun k ↦ 4 ≤ k ∧ k ≤ 6) +
    3.1686664 * Article169.R70A16.loss N (fun k ↦ k = 6) + 12.4425897 * Article169.R70A16.loss N (fun k ↦ k = 9) +
    5.1283021 * Article169.R70A16.loss N (fun k ↦ k = 3) + 1.2311548 * Article169.R70A16.loss N (fun k ↦ k = 1) +
    6.0358184 * Article169.R70A16.loss N (fun k ↦ k = 8) + 3.3693284 * Article169.R70A16.loss N (fun k ↦ k = 2) +
    12.4425897 * pureErr N ≤ 12.4425897 * tripleErr N := by
  simp only [pureErr, Article169.R70A16.loss, tripleErr, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun t _ ↦ ?_
  by_cases hc : Article169.R70A16.code N t = 12
  · rw [hc]
    norm_num
  · rw [ite_eq_right hc, mul_zero, add_zero]
    exact price_point _ _ (abs_nonneg _)

/-- Return the difference from the maximal early-triple price. -/
def tripleCredit (N : ℕ) := 12.4425897 * tripleErr N - (
    4.4887091 * Article169.R70A16.loss N (fun k ↦ 4 ≤ k ∧ k ≤ 6) +
    3.1686664 * Article169.R70A16.loss N (fun k ↦ k = 6) + 12.4425897 * Article169.R70A16.loss N (fun k ↦ k = 9) +
    5.1283021 * Article169.R70A16.loss N (fun k ↦ k = 3) + 1.2311548 * Article169.R70A16.loss N (fun k ↦ k = 1) +
    6.0358184 * Article169.R70A16.loss N (fun k ↦ k = 8) + 3.3693284 * Article169.R70A16.loss N (fun k ↦ k = 2) +
    12.4425897 * pureErr N)

theorem tripleCredit_nonneg (N : ℕ) : 0 ≤ tripleCredit N :=
  sub_nonneg.mpr (local_loss N)

private theorem shared (hn : threshold ≤ N) (he : Even N) :
    8.9391567900117044360978 * Article169.Next75A17.base N +
      (12.547281915403112943945827176 / 3) * (T09.X N * Q11.density (small N ordinary)) +
      5.3207547 * Third58.refund N + 18 * R70A12.markedErr N - 14.8301887 * singleErr N +
      35.7946184 * (Next75A17.cap N - Base58.triples N) + 12.4425897 * pureErr N -
      18.00000000000018 * totalErr N - 11.6603773 * pairErr N - 17.1520237 * tripleErr N +
      pairSaving N + 4.709434 * tripleSlack N + 21.0283466 * A78N17.plus00 N +
      A79N17.singleCredit N + tripleCredit N + Reserve.payment N ≤
        Budget64.S N - common N - A79N06.Reserve.returned N - Reserve.returned N := by
  have h00 : 0.01651472386280223624 * (T09.X N * Q11.density (small N ordinary)) +
      2 * A78N17.plus00 N - Article169.Next75A17.fee N 0 ≤ ∑ p ∈ V20.survivors N, ((Anchor57.start N p).card.choose 2 : ℝ) :=
    A78N17.price00 hn he
  unfold Next75A17.cap Budget64.S pairSaving tripleSlack tripleCredit
  rw [← BP16.ledger hn, R64A01.price hn]
  have hTail := Reserve.moments hn
  unfold Tail74.reserve at hTail
  unfold A78N06.common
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
    A78N17.root_lower hn he, A79N17.single_price hn he, Article169.Next75A17.full hn he]

/-- The separate charges expose both actual errors and the pure-triple credit. -/
theorem directional (hn : threshold ≤ N) (he : Even N) :
    62.90225152929802553 * (H N + 0.999999999999 * (H N / log N)) +
      5.3207547 * Third58.refund N + 18 * R70A12.markedErr N - 14.8301887 * singleErr N +
      35.7946184 * (Next75A17.cap N - Base58.triples N) + 12.4425897 * pureErr N -
      18.00000000000018 * totalErr N - 11.6603773 * pairErr N - 17.1520237 * tripleErr N +
      pairSaving N + 4.709434 * tripleSlack N + 21.0283466 * A78N17.plus00 N +
      A79N17.singleCredit N + tripleCredit N + Reserve.payment N ≤
        Budget64.S N - common N - A79N06.Reserve.returned N - Reserve.returned N := by
  have h := shared hn he
  have hid := Article169.Next75A17.base_id N
  linarith only [h, hid, R71A08.base_tight hn he, P13.hpos (above hn),
    div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)]
open B76N06

open private Article169.A77N06.boundQ Article169.A77N06.blocks Article169.A77N06.doubles
  Article169.A77N06.triples Article169.A77N06.separate Article169.A77N06.loss_mono
  Article169.A77N06.unique_cell Article169.A77N06.grid Article169.A77N06.fibers
  Article169.A77N06.cross_charge Article169.A77N06.support_dynamic Article169.A77N06.diag_charge
  Article169.A77N06.mid_charge Article169.A77N06.sectionLoss Article169.A77N06.middle_sum from A77N06

private def deduct (i j : ℕ) : ℚ :=
  if i = 1 ∧ j = 4 then 0.2030106 else
  if i = 1 ∧ j = 5 then 1.1751768 else
  if i = 1 ∧ j = 7 then 0.0907224 else
  if i = 2 ∧ j = 4 then 0.6323865 else
  if i = 2 ∧ j = 5 then 1.1751768 else
  if i = 2 ∧ j = 6 then 0.9224635 else
  if i = 2 ∧ j = 7 then 1.5668417 else 0

private def net (i j : ℕ) := Article169.A79N06.net i j - deduct i j

private theorem reprice (N : ℕ) :
    (∑ p ∈ V20.survivors N, (Article169.B76N06.mulFee (word N p):ℝ) / 10^7) +
      1.146204 * Duo55.moments N + 0.3396227 * Base60.sidePairs N - common N -
      A79N06.Reserve.mixedPart N - Reserve.mixedPart N =
        ∑ i ∈ range 3, ∑ j ∈ Ico 3 12, (net i j:ℝ) * cross N i j := by
  have hd : (∑ i ∈ range 3, ∑ j ∈ Ico 3 12, (deduct i j:ℝ) * cross N i j) =
      Reserve.mixedPart N := by
    rw [show range 3 = ({0,1,2} : Finset ℕ) by decide,
      show Ico 3 12 = ({3,4,5,6,7,8,9,10,11} : Finset ℕ) by decide]
    norm_num [sum_insert,deduct,Reserve.mixedPart]
    ring
  simp only [net,Rat.cast_sub,sub_mul,sum_sub_distrib]
  rw [hd, Article169.A79N06.reprice]

/-- Use the actual residual coefficient even on the unpriced and zero cells. -/
def mixedError (N : ℕ) :=
  ∑ i ∈ range 3, ∑ j ∈ Ico 3 12, (net i j:ℝ) * A77N06.loss N (Article169.BQ16.keys N i j)

private theorem limits :
    ∀ i ∈ range 3, ∀ j ∈ Ico 3 12, 0 ≤ net i j ∧ net i j ≤ 2.6436559 := by decide +kernel

private theorem mixed_le (N : ℕ) :
    mixedError N ≤ 2.6436559 * A77N06.loss N (Article169.A77N06.doubles N) := by
  have h2 : Article169.A77N06.loss N (Article169.A77N06.blocks N) ≤ Article169.A77N06.loss N (Article169.A77N06.doubles N) := Article169.A77N06.loss_mono subset_union_left
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h2 (by norm_num))
  unfold mixedError Article169.A77N06.loss Article169.A77N06.blocks
  rw [sum_biUnion (Article169.A77N06.unique_cell N),Article169.A77N06.grid,sum_product]
  simp only [mul_sum]
  refine sum_le_sum fun i hi ↦ sum_le_sum fun j hj ↦ sum_le_sum fun t _ ↦ ?_
  have hc := (Rat.cast_le (K := ℝ)).mpr (limits i hi j hj).2
  push_cast at hc
  exact mul_le_mul_of_nonneg_right hc (abs_nonneg _)

/-- The four additional middle-cell reductions and the mixed error discount. -/
def cellCredit (N : ℕ) :=
  2.6436559 * A77N06.loss N (Article169.A77N06.doubles N) - mixedError N +
  0.0547375 * Article169.A77N06.sectionLoss N 3 4 +
  0.0508478 * Article169.A77N06.sectionLoss N 3 5 +
  0.1710033 * Article169.A77N06.sectionLoss N 4 5 +
  0.0002238 * Article169.A77N06.sectionLoss N 5 5

theorem cellCredit_nonneg (N : ℕ) : 0 ≤ cellCredit N := by
  have hn0 (i j : ℕ) : 0 ≤ Article169.A77N06.sectionLoss N i j := by
    unfold Article169.A77N06.sectionLoss Article169.A77N06.loss
    exact sum_nonneg fun _ _ ↦ abs_nonneg _
  unfold cellCredit
  linarith only [mixed_le N,hn0 3 4,hn0 3 5,hn0 4 5,hn0 5 5]

private theorem mixed (hn : threshold ≤ N) (he : Even N) :
    (∑ i ∈ range 3, ∑ j ∈ Ico 3 12, (net i j:ℝ) * cross N i j) ≤
      1.59854238572595 * H N + mixedError N := by
  have h : (∑ i ∈ range 3, ∑ j ∈ Ico 3 12, net i j * Article169.A77N06.boundQ i j) ≤
      1.59854238572595 := by decide +kernel
  have h1 := (Rat.cast_le (K := ℝ)).mpr h
  push_cast at h1
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_right h1 (P13.hpos (above hn)).le) le_rfl)
  unfold mixedError
  simp only [sum_mul,← sum_add_distrib]
  refine sum_le_sum fun i hi ↦ sum_le_sum fun j hj ↦ ?_
  have hh := mul_le_mul_of_nonneg_left (Article169.A77N06.cross_charge hn he hi hj)
    (show 0 ≤ (net i j:ℝ) by exact_mod_cast (limits i hi j hj).1)
  rw [mul_add,← mul_assoc] at hh
  exact hh

theorem budget (hn : threshold ≤ N) (he : Even N) :
    (∑ p ∈ V20.survivors N, due N p) - common N - A79N06.Reserve.returned N - Reserve.returned N + 1.5849056 * oneErr N + (upperSaving N + rowCredit N + cellCredit N) ≤
      4.277019548927002141363 * H N + 5.051954500000050519545 * A77N10.restErr N := by
  have eq : (∑ p ∈ V20.survivors N, due N p) = tariff Article169.B76N06.prices (10^7) N +
      (∑ p ∈ V20.survivors N, Article169.BQ12.single (Article169.B76N06.fee ∘ BG12.bin) (Article169.BQ12.labels N p)) +
        1.146204 * Duo55.moments N + 0.3396227 * Base60.sidePairs N +
        (∑ p ∈ V20.survivors N, (Article169.B76N06.mulFee (word N p):ℝ) / 10^7) := by
    rw [← sum_price,Duo55.moments,Base60.sidePairs,mul_sum,mul_sum,
      ← sum_add_distrib,← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
    refine sum_congr rfl fun p hp ↦ ?_
    have hh : Duo55.hits (word N p) = Base60.h N p := (Article169.BQ12.counts _).1
    have ha : (word N p).count 0 = Base60.a N p :=
      Article169.R66A20.label hp (by decide : 0 < 8)
    rw [due,Article169.B76N06.unitsDue,hh,ha]
    simp only [Base60.b,Base60.h,word,Article169.BQ12.single,Article169.BQ12.labels,
      List.map_map,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    ring
  rw [eq]
  have h33 := Article169.A77N06.diag_charge hn he (by decide : 3 ∈ Ico 3 7)
    (B := 0.0318441432791) (by decide +kernel)
  have h34 := Article169.A77N06.mid_charge hn he (by decide : 3 ∈ Ico 3 7) (by decide : 4 ∈ Ico 3 7)
    (by decide) (B := 0.0680516254061) (by decide +kernel)
  have h35 := Article169.A77N06.mid_charge hn he (by decide : 3 ∈ Ico 3 7) (by decide : 5 ∈ Ico 3 7)
    (by decide) (B := 0.1112169099745) (by decide +kernel)
  have h36 := Article169.A77N06.mid_charge hn he (by decide : 3 ∈ Ico 3 7) (by decide : 6 ∈ Ico 3 7)
    (by decide) (B := 0.1244715089469) (by decide +kernel)
  have h44 := Article169.A77N06.diag_charge hn he (by decide : 4 ∈ Ico 3 7)
    (B := 0.0364166838088) (by decide +kernel)
  have h45 := Article169.A77N06.mid_charge hn he (by decide : 4 ∈ Ico 3 7) (by decide : 5 ∈ Ico 3 7)
    (by decide) (B := 0.1193395074008) (by decide +kernel)
  have h46 := Article169.A77N06.mid_charge hn he (by decide : 4 ∈ Ico 3 7) (by decide : 6 ∈ Ico 3 7)
    (by decide) (B := 0.1340894113131) (by decide +kernel)
  have h55 := Article169.A77N06.diag_charge hn he (by decide : 5 ∈ Ico 3 7)
    (B := 0.0981721468833) (by decide +kernel)
  have h56 := Article169.A77N06.mid_charge hn he (by decide : 5 ∈ Ico 3 7) (by decide : 6 ∈ Ico 3 7)
    (by decide) (B := 0.2220103335908) (by decide +kernel)
  have h66 := Article169.A77N06.diag_charge hn he (by decide : 6 ∈ Ico 3 7)
    (B := 0.1267595576599) (by decide +kernel)
  push_cast at h33 h34 h35 h36 h44 h45 h46 h55 h56 h66
  have hn0 (i j : ℕ) : 0 ≤ Article169.A77N06.sectionLoss N i j := by
    unfold Article169.A77N06.sectionLoss Article169.A77N06.loss
    exact sum_nonneg fun _ _ ↦ abs_nonneg _
  have hd : 0 ≤ Article169.A77N06.loss N (Article169.A77N06.doubles N) := sum_nonneg fun _ _ ↦ abs_nonneg _
  have hm := mixed hn he
  rw [← reprice N] at hm
  have hu := Article169.A78N06.local_pool hn he
  unfold upperSaving tripleSlack rowCredit pricedErr cellCredit room
  unfold room at hu
  norm_num [A79N06.Reserve.returned,A79N06.Reserve.middlePart,Reserve.returned,Reserve.middlePart,tariff,Article169.B76N06.prices]
  linarith only [h33,h34,h35,h36,h44,h45,h46,h55,h56,h66,hm,R66A10.scale hn he,
    Article169.A77N06.middle_sum N, hu,hd,Article169.A78N06.one_nn N,
    hn0 3 3,hn0 3 4,hn0 3 5,hn0 3 6,hn0 4 4,hn0 4 5,hn0 4 6,hn0 5 5,hn0 5 6,hn0 6 6,
     Article169.A78N06.singleton_cost hn he, P13.hpos (above hn)]

theorem ranks (hn : threshold ≤ N) (he : Even N) :
    (∑ i ∈ Ico 5 8, reduced N (charge N) i) + refund N + rankSaving N +
      B76N06.unused N - common N - A79N06.Reserve.returned N - Reserve.returned N + 1.5849056 * oneErr N + (upperSaving N + rowCredit N + cellCredit N) ≤
      4.277019548927002141363 * H N + 5.051954500000050519545 * A77N10.restErr N := by
  have hs : rows N ⊆ V20.survivors N :=
    (filter_subset _ _).trans (Article169.BQ12.incl hn)
  refine le_trans (add_le_add (add_le_add (sub_le_sub (sub_le_sub (sub_le_sub ?_ le_rfl) le_rfl) le_rfl) le_rfl) le_rfl) (budget hn he)
  rw [← sum_sdiff hs,add_comm (∑ p ∈ V20.survivors N \ rows N, due N p)]
  refine add_le_add ?_ le_rfl
  unfold reduced
  rw [sum_fiberwise_eq_sum_filter (live N) (Ico 5 8) (fun p ↦ (N-p).primeFactorsList.length)
    (fun p ↦ max (W N (N-p) - pay (charge N) (N-p)) 0)]
  change (∑ p ∈ rows N, U20.residual N (N-p)) + refund N + rankSaving N ≤ _
  rw [refund,rankSaving,← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun p hp ↦ ?_
  rw [← add_assoc (U20.residual N (N-p)),V17.residual_add_min,add_sub_cancel]

/-- Joint price for ranks at least five. Both reserves appear in
the lower sieve account as well, so they are spent only once. -/
theorem high (hn : threshold ≤ N) (he : Even N) :
    Top.total N - low N + B76N06.credits N - common N - A79N06.Reserve.returned N - Reserve.returned N + (upperSaving N + rowCredit N + cellCredit N) + rankSaving N ≤
      5.624018015697002141363 * H N + 5.051954500000050519545 * A77N10.restErr N := by
  have hv : ∑ i ∈ Ico 3 8, reduced N (charge N) i =
      ∑ i ∈ Ico 3 11, reduced N (charge N) i := by
    refine sum_subset (fun i hi => mem_Ico.mpr ⟨(mem_Ico.mp hi).1,
      (mem_Ico.mp hi).2.trans (by decide)⟩) (fun i hi ho => ?_)
    simp only [mem_Ico] at hi ho
    exact Five.vanish N (by omega) (by omega)
  rw [Top.total,← hv,← sum_Ico_consecutive _ (by decide : 3 ≤ (5:ℕ)) (by decide : 5 ≤ (8:ℕ))]
  unfold low Next75A10.low B76N06.credits
  linarith only [ranks hn he,R70A11.all_fees_local hn he,Article169.A78N06.prefix_le hn]

theorem bill (hn : threshold ≤ N) (he : Even N) :
    Sharp54.bill N + B76N06.credits N - common N - A79N06.Reserve.returned N - Reserve.returned N + (upperSaving N + rowCredit N + cellCredit N) + rankSaving N ≤ low N + 18 * (OffDiagonal.count N : ℝ) -
      J07a.credit N - V17.saving N + 5.624018015697002141363 * H N + 5.051954500000050519545 * A77N10.restErr N := by
  unfold Sharp54.bill
  linarith only [high hn he]

theorem joint (hn : threshold ≤ N) (he : Even N) :
    62.90225152929802553 * (H N + 0.999999999999 * (H N / Real.log N)) +
      5.3207547 * Third58.refund N + 28.8436751 * pairErr N + 25.6738637 * singleErr N +
      40.504052400000405040524 * A77N10.windowErr N -
      18.00000000000018 * totalErr N - 22.504052400000405040524 * R70A12.markedErr N +
      pairSaving N + 4.709434 * tripleSlack N + splitSaving N + 21.0283466 * A78N17.plus00 N +
      A79N17.singleCredit N + tripleCredit N + Reserve.payment N ≤
      Budget64.S N - common N - A79N06.Reserve.returned N - Reserve.returned N := by
  unfold splitSaving
  linarith only [directional hn he,A77N10.joint_error hn he,A77N10.partition N]

/-- Retain the R78 savings, the cellwise discrepancy credit, and the
favourable half of the (0,0) discrepancy. The payment term is available
to cancel the deficit when passing to Early.count. -/
theorem marked_local (hn : threshold ≤ N) (he : Even N) :
    24.647538270151023378637 * H N - 40.504052400000585040524 * totalErr N -
      5.051954500000050519545 * A77N10.restErr N -
      Sieve76.marked N + Ledger77.refund N + A77N10.bonus N + A78N06.saving N + rowCredit N + cellCredit N + 21.0283466 * A78N17.plus00 N +
      A79N17.singleCredit N + tripleCredit N + Reserve.payment N < 18 * (Article169.D b170 N:ℝ) := by
  have h := bill hn he
  rw [B76N06.low,A76N10.split_low] at h
  have ht := Ledger77.account hn
  unfold Pool76.bill at ht
  unfold A77N10.bonus Sieve76.marked A78N06.saving
  linarith only [joint hn he,A77N10.empty_local hn he,ht,h,P13.hpos (above hn),Article169.A78N06.log_upper hn]

/-- Drop-in replacement for A79N06.marked, with the original marked
sum, the original refund, and the original bonus. -/
theorem marked (hn : threshold ≤ N) (he : Even N) :
    24.647538270151023378637 * H N - 45.556006900000635560069 * totalErr N -
      Sieve76.marked N + Ledger77.refund N + A77N10.bonus N < 18 * (Article169.D b170 N:ℝ) := by
  linarith only [marked_local hn he,saving_nonneg hn he,A79N06.rowCredit_nonneg hn he,cellCredit_nonneg N,
    A79N17.singleCredit_nonneg N,tripleCredit_nonneg N,Reserve.payment_nonneg N,A78N17.plus_nonneg N,A77N10.partition N,A77N10.window_nonneg N,
    R70A12.marked_le N]

theorem eventual : ∀ᶠ N : ℕ in atTop, Even N →
    24.647538270151023378636 * H N - Sieve76.marked N + Ledger77.refund N +
      A77N10.bonus N + A78N06.saving N + rowCredit N + cellCredit N + 21.0283466 * A78N17.plus00 N +
      A79N17.singleCredit N + tripleCredit N + Reserve.payment N < 18 * (Article169.D b170 N:ℝ) := by
  filter_upwards [Prefix54.eventual,eventually_ge_atTop threshold] with N hb hn he
  linarith only [marked_local hn he,A77N10.partition N,A77N10.window_nonneg N,
    R70A12.marked_le N,Band55.small_error hn hb,P13.hpos (above hn)]

namespace Early
open A79N10 (rows rows_sub earlyNet shortCount singles thirds)
open Fine66 (tri cube)
open private Article169.A79N10.one Article169.A79N10.coupon Article169.A79N10.price
  Article169.A79N10.anchor_sub Article169.A79N10.side_sub Article169.A79N10.bands
  Article169.A79N10.scale Article169.A79N10.scale_nn from A79N10
open private Article169.A76N18.counts from A76N18
open private Article169.Ledger77.apart from Ledger77
open private Article169.Exchange77.single from Exchange77

private def ticket (s : List ℕ) := (Article169.A79N10.coupon s:ℝ) / 10^7

private theorem short_value (hp : p ∈ V20.survivors N)
    (hs : V20.low N (N-p) = [i]) (hi : i ≤ 2) :
    V17.positive N (N-p) = ticket (V20.low N (N-p)) := by
  rw [V17.positive,F06.W_single (mem_filter.mp hp).2 hs,hs]
  interval_cases i <;> norm_num [V20.debit,V20.debits,List.getD,ticket,Article169.A79N10.coupon,Article169.A79N10.one,Duo55.hits,
    Nat.choose]

private theorem anchor (hn : threshold ≤ N) (hp : p ∈ Band59.short N) :
    ticket (V20.low N (N-p)) = 3.1698113 := by
  obtain ⟨r,q,hr,hq,h,_,_,hl,hb,_⟩ := Band59.structure_short hn hp
  obtain ⟨hs,hi⟩ := Article169.Exchange77.single hr hq h
    (by linarith only [hl]) (by linarith only [hb])
  exact (short_value (Article169.A79N10.anchor_sub N hp) hs hi).symm.trans (Exchange77.anchor hn hp)

private theorem side (hn : threshold ≤ N) (hp : p ∈ A76N18.short N) :
    ticket (V20.low N (N-p)) =
      4.754717 - (if Base57.score N p < 0.003 then 0.7924528 else 0) := by
  obtain ⟨r,q,hr,hq,h,_,_,hl,hb,_⟩ := A76N18.structure_short hn hp
  obtain ⟨hs,hi⟩ := Article169.Exchange77.single hr hq h hl (by linarith only [hb])
  rw [← short_value (Article169.A79N10.side_sub N hp) hs hi,Exchange77.side hn hp]
  split <;> norm_num

private def spent (N : ℕ) := ∑ p ∈ V20.survivors N, ticket (V20.low N (N-p))

private theorem incidence (hn : threshold ≤ N) :
    earlyNet N + 18 * shortCount N - Ledger77.refund N ≤ spent N := by
  let f := fun p ↦ ticket (V20.low N (N-p))
  have hr : earlyNet N ≤ ∑ p ∈ A79N10.rows N, f p :=
    sum_le_sum fun p hp ↦ sub_le_iff_le_add'.mpr (Article169.A79N10.price hp)
  have ha : (∑ p ∈ Band59.short N, f p) = (Band59.short N).card * (3.1698113:ℝ) := by
    rw [sum_congr rfl (fun p hp ↦ anchor hn hp),sum_const,nsmul_eq_mul]
  have hb : (∑ p ∈ A76N18.short N, f p) =
      (A76N18.short N).card * (4.754717:ℝ) - (Ledger77.lowerSide N).card * (0.7924528:ℝ) := by
    rw [sum_congr rfl (fun p hp ↦ side hn hp),sum_sub_distrib,← sum_filter,
      sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
    rfl
  have hd : Disjoint (A79N10.rows N) (Band59.short N ∪ A76N18.short N) := by
    refine disjoint_left.mpr fun p hp hq ↦ ?_
    have hs : p ∈ A76N10.smallRanks N := (mem_sdiff.mp (mem_filter.mp hp).1).1
    obtain ⟨_,hk⟩ := mem_filter.mp hs
    have hl := (mem_Ico.mp hk).1
    exact hl.not_gt ((mem_union.mp hq).elim (fun h ↦ (mem_filter.mp h).2)
      (fun h ↦ (mem_filter.mp h).2))
  have hs : A79N10.rows N ∪ (Band59.short N ∪ A76N18.short N) ⊆ V20.survivors N :=
    union_subset ((rows_sub hn).trans sdiff_subset)
      (union_subset (Article169.A79N10.anchor_sub N) (Article169.A79N10.side_sub N))
  have ht : (∑ p ∈ A79N10.rows N ∪ (Band59.short N ∪ A76N18.short N), f p) ≤ spent N :=
    sum_le_sum_of_subset_of_nonneg hs fun p hp _ ↦ by unfold f ticket; positivity
  rw [sum_union hd,sum_union (Article169.Ledger77.apart N),ha,hb] at ht
  unfold shortCount Ledger77.refund
  linarith only [ht,hr]

private def pairs (N : ℕ) := 6.3396226 * BQ16.diag N 0 + 7.1320755 * cross N 0 1 +
  7.9245283 * cross N 0 2 + 7.9245284 * BQ16.diag N 1 +
  5.9249106 * cross N 1 2 + 6.3411874 * BQ16.diag N 2

private theorem bridge (s : List ℕ) :
    ticket s ≤ (Reserve.quoteRow (Duo55.hits s) (s.count 0) (s.count 1) (s.count 2) : ℝ) / 10^7 +
      (Reserve.pad (Duo55.hits s) (s.count 0) (s.count 1) (s.count 2) : ℝ) / 10^7 := by
  unfold Reserve.pad ticket Article169.A79N10.coupon
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  push_cast
  split_ifs <;> exact sub_le_iff_le_add'.mp (le_max_right _ _)

private theorem expand (hn : threshold ≤ N) :
    spent N ≤ singles N - pairs N + 3.899034 * thirds N +
      2.1107525 * BQ14.sideTriples N + 5.6103996 * Base58.triples N +
      6.4025939 * tri N 1 0 + 5.0579735 * cube N 1 + 7.1953057 * tri N 2 0 +
      0.4380627 * tri N 2 1 + Reserve.payment N := by
  unfold spent A79N10.singles pairs A79N10.thirds BQ16.diag cross
  simp only [Article169.A76N18.counts,BQ14.sideTriples,Base58.triples,tri,cube,Reserve.payment,
    mul_sum,← sum_add_distrib,← sum_sub_distrib]
  refine sum_le_sum fun p hp ↦ (bridge _).trans (le_of_eq ?_)
  simp only [Base60.b,Base60.h,Base60.a,countAt,BN01.card hn hp,
    BN01.band_card hp (by decide : 0 < 16),BN01.band_card hp (by decide : 1 < 16),
    BN01.band_card hp (by decide : 2 < 16)]
  unfold Reserve.quoteRow Article169.A79N10.one
  push_cast
  ring

private theorem pair_price (hn : threshold ≤ N) (he : Even N) :
    0.581310303703548217 * Article169.A79N10.scale N + 12.6792452 * A78N17.plus00 N -
      7.9245284 * pairErr N ≤ pairs N := by
  have hf : (∑ k ∈ ({0,1,4,2,5,8} : Finset ℕ), Article169.Next75A17.fee N k)
      ≤ pairErr N := by
    unfold Article169.Next75A17.fee pairErr
    rw [sum_fiberwise_eq_sum_filter]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ abs_nonneg _
  norm_num [sum_insert] at hf
  have hnn (k : ℕ) : 0 ≤ Article169.Next75A17.fee N k := sum_nonneg fun _ _ ↦ abs_nonneg _
  have hb : 12.9023388 * Article169.Next75A17.base N = Article169.A79N10.scale N := by unfold Article169.Next75A17.base Article169.A79N10.scale; ring
  have h0 := A78N17.price00 hn he
  have h1 := Article169.A77N17.new01 hn he
  have h2 := Article169.A77N17.new02 hn he
  have h3 := Article169.A77N17.new11 hn he
  have h4 := Article169.A77N17.new12 hn he
  have h5 := Article169.A77N17.new22 hn he
  change 0.01651472386280223624 * Article169.A79N10.scale N + 2 * A78N17.plus00 N - _ ≤ BQ16.diag N 0 at h0
  unfold pairs
  linarith only [hb,h0,h1,h2,h3,h4,h5,hf,hnn 0,hnn 1,hnn 2,
    hnn 4,hnn 5,hnn 8,Article169.A79N10.scale_nn (N:=N) he]

private theorem loss_point (k : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    2.1107525 * (if 4 ≤ k ∧ k ≤ 6 then x else 0) +
    6.4025939 * (if k = 9 then x else 0) + 5.0579735 * (if k = 3 then x else 0) +
    7.1953057 * (if k = 8 then x else 0) + 0.4380627 * (if k = 2 then x else 0)
      ≤ 7.1953057 * x := by
  by_cases hk : k ≤ 9
  · interval_cases k <;> norm_num <;> linarith only [hx]
  · simp only [ite_eq_right (by omega : ¬ (4 ≤ k ∧ k ≤ 6)),
      ite_eq_right (by omega : k ≠ 9),ite_eq_right (by omega : k ≠ 3),
      ite_eq_right (by omega : k ≠ 8),ite_eq_right (by omega : k ≠ 2)]
    linarith only [hx]

private theorem losses (N : ℕ) :
    2.1107525 * Article169.R70A16.loss N (fun k ↦ 4 ≤ k ∧ k ≤ 6) +
    6.4025939 * Article169.R70A16.loss N (fun k ↦ k = 9) +
    5.0579735 * Article169.R70A16.loss N (fun k ↦ k = 3) +
    7.1953057 * Article169.R70A16.loss N (fun k ↦ k = 8) +
    0.4380627 * Article169.R70A16.loss N (fun k ↦ k = 2) +
    7.1953057 * pureErr N ≤ 7.1953057 * tripleErr N := by
  simp only [pureErr, Article169.R70A16.loss, tripleErr, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun t _ ↦ ?_
  by_cases hc : Article169.R70A16.code N t = 12
  · rw [hc]
    norm_num
  · rw [ite_eq_right hc, mul_zero, add_zero]
    exact loss_point _ _ (abs_nonneg _)

/-- Unused part of the singleton estimate. In particular it pays for
the singleton discrepancies at levels 8 and 9 without a new error term. -/
def bandSlack (N : ℕ) :=
  1.682772348888859 * (T09.X N * Q11.density (small N ordinary)) +
    11.8867925 * singleErr N - A79N10.singles N

theorem bandSlack_nonneg (hn : threshold ≤ N) (he : Even N) : 0 ≤ bandSlack N :=
  sub_nonneg.mpr (Article169.A79N10.bands hn he).1

/-- Pay for all marked rows with a level below three, preserving the
short-row refund and returning both unused triple bounds. -/
theorem actual (hn : threshold ≤ N) (he : Even N) :
    Sieve76.marked N - Ledger77.refund N + 18 * shortCount N + bandSlack N +
      12.6792452 * A78N17.plus00 N + 3.899034 * tripleSlack N +
      5.6103996 * (Next75A17.cap N - Base58.triples N + pureErr N) ≤
    A79N10.bill N + Reserve.payment N + 16.57346727969160 * H N +
      11.8867925 * singleErr N + 7.9245284 * pairErr N +
      11.0943397 * tripleErr N - 1.5849061 * pureErr N := by
  have hp := pair_price hn he
  have hx := expand hn
  unfold Article169.A79N10.scale at hp
  unfold A79N10.thirds at hx
  unfold tripleSlack Next75A17.cap bandSlack
  linarith only [A79N10.accounting hn,incidence hn,hx,hp,losses N,
    Article169.Side75A17.side_explicit_local hn he,Article169.Side75A17.tri10_local hn he,
    Article169.Side75A17.cube1_local hn he,Article169.Side75A17.tri20_local hn he,
    Article169.Side75A17.tri21_local hn he,R66A10.scale hn he,P13.hpos (above hn)]

/-- After removing every early marked row, only the pure-triple tariff
is needed on the full third-degree discrepancy. Retain the slack on
all other triples instead of using the worst tariff there as well. -/
def gain (N : ℕ) :=
  A77N10.bonus N + A78N06.saving N + rowCredit N + cellCredit N +
  A79N17.singleCredit N + tripleCredit N + 33.7075918 * A78N17.plus00 N +
  3.899034 * tripleSlack N +
  5.6103996 * (Next75A17.cap N - Base58.triples N + pureErr N) -
  1.5849061 * (tripleErr N - pureErr N) - 11.8867925 * singleErr N - 7.9245284 * pairErr N

theorem gain_nonneg (hn : threshold ≤ N) (he : Even N) : 0 ≤ gain N := by
  have hf : 0 ≤ Third58.refund N := sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  have hp : 0 ≤ pairErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  have hs : 0 ≤ singleErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  obtain ⟨hu,hv⟩ := Next75A17.pure_bounds hn he
  unfold gain A77N10.bonus A78N06.saving splitSaving upperSaving
  linarith only [hf,hp,hs,(le_max_right _ _).trans hu,hv,
    A79N06.rowCredit_nonneg hn he,cellCredit_nonneg N,A79N17.singleCredit_nonneg N,
    tripleCredit_nonneg N,A78N17.plus_nonneg N,pairSaving_lower N,
    A78N06.tripleSlack_nonneg hn he,A78N06.room_nonneg hn he,A78N06.rankSaving_nonneg N,
    A77N10.window_nonneg N,R70A12.marked_le N,
    div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)]

/-- The entire payment cancels against the coupon deficit. The sum
in A79N10.bill now sees only words with all labels at least three. -/
theorem count (hn : threshold ≤ N) (he : Even N) :
    8.074070990459423378637 * H N - 40.504052400000585040524 * totalErr N -
      5.051954500000050519545 * A77N10.restErr N - 9.5094336 * tripleErr N -
      A79N10.bill N + 18 * shortCount N + gain N + bandSlack N < 18 * (Article169.D b170 N:ℝ) := by
  unfold gain
  linarith only [marked_local hn he,actual hn he]

open A79N10 (labelRate)
open private Article169.A79N10.ticket Article169.A79N10.localErr
  Article169.A79N10.local_single from A79N10

private theorem five_bands (hn : threshold ≤ N) (he : Even N) :
    singles N + (∑ i ∈ ({8,9} : Finset ℕ), labelRate i * J12a.bandCount N i) ≤
      1.973831760167 * Article169.A79N10.scale N + 8.7169811 * singleErr N := by
  have h0 : singles N = ∑ i ∈ range 3, labelRate i * J12a.bandCount N i := by
    norm_num [singles,sum_range_succ,labelRate,Article169.A79N10.ticket,V20.debits,List.getD]
  rw [h0,← sum_union (by decide : Disjoint (range 3) ({8,9} : Finset ℕ)),
    show range 3 ∪ ({8,9} : Finset ℕ) = {0,1,2,8,9} by decide]
  have hi16 : ∀ i ∈ ({0,1,2,8,9} : Finset ℕ), i < 16 := by decide
  have hc : (∑ i ∈ ({0,1,2,8,9} : Finset ℕ), (Article169.A79N10.ticket i:ℚ) / 10^7 * BE15.budget i) ≤
      1.973831760167 := by decide +kernel
  have hc' := (Rat.cast_le (K:=ℝ)).mpr hc
  push_cast at hc'
  have hl : ∀ i ∈ ({0,1,2,8,9} : Finset ℕ), Article169.A79N10.ticket i ≤ 87169811 := by decide +kernel
  have ht : (∑ i ∈ ({0,1,2,8,9} : Finset ℕ), Article169.A79N10.localErr N i) ≤ singleErr N := by
    unfold Article169.A79N10.localErr J12a.band singleErr
    rw [sum_fiberwise_eq_sum_filter]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ abs_nonneg _
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_right hc' (Article169.A79N10.scale_nn he))
    (mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 8.7169811)))
  rw [sum_mul,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i hi ↦ ?_
  have hn' : 0 ≤ labelRate i := by unfold labelRate; positivity
  have hu : labelRate i ≤ 8.7169811 := by
    have hr := (Nat.cast_le (α:=ℝ)).mpr (hl i hi)
    unfold labelRate
    push_cast at hr
    linarith only [hr]
  have hb : 0 ≤ Article169.A79N10.localErr N i := sum_nonneg fun _ _ ↦ abs_nonneg _
  refine (mul_le_mul_of_nonneg_left (Article169.A79N10.local_single hn he (hi16 i hi)) hn').trans ?_
  rw [mul_add]
  exact add_le_add (by unfold labelRate Article169.A79N10.scale; exact le_of_eq (by ring))
    (mul_le_mul_of_nonneg_right hu hb)

/-- In addition to removing the early rows, discard every residual row
meeting either of the two narrow bands 8 and 9. The singleton error is
lower because all five bands draw on a single pool. -/
theorem cut89 (hn : threshold ≤ N) (he : Even N) :
    4.31872363989077092655 * H N - 40.504052400000585040524 * totalErr N -
      5.051954500000050519545 * A77N10.restErr N - 9.5094336 * tripleErr N -
      A79N10.remaining N {8,9} - 18 * (OffDiagonal.count N:ℝ) +
      B76N10.refund N + A79N10.deductions N + 18 * shortCount N +
      gain N + 3.1698114 * singleErr N < 18 * (Article169.D b170 N:ℝ) := by
  have h := Article169.A80N06.Early.count hn he
  unfold A79N10.bill bandSlack at h
  have hb := five_bands hn he
  unfold Article169.A79N10.scale at hb
  linarith only [h,hb,A79N10.cut_tail hn {8,9},R66A10.scale hn he,P13.hpos (above hn)]

end Early

#print axioms Reserve.payment_nonneg
#print axioms Reserve.point
#print axioms Reserve.moments
#print axioms tripleCredit_nonneg
#print axioms directional
#print axioms cellCredit_nonneg
#print axioms budget
#print axioms ranks
#print axioms high
#print axioms bill
#print axioms joint
#print axioms marked_local
#print axioms marked
#print axioms eventual
#print axioms Early.bandSlack_nonneg
#print axioms Early.actual
#print axioms Early.gain_nonneg
#print axioms Early.count
#print axioms Early.cut89
end Article169.A80N06
