import Close79
import A79N09
import A79N17

/-! Reallocate the signed tail before applying the sieve. On each fixed
early multiset subtract a sum of squares of affine functions of tail-band
counts. Each square is exactly its constant, singleton and pair terms.
This frees five further mixed rows. All their errors and the original
rows use one common progression budget. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 240000000
open scoped Classical
namespace Article169.A80N17
open Finset Real Sift Charge55 Filter
variable {N p q i j : ℕ}

section Comb
open Tables Book52
open private Article169.BE09.coeff Article169.BE09.part Article169.BE09.double
  Article169.BE09.nonneg from Route56.E09
open private Article169.BN16.floor_cost Article169.BN16.length_le from Route58.N16
open private Article169.BP16.pair Article169.BP16.mix Article169.BP16.one Article169.BP16.two
  Article169.BP16.pen Article169.BP16.cap Article169.BP16.cut Article169.BP16.split2
  Article169.BP16.split3 Article169.BP16.late Article169.BP16.exact_score
  Article169.BP16.decomp from Route59.P16
local notation "cf" => Article169.BE09.coeff
local notation "P" => Article169.BE09.part

open private Article169.BE09.step from Route56.E09
open Tail74 (tailCap)
private def hit (k : ℤ) (a : List ℕ) (v : List ℕ) := if v = a then k else 0
-- Reserve the indicated pairs only once, in units of 10^-7.
def hold (v : List ℕ) : ℤ :=
  hit 13484600 [0,4] v +
  hit 23961286 [0,5] v +
  hit 50943396 [0,6] v +
  hit 48490566 [0,7] v +
  hit 16186348 [1,4] v +
  hit 49081448 [1,5] v +
  hit 48113048 [1,6] v +
  hit 9732488 [2,4] v +
  hit 21090648 [2,5] v
private def leftPair (v : List ℕ) := Article169.BP16.pair v - hold v
local notation "pair" => leftPair
local notation "mix" => Article169.BP16.mix
private def single (u y : List ℕ) := mix pair 1 u y + mix cf 2 u y
local notation "pen" => Article169.BP16.pen
local notation "cap" => tailCap
private def tailPair (u y : List ℕ) :=
  pair y + mix cf 1 u y - (cap u - 2) * pen y

def gain (e z x y : ℕ) : ℤ :=
  169811322 * (z.choose 2 : ℤ) + 158540880 * (z : ℤ) * x + 155507861 * (z : ℤ) * y +
  207169813 * (x.choose 2 : ℤ) + 98490564 * (x : ℤ) * y + 94572329 * (y.choose 2 : ℤ) -
  48155187 * (e.choose 3:ℤ) - 39669713 * (z:ℤ) * ((e-z).choose 2:ℤ) -
  113999640 * (z.choose 3:ℤ) - 67082813 * (z:ℤ) * (x.choose 2:ℤ) -
  129941009 * (x:ℤ) * (z.choose 2:ℤ) - 93342523 * (x.choose 3:ℤ) -
  18891568 * (x:ℤ) * (y.choose 2:ℤ) - 74307313 * (y:ℤ) * (z.choose 2:ℤ) -
  39562608 * (y:ℤ) * (x.choose 2:ℤ)

private def target (u : List ℕ) := gain u.length (u.count 0) (u.count 1) (u.count 2)

-- For each of the early lists below the two vectors have coordinates
-- [constant, slope3, slope4, slope5, slope6, slope7, slope8through15].
private def forms (u : List ℕ) : List ℤ × List ℤ :=
  if u == [0,0,0] then ([-10043, 1166, 260, 1997, 3657, 2563, 0], [243, -1875, -508, 2396, -47, 56, 0]) else
  if u == [0,0,1] then ([8619, 0, 0, 0, -3209, 0, 0], [0, -1456, 0, 1456, 0, 0, 0]) else
  if u == [0,1,1] then ([8221, 0, 0, -1430, -3128, 0, 0], []) else
  if u == [1,1,1] then ([-8547, 0, 0, 4753, 2898, 0, 0], []) else
  if u == [1,1,2] then ([1918, 0, 0, -1294, 0, 0, 0], []) else
  if u == [0,0,0,0] then ([-6819, -515, 348, 4765, 3435, 1484, 0], [-910, 1322, 581, -1525, 245, 475, 0]) else
  if u == [0,0,0,1] then ([-7549, 236, 1182, 1303, 3535, 0, 0], [269, -2389, -738, 2857, -73, 0, 0]) else
  if u == [0,0,0,2] then ([-5555, 1618, 513, 867, 3103, 3053, 0], [108, -1269, -411, 2852, 52, 76, 0]) else
  if u == [0,0,1,1] then ([-13491, 1732, 3143, 4235, 3448, 0, 0], [73, -2238, -163, 1288, -23, 0, 0]) else
  if u == [0,0,1,2] then ([-7801, 2003, 1878, 1204, 3395, 0, 0], [53, 1289, -670, -1337, 205, 0, 0]) else
  if u == [0,1,1,1] then ([-13411, 819, 2783, 3526, 3445, 0, 0], [238, -1899, -128, 1565, -120, 0, 0]) else
  if u == [0,1,1,2] then ([-8913, 295, 1771, 3468, 3092, 0, 0], []) else
  if u == [0,1,2,2] then ([-1702, 0, 0, 1183, 0, 0, 0], []) else
  if u == [1,1,1,1] then ([-17672, 1518, 4192, 4451, 4119, 0, 0], []) else
  if u == [1,1,1,2] then ([-10550, 0, 1412, 4400, 2606, 0, 0], []) else
  if u == [1,1,2,2] then ([-5466, 0, 0, 3800, 0, 0, 0], []) else
  if u == [0,0,0,0,0] then ([0, -2521, 0, 2521, 0, 0, 0], []) else
  if u == [0,1,1,1,2] then ([-4711, 0, 0, 3374, 0, 0, 0], []) else
  if u == [0,1,1,2,2] then ([-10940, 2938, 4032, 3647, 1617, 0, 0], [74, -1392, 685, -25, 1374, 0, 0]) else
  if u == [0,1,2,2,2] then ([-5516, 1635, 2022, 2658, 0, 0, 0], [132, -1792, 1861, -40, 0, 0, 0]) else
  if u == [1,1,1,1,1] then ([9450, 0, 0, -6767, 0, 0, 0], []) else
  if u == [1,1,1,1,2] then ([-9531, 0, 0, 4334, 700, 0, 0], []) else
  if u == [1,1,1,2,2] then ([-13306, 1997, 4283, 4451, 1403, 0, 0], []) else
  if u == [1,1,2,2,2] then ([8074, -1265, -3016, -4280, 0, 0, 0], []) else
  if u == [1,2,2,2,2] then ([4519, -654, -1784, -3390, 0, 0, 0], []) else
  if u == [2,2,2,2,2,2] then ([5378, -2610, -2610, -4429, 0, 0, 0], []) else
  if u == [2,2,2,2,2,2,2] then ([-18253, 5663, 9963, 8435, 0, 0, 0], []) else
  ([], [])

private def a1 (u : List ℕ) : ℤ := (forms u).1.getD 0 0
private def a2 (u : List ℕ) : ℤ := (forms u).2.getD 0 0
private def f1 (u : List ℕ) (i : ℕ) : ℤ := (forms u).1.getD (min (i-2) 6) 0
private def f2 (u : List ℕ) (i : ℕ) : ℤ := (forms u).2.getD (min (i-2) 6) 0
private def bias (a : ℤ) (f : ℕ → ℤ) : List ℕ → ℤ
  | [i] => (2 * a * f i + f i * f i)
  | _ => 0
private def interaction (f : ℕ → ℤ) : List ℕ → ℤ
  | [i,j] => 2 * f i * f j
  | _ => 0
private def s1 (u y : List ℕ) :=
  single u y - (bias (a1 u) (f1 u) y + bias (a2 u) (f2 u) y)
private def s2 (u y : List ℕ) :=
  tailPair u y - (interaction (f1 u) y + interaction (f2 u) y)
local notation "one" => s1
local notation "two" => s2

private def base (u : List ℕ) :=
  P pair 2 u + P cf 3 u + P cf 4 u - target u - (a1 u)^2 - (a2 u)^2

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

-- Kernel evaluation covers all early lists admitted by the cost and length cutoffs.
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
    a^2 + P (bias a f) 1 t + P (interaction f) 2 t =
    (a + (t.map f).sum)^2 := by
  induction t with
  | nil => simp [Article169.BE09.part]
  | cons i t ih =>
    have e : P (fun x ↦ interaction f (i :: x)) 1 t = 2 * f i * (t.map f).sum := by
      simp only [Article169.BE09.part, List.sublistsLen_one, List.map_map, Function.comp_def,
        interaction,List.sum_map_mul_left]
      simp
    rw [Article169.BE09.step (bias a f) 0,Article169.BE09.step (interaction f) 1,e,
      List.map_cons,List.sum_cons]
    have h : P (fun x ↦ bias a f (i :: x)) 0 t = (2 * a * f i + f i * f i) := by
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
  have sa (f g : List ℕ → ℤ) (k : ℕ) : P (fun y ↦ f y + g y) k t = P f k t + P g k t := by
    simp only [Article169.BE09.part,List.sum_map_add]
  unfold s1 s2 at h
  rw [sd,sd,ha,hb,base,sa,sa] at h
  rw [Article169.BP16.split2, Article169.BP16.split3]
  linarith only [h,hq,Article169.BP16.late t (fun i h ↦ (hi i h).1),
    mul_le_mul_of_nonneg_right hl hp,square (a1 u) (f1 u) t,
    sq_nonneg (a1 u + (t.map (f1 u)).sum),square (a2 u) (f2 u) t,
    sq_nonneg (a2 u + (t.map (f2 u)).sum)]

/-- Corrected certificate for each surviving complement. -/
theorem point (hp : p ∈ V20.survivors N) :
    let s := V20.low N (N-p)
    gain (Duo55.hits s) (s.count 0) (s.count 1) (s.count 2) + P hold 2 s ≤ BP16.credit s := by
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

def reserve (N : ℕ) : ℝ :=
  1.34846 * BQ16.cross N 0 4 +
  2.3961286 * BQ16.cross N 0 5 +
  5.0943396 * BQ16.cross N 0 6 +
  4.8490566 * BQ16.cross N 0 7 +
  1.6186348 * BQ16.cross N 1 4 +
  4.9081448 * BQ16.cross N 1 5 +
  4.8113048 * BQ16.cross N 1 6 +
  0.9732488 * BQ16.cross N 2 4 +
  2.1090648 * BQ16.cross N 2 5

private theorem sum_hit (k : ℤ) (a : List ℕ) (vs : List (List ℕ)) :
    (vs.map (hit k a)).sum = k * (vs.count a : ℤ) := by
  induction vs with
  | nil => simp
  | cons v vs ih =>
    rw [List.map_cons,List.sum_cons,ih,List.count_cons]
    by_cases h : v = a <;> simp [hit,beq_iff_eq,h]; ring

private theorem reserve_eq (N : ℕ) :
    reserve N = ∑ p ∈ V20.survivors N,
      (Article169.BE09.part hold 2 (V20.low N (N-p)):ℝ) / 10^7 := by
  unfold reserve
  simp only [BQ16.cross,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun p hp ↦ ?_
  have hs : (V20.low N (N-p)).Pairwise (· ≤ ·) :=
    (List.pairwise_insertionSort (· ≤ ·) _).sublist List.filter_sublist
  have pc (i j : ℕ) (h : i < j) (hj : j < 16) :
      ((V20.low N (N-p)).sublistsLen 2).count [i,j] =
        BQ16.countAt N p i * BQ16.countAt N p j := by
    rw [← J01a.count_queries_pair_eq_sublistsLen _ (h.trans hj) hj,
      J01a.count_queries_pair _ hs h hj,BQ16.countAt,BQ16.countAt,
      BN01.band_card hp (h.trans hj),BN01.band_card hp hj]
  unfold Article169.BE09.part hold
  simp only [List.sum_map_add,sum_hit,
    pc 0 4 (by decide) (by decide),
    pc 0 5 (by decide) (by decide),
    pc 0 6 (by decide) (by decide),
    pc 0 7 (by decide) (by decide),
    pc 1 4 (by decide) (by decide),
    pc 1 5 (by decide) (by decide),
    pc 1 6 (by decide) (by decide),
    pc 2 4 (by decide) (by decide),
    pc 2 5 (by decide) (by decide)]
  push_cast
  ring

open BQ16

open Fine66

/-- Transpose the survivor bound without replacing any prime sum by an average. -/
theorem moments (hn : threshold ≤ N) :
    16.9811322 * (∑ p ∈ V20.survivors N, ((Anchor57.start N p).card.choose 2 : ℝ)) +
      15.8540880 * cross N 0 1 + 15.5507861 * cross N 0 2 +
      20.7169813 * diag N 1 + 9.8490564 * cross N 1 2 + 9.4572329 * diag N 2 -
      4.8155187 * (∑ p ∈ V20.survivors N, ((Duo55.hits (V20.low N (N-p))).choose 3 : ℝ)) -
      3.9669713 * BQ14.sideTriples N - 11.3999640 * Base58.triples N -
      6.7082813 * tri N 0 1 - 12.9941009 * tri N 1 0 -
      9.3342523 * cube N 1 - 1.8891568 * tri N 1 2 -
      7.4307313 * tri N 2 0 - 3.9562608 * tri N 2 1 + reserve N ≤ BP16.refund N := by
  rw [reserve_eq N]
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

section Mixed
open Kernel53 Scheme53 Ideal53 Ux17 Duo55
open B76N17 (singleErr)
open Next75A17 (rows pairErr tripleErr)
open private Article169.Next75A17.two Article169.Next75A17.base
  Article169.Next75A17.base_pos Article169.Next75A17.base_id from Next75A17
open private Article169.BE15.level_lt from Route56.E15
open private Article169.BG17.fits from Route57.G17
open private Article169.A77N10.mixed_abs_sum from A77N10
open private Article169.BQ16.keys Article169.BQ16.inject Article169.BQ16.acts from Route60.Q16
open private Article169.B76N06.fits Article169.B76N06.cross_eq Article169.B76N06.support from B76N06
open private Article169.A77N06.grid Article169.A77N06.blocks Article169.A77N06.fibers
  Article169.A77N06.unique_cell Article169.A77N06.support_dynamic from A77N06
open private Article169.A77N17.pairMass Article169.A77N17.rectangle
  Article169.A77N17.pair Article169.A77N17.rate from A77N17
open private Article169.R66A14.x0 Article169.R66A14.X Article169.R66A14.edge from R66A14
local notation "base" => Article169.Next75A17.base
local notation "ed" => Article169.R66A14.edge
local notation "X" => Article169.R66A14.X
local notation "rate" => Article169.A77N17.rate
local notation "keys" => Article169.BQ16.keys
local notation "blocks" => Article169.A77N06.blocks

private def expanded (N : ℕ) := rows N ∪ blocks N
def wideErr (N : ℕ) := ∑ t ∈ expanded N, BG08.loss N (BE07.radius N) t
private def cellErr (N i j : ℕ) := ∑ t ∈ keys N i j, BG08.loss N (BE07.radius N) t

private theorem included {t : Finset ℕ} (hn : threshold ≤ N) (ht : t ∈ blocks N) :
    t.card = 2 ∧ (∃ k, t ∈ eligible N k) ∧
    (modulus t:ℝ) * level N ordinary (BE07.radius N t) ≤ (N:ℝ)^(0.499899:ℝ) := by
  obtain ⟨⟨i,j⟩,hz,ht'⟩ := mem_biUnion.mp ht
  obtain ⟨hi,hj⟩ := mem_product.mp hz
  have hs := (Article169.B76N06.support hn hi hj ht').1
  exact ⟨(mem_powersetCard.mp hs).2, Article169.B76N06.fits hn hs,
    Article169.A77N06.support_dynamic hn hi hj ht'⟩

private theorem degree {t : Finset ℕ} (hn : threshold ≤ N) (ht : t ∈ expanded N) : t.card = 2 := by
  rcases mem_union.mp ht with h|h
  · exact Article169.Next75A17.two h
  · exact (included hn h).1

/-- No supported progression modulus is charged at more than one degree. -/
theorem joint_error (hn : threshold ≤ N) (he : Even N) :
    singleErr N + (wideErr N + tripleErr N) ≤ 1.00000000000001 * A77N10.restErr N := by
  let T := (early N).powersetCard 3
  let U := expanded N ∪ T
  let A := (G19.late N).image fun q ↦ ({q} : Finset ℕ)
  let D := fun t : Finset ℕ ↦ if t.card = 1 then R70A12.wide N (modulus t) else BE07.radius N t
  let up := fun t : Finset ℕ ↦ decide (t.card ≠ 2)
  have hd : Disjoint (expanded N) T := disjoint_left.mpr fun _ hp ht ↦ by
    have h := degree hn hp
    have h' := (mem_powersetCard.mp ht).2
    omega
  have info (t : Finset ℕ) (ht : t ∈ U) :
      0 < t.card ∧ (∃ l, t ∈ eligible N l) ∧
      (modulus t:ℝ) * level N ordinary (BE07.radius N t) ≤ (N:ℝ)^(0.499899:ℝ) := by
    rcases mem_union.mp ht with h|h
    · refine ⟨by rw [degree hn h]; decide,?_⟩
      rcases mem_union.mp h with h|h
      swap
      · exact (included hn h).2
      rcases mem_union.mp h with h|h
      · exact ⟨BD08.fits_some hn h, BE07.support hn h⟩
      obtain ⟨i,hi,hi'⟩ := mem_biUnion.mp h
      have hu : i < 16 := (mem_Ico.mp hi).2.trans (by decide)
      exact ⟨⟨[0,i], BM06.eligible hn hu hi'⟩, BM15.support hn hu hi'⟩
    · obtain ⟨l,_,hl⟩ := Article169.BG17.fits hn h
      exact ⟨by rw [(mem_powersetCard.mp h).2]; decide, ⟨l,hl⟩, BG17.support hn h⟩
  have nd (t : Finset ℕ) (ht : t ∈ U) : t.card ≠ 1 := by
    rcases mem_union.mp ht with h|h
    · rw [degree hn h]; decide
    · rw [(mem_powersetCard.mp h).2]; decide
  have ha : Disjoint A U := disjoint_left.mpr fun t h h' ↦ by
    obtain ⟨q,_,rfl⟩ := mem_image.mp h
    exact nd _ h' (card_singleton _)
  have allInfo (t : Finset ℕ) (ht : t ∈ A ∪ U) :
      0 < t.card ∧ (∃ l, t ∈ eligible N l) ∧
      (modulus t:ℝ) * T04.width N ordinary (D t) ≤ (N:ℝ)^(0.4999:ℝ) ∧
      (modulus t:ℝ) ≤ (N:ℝ)^(0.4999:ℝ) := by
    have hN : (1:ℝ) ≤ N := by exact_mod_cast (show 1 < N from above hn).le
    rcases mem_union.mp ht with h|h
    · obtain ⟨q,hq,rfl⟩ := mem_image.mp h
      refine ⟨by simp, ⟨[Tables.level N q], (BL03.singleton_mem hn (Article169.BE15.level_lt hn hq)).mpr
        (mem_filter.mpr ⟨hq,rfl⟩)⟩, ?_, ?_⟩
      · simpa [D,modulus] using R70A12.supported hn hq
      · rw [show modulus {q} = q by simp [modulus]]
        exact (Prime55.facts hn hq).2.2.2.le.trans (rpow_le_rpow_of_exponent_le hN (by norm_num))
    obtain ⟨hc,he',hu⟩ := info t h
    rw [show D t = BE07.radius N t by simp [D, nd t h]]
    refine ⟨hc,he',width_le hn hu,?_⟩
    have hl : 1 ≤ level N ordinary (BE07.radius N t) :=
      (one_le_rpow hN (by norm_num [ordinary] : 0 ≤ ordinary)).trans (le_max_left _ _)
    exact (le_mul_of_one_le_right (Nat.cast_nonneg _) hl).trans
      (hu.trans (rpow_le_rpow_of_exponent_le hN (by norm_num)))
  have hb (t : Finset ℕ) (_ : t ∈ A ∪ U) :
      |T04.beta (up t) N ordinary (D t)| ≤ 0.00000000000001 := by
    have hv := (T10.density_le hn he (le_refl ordinary)).trans
      (one_div_le_one_div_of_le (by positivity : (0:ℝ) < 10^16)
        (pow_le_pow_right₀ (by norm_num) (by decide : 16 ≤ 10001)))
    exact (Ux06.beta_density hn (by norm_num [ordinary] : 0 < ordinary) _ _).trans
      ((mul_le_mul_of_nonneg_left hv (by norm_num : (0:ℝ) ≤ 2.9)).trans (by norm_num))
  have h := Article169.A77N10.mixed_abs_sum (s := A ∪ U) (D := D) hn (fun t ht ↦ (allInfo t ht).2.2.1)
    (fun t ht ↦ (allInfo t ht).1) (fun t ht ↦ (allInfo t ht).2.1)
    (fun t ht ↦ (allInfo t ht).2.2.2) up (by norm_num) hb
  rw [sum_union ha] at h
  unfold U A at h
  rw [sum_union hd, sum_image (by intro a _ b _ hab; simpa using hab)] at h
  refine le_trans ?_ (h.trans_eq ?_)
  · refine add_le_add (sum_le_sum fun q _ ↦ ?_)
      (add_le_add (sum_le_sum fun t ht ↦ ?_) (sum_le_sum fun t ht ↦ ?_))
    · rw [show up {q} = true by simp [up],show D {q} = R70A12.wide N q by simp [D,modulus],
        show modulus {q} = q by simp [modulus]]
      exact le_rfl
    · rw [show up t = false by simp [up,degree hn ht],
        show D t = BE07.radius N t by simp [D,degree hn ht]]
      exact le_rfl
    · rw [show up t = true by simp [up,(mem_powersetCard.mp ht).2],
        show D t = BE07.radius N t by simp [D,(mem_powersetCard.mp ht).2]]
      exact le_rfl
  · unfold A77N10.restErr
    ring

private def cells : Finset (ℕ × ℕ) := {(1,4),(1,5),(1,6),(2,4),(2,5)}

private theorem cells_le (N : ℕ) :
    pairErr N + (cellErr N 1 4 + cellErr N 1 5 + cellErr N 1 6 + cellErr N 2 4 + cellErr N 2 5) ≤
      wideErr N := by
  have hs : cells ⊆ Article169.A77N06.grid := by decide +kernel
  have hd : Set.PairwiseDisjoint (↑cells) (Article169.A77N06.fibers N) := by
    intro a ha b hb h
    exact Article169.A77N06.unique_cell N (hs ha) (hs hb) h
  have hl : cells.biUnion (Article169.A77N06.fibers N) ⊆ expanded N := by
    intro t ht
    obtain ⟨z,hz,h⟩ := mem_biUnion.mp ht
    exact mem_union_right _ (mem_biUnion.mpr ⟨z,hs hz,h⟩)
  have sep : Disjoint (rows N) (cells.biUnion (Article169.A77N06.fibers N)) := by
    refine disjoint_left.mpr fun t ht hc ↦ ?_
    obtain ⟨⟨i,j⟩,hij,hu⟩ := mem_biUnion.mp hc
    have bounds : ∀ z ∈ cells, 1 ≤ z.1 ∧ 3 ≤ z.2 := by decide
    obtain ⟨hi,hj⟩ := bounds (i,j) hij
    change 1 ≤ i at hi
    change 3 ≤ j at hj
    obtain ⟨⟨p,q⟩,hpq,rfl⟩ := mem_image.mp hu
    obtain ⟨hp,hq⟩ := mem_product.mp hpq
    have h1 : Tables.level N p = i := (mem_filter.mp hp).2
    have h2 : Tables.level N q = j := (mem_filter.mp hq).2
    rcases mem_union.mp ht with h|h
    · have hh : q ∈ early N := (mem_powersetCard.mp h).1 (by simp)
      have hl : Tables.level N q < 3 := (mem_filter.mp hh).2
      omega
    obtain ⟨l,_,h⟩ := mem_biUnion.mp h
    obtain ⟨⟨x,y⟩,hxy,eq⟩ := mem_image.mp h
    have hx : Tables.level N x = 0 := (mem_filter.mp (mem_product.mp (mem_filter.mp hxy).1).1).2
    change ({x,y} : Finset ℕ) = {p,q} at eq
    have hxp : x ∈ ({p,q} : Finset ℕ) := eq ▸ mem_insert_self _ _
    simp only [mem_insert,mem_singleton] at hxp
    rcases hxp with rfl|rfl <;> omega
  have sub : rows N ∪ cells.biUnion (Article169.A77N06.fibers N) ⊆ expanded N :=
    union_subset subset_union_left hl
  have hx := sum_le_sum_of_subset_of_nonneg (f := BG08.loss N (BE07.radius N)) sub
    (fun _ _ _ ↦ abs_nonneg _)
  rw [sum_union sep,sum_biUnion hd] at hx
  change pairErr N + (∑ z ∈ cells, cellErr N z.1 z.2) ≤ wideErr N at hx
  norm_num [cells,sum_insert] at hx
  linarith only [hx]

private theorem cell_nn (N i j : ℕ) : 0 ≤ cellErr N i j := sum_nonneg fun _ _ ↦ abs_nonneg _

private theorem off (hn : threshold ≤ N) (he : Even N)
    (hi : i < 8) (hj : j < 8) (hu : ed (i+1) + ed (j+1) ≤ 0.31)
    (hne : i ≠ j)
    {B : ℚ} (hB : B ≤ rate i j) :
    (B:ℝ) * base N - cellErr N i j ≤ BQ16.cross N i j := by
  rw [Article169.B76N06.cross_eq (hi.trans (by decide)) (hj.trans (by decide)) hne]
  have hm : (B:ℝ) * base N ≤ ∑ t ∈ keys N i j,
      Ideal53.price false N (modulus t) ordinary (BE07.radius N t) (T09.X N) := by
    have h := (Rat.cast_le (K:=ℝ)).mpr hB
    unfold Article169.A77N17.rate at h
    rw [Rat.cast_mul,show ((12.9023388:ℚ):ℝ) = 12.9023388 by norm_num] at h
    refine (mul_le_mul_of_nonneg_right h (Article169.Next75A17.base_pos N he)).trans ?_
    rw [mul_right_comm,Article169.Next75A17.base_id,Article169.BQ16.keys,
      sum_image (Article169.BQ16.inject hne N),sum_product]
    refine (mul_le_mul_of_nonneg_left (Article169.A77N17.rectangle hn hi hj hu) (Article169.R66A14.x0 he)).trans ?_
    unfold Article169.A77N17.pairMass
    rw [mul_sum]
    refine sum_le_sum fun p hp ↦ ?_
    rw [mul_sum]
    exact sum_le_sum fun q hq ↦ Article169.A77N17.pair hn he hi hj hu hne hp hq
  unfold cellErr
  refine (sub_le_sub hm le_rfl).trans ?_
  rw [← sum_sub_distrib]
  refine sum_le_sum fun t _ ↦ le_trans ?_
    (Test53.tests hn he (by norm_num [ordinary] : 0 < ordinary) (modulus t) (BE07.radius N t)).1
  rw [BG08.loss,sub_le_comm,abs_sub_comm]
  exact le_abs_self _

private theorem num14 : 0.074542406993 ≤ rate 1 4 := by decide +kernel

private theorem mix14 (hn : threshold ≤ N) (he : Even N) :
    0.074542406993 * base N - cellErr N 1 4 ≤ BQ16.cross N 1 4 := by
  rw [show (0.074542406993:ℝ) = ((0.074542406993:ℚ):ℝ) by norm_num]
  exact off (i := 1) (j := 4) hn he (by decide) (by decide) (by decide +kernel) (by decide) num14

private theorem num15 : 0.103512398589 ≤ rate 1 5 := by decide +kernel

private theorem mix15 (hn : threshold ≤ N) (he : Even N) :
    0.103512398589 * base N - cellErr N 1 5 ≤ BQ16.cross N 1 5 := by
  rw [show (0.103512398589:ℝ) = ((0.103512398589:ℚ):ℝ) by norm_num]
  exact off (i := 1) (j := 5) hn he (by decide) (by decide) (by decide +kernel) (by decide) num15

private theorem num16 : 0.086142988630 ≤ rate 1 6 := by decide +kernel

private theorem mix16 (hn : threshold ≤ N) (he : Even N) :
    0.086142988630 * base N - cellErr N 1 6 ≤ BQ16.cross N 1 6 := by
  rw [show (0.086142988630:ℝ) = ((0.086142988630:ℚ):ℝ) by norm_num]
  exact off (i := 1) (j := 6) hn he (by decide) (by decide) (by decide +kernel) (by decide) num16

private theorem num24 : 0.059616487146 ≤ rate 2 4 := by decide +kernel

private theorem mix24 (hn : threshold ≤ N) (he : Even N) :
    0.059616487146 * base N - cellErr N 2 4 ≤ BQ16.cross N 2 4 := by
  rw [show (0.059616487146:ℝ) = ((0.059616487146:ℚ):ℝ) by norm_num]
  exact off (i := 2) (j := 4) hn he (by decide) (by decide) (by decide +kernel) (by decide) num24

private theorem num25 : 0.078102004169 ≤ rate 2 5 := by decide +kernel

private theorem mix25 (hn : threshold ≤ N) (he : Even N) :
    0.078102004169 * base N - cellErr N 2 5 ≤ BQ16.cross N 2 5 := by
  rw [show (0.078102004169:ℝ) = ((0.078102004169:ℚ):ℝ) by norm_num]
  exact off (i := 2) (j := 5) hn he (by decide) (by decide) (by decide +kernel) (by decide) num25

end Mixed
#print axioms joint_error

section Prices

open private Article169.R70A16.code Article169.R70A16.loss from R70A16
open Filter Real
open A78N17 (price00 plus00 plus_nonneg root_lower)
open private Article169.Next75A17.fee from Next75A17

open private Article169.Next75A17.base Article169.Next75A17.base_id Article169.Next75A17.full
  Article169.Next75A17.together from Next75A17
open private Article169.A77N17.new01 Article169.A77N17.new02
  Article169.A77N17.new11 Article169.A77N17.new12 Article169.A77N17.new22 from A77N17
open Next75A17 (pairErr tripleErr pureErr cap)
open B76N17 (singleErr)
set_option maxHeartbeats 70000000
open private Article169.Side75A17.side_explicit_local Article169.Side75A17.tri01_local
  Article169.Side75A17.tri10_local Article169.Side75A17.cube1_local Article169.Side75A17.tri12_local
  Article169.Side75A17.tri20_local Article169.Side75A17.tri21_local from Side75A17

open A79N17 (singleCredit singleCredit_nonneg single_price pairCredit pairCredit_nonneg)
open private Article169.A78N06.block_cross from A78N06
open private Article169.A77N17.new04 Article169.A77N17.new05
  Article169.A77N17.new06 Article169.A77N17.new07 from A77N17

private theorem reserve_price (hn : threshold ≤ N) (he : Even N) :
    3.02229560344013884999 * Article169.Next75A17.base N -
      (1.34846 * Article169.Next75A17.fee N 14 +
       2.3961286 * Article169.Next75A17.fee N 15 +
       5.0943396 * Article169.Next75A17.fee N 16 +
       4.8490566 * Article169.Next75A17.fee N 17 +
       1.6186348 * cellErr N 1 4 +
       4.9081448 * cellErr N 1 5 +
       4.8113048 * cellErr N 1 6 +
       0.9732488 * cellErr N 2 4 +
       2.1090648 * cellErr N 2 5) ≤ reserve N := by
  unfold reserve
  rw [← Article169.A78N06.block_cross (by decide : 4 ∈ Ico 3 12),
      ← Article169.A78N06.block_cross (by decide : 5 ∈ Ico 3 12),
      ← Article169.A78N06.block_cross (by decide : 6 ∈ Ico 3 12),
      ← Article169.A78N06.block_cross (by decide : 7 ∈ Ico 3 12)]
  linarith only [Article169.A77N17.new04 hn he,Article169.A77N17.new05 hn he,
    Article169.A77N17.new06 hn he,Article169.A77N17.new07 hn he,
    mix14 hn he,mix15 hn he,mix16 hn he,mix24 hn he,mix25 hn he]

/-- The five extra cells have no overlap with any previously charged pair.
The 04 and 05 coefficients have decreased. Return these fees as well. -/
def extraCredit (N : ℕ) :=
    11.6603773 * (wideErr N - pairErr N) +
    0.4886022 * Article169.Next75A17.fee N 14 +
    1.8346002 * Article169.Next75A17.fee N 15 -
      (1.6186348 * cellErr N 1 4 +
       4.9081448 * cellErr N 1 5 +
       4.8113048 * cellErr N 1 6 +
       0.9732488 * cellErr N 2 4 +
       2.1090648 * cellErr N 2 5)

theorem extraCredit_nonneg (N : ℕ) : 0 ≤ extraCredit N := by
  have hf (i : ℕ) : 0 ≤ Article169.Next75A17.fee N i := sum_nonneg fun _ _ ↦ abs_nonneg _
  unfold extraCredit
  linarith only [cells_le N,hf 14,hf 15,cell_nn N 1 4,cell_nn N 1 5,
    cell_nn N 1 6,cell_nn N 2 4,cell_nn N 2 5]

private theorem price_point (k : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    3.9669713 * (if 4 ≤ k ∧ k ≤ 6 then x else 0) +
    6.7082813 * (if k = 6 then x else 0) + 12.9941009 * (if k = 9 then x else 0) +
    9.3342523 * (if k = 3 then x else 0) + 1.8891568 * (if k = 1 then x else 0) +
    7.4307313 * (if k = 8 then x else 0) + 3.9562608 * (if k = 2 then x else 0)
      ≤ 12.9941009 * x := by
  by_cases hk : k ≤ 9
  · interval_cases k <;> norm_num <;> linarith only [hx]
  · simp only [ite_eq_right (by omega : ¬ (4 ≤ k ∧ k ≤ 6)),
      ite_eq_right (by omega : k ≠ 6),ite_eq_right (by omega : k ≠ 9),
      ite_eq_right (by omega : k ≠ 3),ite_eq_right (by omega : k ≠ 1),
      ite_eq_right (by omega : k ≠ 8),ite_eq_right (by omega : k ≠ 2)]
    linarith only [hx]

private theorem local_loss (N : ℕ) :
    3.9669713 * Article169.R70A16.loss N (fun k ↦ 4 ≤ k ∧ k ≤ 6) +
    6.7082813 * Article169.R70A16.loss N (fun k ↦ k = 6) + 12.9941009 * Article169.R70A16.loss N (fun k ↦ k = 9) +
    9.3342523 * Article169.R70A16.loss N (fun k ↦ k = 3) + 1.8891568 * Article169.R70A16.loss N (fun k ↦ k = 1) +
    7.4307313 * Article169.R70A16.loss N (fun k ↦ k = 8) + 3.9562608 * Article169.R70A16.loss N (fun k ↦ k = 2) +
    12.9941009 * pureErr N ≤ 12.9941009 * tripleErr N := by
  simp only [pureErr, Article169.R70A16.loss, tripleErr, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun t _ ↦ ?_
  by_cases hc : Article169.R70A16.code N t = 12
  · rw [hc]
    norm_num
  · rw [ite_eq_right hc, mul_zero, add_zero]
    exact price_point _ _ (abs_nonneg _)

def splitSaving (N : ℕ) :=
  16.7207187 * (Next75A17.cap N - Base58.triples N + pureErr N) +
  3.7266178 * (tripleErr N - pureErr N)

theorem splitSaving_nonneg (hn : threshold ≤ N) (he : Even N) : 0 ≤ splitSaving N := by
  obtain ⟨h,h'⟩ := Next75A17.pure_bounds hn he
  unfold splitSaving
  linarith only [h',(le_max_right _ _).trans h]

private theorem shared (hn : threshold ≤ N) (he : Even N) :
    11.666134282295408965730400000 * Article169.Next75A17.base N +
      (12.638990271064313449029653056 / 3) * (T09.X N * Q11.density (small N ordinary)) +
      5.3207547 * Third58.refund N + singleCredit N + pairCredit N + extraCredit N +
      4.8155187 * A78N06.tripleSlack N + 23.3207546 * plus00 N + 18 * R70A12.markedErr N - 14.8301887 * singleErr N +
      16.7207187 * (Next75A17.cap N - Base58.triples N) + 12.9941009 * pureErr N -
      18.00000000000018 * totalErr N - 11.6603773 * wideErr N - 17.8096196 * tripleErr N ≤ Budget64.S N := by
  have h00 : 0.01651472386280223624 * (T09.X N * Q11.density (small N ordinary)) + 2 * plus00 N -
      Article169.Next75A17.fee N 0 ≤ ∑ p ∈ V20.survivors N, ((Anchor57.start N p).card.choose 2 : ℝ) :=
    price00 hn he
  unfold Next75A17.cap Budget64.S extraCredit A79N17.pairCredit A78N06.tripleSlack
  rw [← BP16.ledger hn, R64A01.price hn]
  linarith only [moments hn, reserve_price hn he, h00,
    Article169.A77N17.new01 hn he, Article169.A77N17.new02 hn he,
    Article169.A77N17.new11 hn he, Article169.A77N17.new12 hn he, Article169.A77N17.new22 hn he,
    Article169.Side75A17.side_explicit_local hn he, Article169.Side75A17.tri01_local hn he, Article169.Side75A17.tri10_local hn he,
    Article169.Side75A17.cube1_local hn he, Article169.Side75A17.tri12_local hn he, Article169.Side75A17.tri20_local hn he, Article169.Side75A17.tri21_local hn he,
    root_lower hn he, single_price hn he, Article169.Next75A17.full hn he,
    local_loss N]

/-- The separate charges expose both actual errors and the pure-triple credit. -/
theorem directional (hn : threshold ≤ N) (he : Even N) :
    66.023646478620453540 * (H N + 0.999999999999 * (H N / log N)) +
      5.3207547 * Third58.refund N + singleCredit N + pairCredit N + extraCredit N +
      4.8155187 * A78N06.tripleSlack N + 23.3207546 * plus00 N + 18 * R70A12.markedErr N - 14.8301887 * singleErr N +
      16.7207187 * (Next75A17.cap N - Base58.triples N) + 12.9941009 * pureErr N -
      18.00000000000018 * totalErr N - 11.6603773 * wideErr N - 17.8096196 * tripleErr N ≤ Budget64.S N := by
  have h := shared hn he
  have hid := Article169.Next75A17.base_id N
  linarith only [h, hid, R71A08.base_tight hn he, P13.hpos (above hn),
    div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)]

/-- The signed 190-row lower bound with the enlarged pair support. -/
theorem sieve_signed (hn : threshold ≤ N) (he : Even N) :
    66.023646478620453540 * (H N + 0.999999999999 * (H N / Real.log N)) +
      5.3207547 * Third58.refund N + singleCredit N + pairCredit N + extraCredit N +
      4.8155187 * A78N06.tripleSlack N + 23.3207546 * plus00 N + splitSaving N +
      9.8758601 * wideErr N + 6.7060487 * singleErr N +
      21.536237400000215362374 * A77N10.windowErr N -
      18.00000000000018 * totalErr N - 3.536237400000215362374 * R70A12.markedErr N ≤
      Budget64.S N := by
  unfold splitSaving
  linarith only [directional hn he,joint_error hn he,A77N10.partition N]

theorem floor_bound (hn : threshold ≤ N) (he : Even N) :
    66.023646478620453540 * H N - 21.536237400000395362374 * totalErr N ≤ Budget64.S N := by
  have hf : 0 ≤ Third58.refund N := sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  have hp : 0 ≤ wideErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  have hs : 0 ≤ singleErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  linarith only [sieve_signed hn he, R70A12.marked_le N, hf,hp,hs, singleCredit_nonneg N, plus_nonneg N,
    pairCredit_nonneg N,extraCredit_nonneg N,A78N06.tripleSlack_nonneg hn he,splitSaving_nonneg hn he,
    A77N10.window_nonneg N,div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)]

theorem sieve_lower (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    66.023646478620453539 * H N < Budget64.S N := by
  linarith only [floor_bound hn he,Band55.small_error hn hb,P13.hpos (above hn)]

theorem eventual : ∀ᶠ N : ℕ in atTop, Even N →
    66.023646478620453539 * H N < Budget64.S N ∧
    Joint.Pooled N 1.573486266181120033 ∧ Budget64.rowFee N ≤ 1.573486266181120033 ∧
    Joint.Pooled N 1.699998 := by
  filter_upwards [Prefix54.eventual,eventually_ge_atTop threshold] with N hb hn he
  have hp := P13.hpos (above hn)
  have hs := sieve_lower hn he hb
  have hj : Joint.Pooled N 1.573486266181120033 := by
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
  pairCredit N + extraCredit N + 4.8155187 * A78N06.tripleSlack N + splitSaving N +
  5.3207547 * Third58.refund N + singleCredit N + 23.3207546 * A78N17.plus00 N +
    9.8758601 * wideErr N + 6.7060487 * singleErr N +
    21.536237400000215362374 * A77N10.windowErr N

theorem returned_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ returned N := by
  have hf : 0 ≤ Third58.refund N := sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  have hp : 0 ≤ wideErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  have hs : 0 ≤ singleErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  have h := A78N17.plus_nonneg N
  have ht := A77N10.window_nonneg N
  have hc := singleCredit_nonneg N
  have hd := pairCredit_nonneg N
  have he0 := extraCredit_nonneg N
  have he1 := A78N06.tripleSlack_nonneg hn he
  have he2 := splitSaving_nonneg hn he
  unfold returned
  positivity

/-- Explicit at the article threshold, without an effective prefix assumption. -/
theorem pooled_signed (hn : threshold ≤ N) (he : Even N) :
    Joint.Pooled N (1.573486266181120033 +
      (18.00000000000018 * totalErr N + 3.536237400000215362374 * R70A12.markedErr N -
        66.023646478554 * (H N / Real.log N) - returned N) / (18 * H N)) := by
  apply (Budget64.exact_rows hn _).mpr
  have hp := P13.hpos (above hn)
  have hs := sieve_signed hn he
  unfold Budget64.rowFee R returned
  have hl := div_nonneg hp.le (log_natCast_nonneg N)
  generalize H N / log N = L at hl hs ⊢
  field_simp
  linarith only [hs,hp,hl]

theorem pooled (hn : threshold ≤ N) (he : Even N)
    (h : 18.00000000000018 * totalErr N + 3.536237400000215362374 * R70A12.markedErr N ≤
      2.277211208739839424 * H N + 66.023646478554 * (H N / Real.log N) + returned N) :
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
    (h : totalErr N ≤ 0.105738582206555617 * H N) : Joint.Pooled N 1.699998 := by
  refine ⟨(small N ordinary).card, ?_⟩
  rw [Joint.full_lower]
  have hs := floor_bound hn he
  unfold Budget64.S at hs
  unfold R
  linarith only [hs,h,P13.hpos (above hn)]

/-- A finite sufficient bound for the smaller row fee. -/
theorem below_160 (hn : threshold ≤ N) (he : Even N)
    (h : totalErr N ≤ 0.022160194460887149 * H N) :
    Joint.Pooled N 1.60 ∧ Budget64.rowFee N < 1.60 := by
  have hp := P13.hpos (above hn)
  have hs : Budget64.rowFee N < 1.60 := by
    unfold Budget64.rowFee R
    rw [div_lt_iff₀ (by norm_num),sub_lt_comm,lt_div_iff₀ hp]
    linarith only [floor_bound hn he,h,hp]
  exact ⟨(Budget64.exact_rows hn _).mpr hs.le,hs⟩

theorem pooled_of_grid (hn : threshold ≤ N) (he : Even N)
    (h : A78N12.residual N ≤ 0.091248711206555617 * H N) :
    Joint.Pooled N 1.699998 ∧ Budget64.rowFee N ≤ 1.699998 := by
  have hp := pooled_of_error hn he (by linarith only [A78N12.total hn he,h])
  exact ⟨hp,(Budget64.exact_rows hn _).mp hp⟩

#print axioms reserve_price
#print axioms extraCredit_nonneg
#print axioms floor_bound
#print axioms pooled_signed
#print axioms pooled
#print axioms pooled_of_grid

/-- Uniform affine row-fee bound in the normalized maximum over the
actual R79 sample points. No estimate on these samples is assumed. -/
theorem sampled (hn : threshold ≤ N) (he : Even N) :
    Joint.Pooled N (1.574634865509120054 + 1.812752960263366612 * A79N09.normal N) := by
  refine ⟨(small N ordinary).card, ?_⟩
  rw [Joint.full_lower]
  have hs := floor_bound hn he
  unfold Budget64.S at hs
  unfold R
  have hp := P13.hpos (above hn)
  linarith only [hs,hp,A79N09.normal_total hn he,mul_nonneg (A79N09.normal_nn N) hp.le]

#print axioms sampled
#print axioms below_160
end Prices

end Article169.A80N17
