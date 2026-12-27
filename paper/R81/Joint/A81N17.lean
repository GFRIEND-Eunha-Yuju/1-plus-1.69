import Close80
import Correct80
import A80N17

/-! Co-price the third-order refund and the (0,0) moment before
subtracting four squares of affine functions on each early fibre.
The additional nine mixed rectangles all use the same progression loss. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 240000000
open scoped Classical
namespace Article169.A81N17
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
  hit 13088670 [0,4] v +
  hit 21603586 [0,5] v +
  hit 49716494 [0,6] v +
  hit 49247209 [0,7] v +
  hit 16937848 [1,4] v +
  hit 50935248 [1,5] v +
  hit 46093848 [1,6] v +
  hit 17549265 [2,4] v +
  hit 32820348 [2,5] v +
  hit 44348648 [1,7] v +
  hit 22521048 [2,6] v +
  hit 42909048 [0,8] v +
  hit 42289848 [1,8] v +
  hit 3826308 [1,3] v +
  hit 4617648 [2,3] v +
  hit 41118048 [0,9] v +
  hit 45800748 [1,9] v +
  hit 38355848 [0,10] v
private def leftPair (v : List ℕ) := Article169.BP16.pair v - hold v
local notation "pair" => leftPair
local notation "mix" => Article169.BP16.mix
private def single (u y : List ℕ) := mix pair 1 u y + mix cf 2 u y
local notation "pen" => Article169.BP16.pen
local notation "cap" => tailCap
private def tailPair (u y : List ℕ) :=
  pair y + mix cf 1 u y - (cap u - 2) * pen y

def gain (e z x y : ℕ) : ℤ :=
  157468820 * (z.choose 2 : ℤ) + 158540880 * (z : ℤ) * x + 155507861 * (z : ℤ) * y +
  207169813 * (x.choose 2 : ℤ) + 98490564 * (x : ℤ) * y + 94572329 * (y.choose 2 : ℤ) -
  53881809 * (e.choose 3:ℤ) - 42311713 * (z:ℤ) * ((e-z).choose 2:ℤ) -
  72686639 * (z.choose 3:ℤ) - 55865213 * (z:ℤ) * (x.choose 2:ℤ) -
  122101089 * (x:ℤ) * (z.choose 2:ℤ) - 95248323 * (x.choose 3:ℤ) -
  21924568 * (x:ℤ) * (y.choose 2:ℤ) - 74314713 * (y:ℤ) * (z.choose 2:ℤ) -
  42627348 * (y:ℤ) * (x.choose 2:ℤ) -
  53207547 * ((z-1).choose 3:ℤ)

private def target (u : List ℕ) := gain u.length (u.count 0) (u.count 1) (u.count 2)

-- Intercept and slopes for 3 through 9, with 10 through 15 pooled.
private def forms1 (u : List ℕ) : List ℤ × List ℤ :=
  if u == [0,0,0] then ([-10784, 1091, 577, 508, 2985, 2628, 2247, 2249, 2072], [37, 2154, 1323, -2873, -386, -34, 66, -107, 38]) else
  if u == [0,0,1] then ([-10240, -1, -2, 2, 2926, 2476, 2025, 1913, 0], [0, 1869, 180, -2010, 2, -1, -1, 1, 0]) else
  if u == [0,0,2] then ([-3598, 0, 0, 0, 2427, 0, 0, 0, 0], []) else
  if u == [0,1,1] then ([-9085, 0, 0, 1656, 3240, 2567, 1871, 1773, 252], [-588, 0, 0, -2296, -855, 323, 98, 128, -54]) else
  if u == [0,1,2] then ([-3687, 0, 0, 0, 2488, 0, 0, 0, 0], []) else
  if u == [1,1,1] then ([-8403, 0, 0, 4209, 2584, 2563, 1280, 1061, 0], []) else
  if u == [1,1,2] then ([6438, 0, 0, -2334, -4265, 0, 0, 0, 0], []) else
  if u == [0,0,0,0] then ([-7097, -205, 598, 4933, 3403, 2655, 0, 0, 0], [1015, -1373, -571, 1710, 550, -1144, 0, 0, 0]) else
  if u == [0,0,0,1] then ([-6254, 461, 1114, 1614, 3229, 2173, 0, 0, 0], [74, -1658, -1074, 2220, -154, -306, 0, 0, 0]) else
  if u == [0,0,0,2] then ([-9872, 3504, 2374, 169, 3399, 2486, 0, 0, 0], [434, 396, 111, -1371, -557, 1914, 0, 0, 0]) else
  if u == [0,0,1,1] then ([-11098, 2362, 2773, 2788, 3567, 2642, 2906, 1982, 0], [39, 2466, 221, -2211, 11, 17, 18, 13, 0]) else
  if u == [0,0,1,2] then ([-12868, 3012, 3572, 2948, 3437, 2046, 1442, 4140, 0], [609, -976, 163, 927, -274, 135, -2447, 2817, 0]) else
  if u == [0,0,2,2] then ([-3405, 0, 0, 0, 2367, 0, 0, 0, 0], []) else
  if u == [0,1,1,1] then ([-10448, 210, 2177, 4014, 3580, 2639, 977, 1425, 0], [-3, -1057, 120, 670, -774, -19, -1110, 805, 0]) else
  if u == [0,1,1,2] then ([13448, -3171, -3333, -3322, -3445, -4896, -3222, -253, 0], [31, -240, 87, -511, -27, -970, 2321, -198, 0]) else
  if u == [0,1,2,2] then ([-7303, 849, 665, 4068, 3859, 0, 0, 0, 0], [80, 1339, 117, 816, -1024, 0, 0, 0, 0]) else
  if u == [1,1,1,1] then ([-16939, 2198, 2807, 4449, 3195, 4025, 1689, 1602, 0], []) else
  if u == [1,1,1,2] then ([-13379, 2582, 2172, 4411, 2986, 2190, 0, 0, 0], []) else
  if u == [1,1,2,2] then ([-9270, 363, 826, 4140, 1516, 0, 0, 0, 0], []) else
  if u == [1,2,2,2] then ([-5587, 0, 0, 3884, 0, 0, 0, 0, 0], []) else
  if u == [2,2,2,2] then ([-2734, 0, 0, 1958, 0, 0, 0, 0, 0], []) else
  if u == [0,0,0,0,0] then ([0, 2269, 0, -2269, 0, 0, 0, 0, 0], []) else
  if u == [0,1,1,1,2] then ([-4324, 0, 0, 3097, 0, 0, 0, 0, 0], []) else
  if u == [0,1,1,2,2] then ([-10780, 1432, 3042, 3643, 2465, 0, 0, 0, 0], []) else
  if u == [0,1,2,2,2] then ([-11313, 2986, 4136, 4109, 1742, 0, 0, 0, 0], []) else
  if u == [1,1,1,1,2] then ([-8244, 0, 0, 3714, 0, 0, 0, 0, 0], []) else
  if u == [1,1,1,2,2] then ([13353, -2143, -4286, -4451, -6924, 0, 0, 0, 0], []) else
  if u == [1,1,2,2,2] then ([-13343, 3003, 2837, 4449, 1713, 0, 0, 0, 0], []) else
  if u == [1,2,2,2,2] then ([-12698, 2918, 5093, 4233, 81, 0, 0, 0, 0], []) else
  if u == [2,2,2,2,2] then ([-12395, 3601, 4598, 4451, 0, 0, 0, 0, 0], [3, -2589, 2023, 12, 0, 0, 0, 0, 0]) else
  if u == [2,2,2,2,2,2] then ([7906, 0, -5456, -5679, 0, 0, 0, 0, 0], []) else
  if u == [2,2,2,2,2,2,2] then ([-14494, 0, 6137, 7457, 0, 0, 0, 0, 0], []) else
  ([], [])
private def a1 (u : List ℕ) : ℤ := (forms1 u).1.getD 0 0
private def f1 (u : List ℕ) (i : ℕ) : ℤ := (forms1 u).1.getD (min (i-2) 8) 0
private def a2 (u : List ℕ) : ℤ := (forms1 u).2.getD 0 0
private def f2 (u : List ℕ) (i : ℕ) : ℤ := (forms1 u).2.getD (min (i-2) 8) 0
private def forms3 (u : List ℕ) : List ℤ × List ℤ :=
  if u == [0,0,0] then ([483, -49, 203, -206, 1634, 153, -396, 842, -499], [82, 635, 548, 755, -365, -217, 112, 671, -291]) else
  if u == [0,0,1] then ([-2, 318, -702, 233, -8, 3, 4, -5, 0], []) else
  if u == [0,1,1] then ([249, 0, 0, -597, 1302, -242, -136, -79, 180], [-75, 0, 0, 21, -136, -206, 10, 6, 890]) else
  if u == [0,0,0,0] then ([-369, 245, -221, -119, -3, -691, 0, 0, 0], []) else
  if u == [0,0,0,2] then ([20, 494, 525, -1300, 22, -1062, 0, 0, 0], [125, -200, 548, 85, 124, 79, 0, 0, 0]) else
  if u == [0,0,1,2] then ([149, 800, -550, -1002, -4, -142, 435, 992, 0], [-199, 513, -97, -594, -31, 762, -1002, -489, 0]) else
  if u == [0,1,1,1] then ([157, -831, 571, 474, -124, -53, 566, -909, 0], [145, -284, -360, 150, 454, -77, 115, 151, 0]) else
  if u == [0,1,1,2] then ([398, 120, -153, -823, -113, 1516, 413, -600, 0], [284, -371, -57, 1146, -93, 222, 245, -696, 0]) else
  if u == [0,1,2,2] then ([16, -727, 1419, 397, -472, 0, 0, 0, 0], []) else
  ([], [])
private def a3 (u : List ℕ) : ℤ := (forms3 u).1.getD 0 0
private def f3 (u : List ℕ) (i : ℕ) : ℤ := (forms3 u).1.getD (min (i-2) 8) 0
private def a4 (u : List ℕ) : ℤ := (forms3 u).2.getD 0 0
private def f4 (u : List ℕ) (i : ℕ) : ℤ := (forms3 u).2.getD (min (i-2) 8) 0
private def bias (a : ℤ) (f : ℕ → ℤ) : List ℕ → ℤ
  | [i] => (2 * a * f i + f i * f i)
  | _ => 0
private def interaction (f : ℕ → ℤ) : List ℕ → ℤ
  | [i,j] => 2 * f i * f j
  | _ => 0
private def s1 (u y : List ℕ) :=
  single u y - (bias (a1 u) (f1 u) y + bias (a2 u) (f2 u) y + bias (a3 u) (f3 u) y + bias (a4 u) (f4 u) y)
private def s2 (u y : List ℕ) :=
  tailPair u y - (interaction (f1 u) y + interaction (f2 u) y + interaction (f3 u) y + interaction (f4 u) y)
local notation "one" => s1
local notation "two" => s2

private def base (u : List ℕ) :=
  P pair 2 u + P cf 3 u + P cf 4 u - target u - (a1 u)^2 - (a2 u)^2 - (a3 u)^2 - (a4 u)^2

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
  rw [sd,sd,ha,hb,base,sa,sa,sa,sa,sa,sa] at h
  rw [Article169.BP16.split2, Article169.BP16.split3]
  linarith only [h,hq,Article169.BP16.late t (fun i h ↦ (hi i h).1),
    mul_le_mul_of_nonneg_right hl hp,square (a1 u) (f1 u) t,
    sq_nonneg (a1 u + (t.map (f1 u)).sum),square (a2 u) (f2 u) t,
    sq_nonneg (a2 u + (t.map (f2 u)).sum),square (a3 u) (f3 u) t,
    sq_nonneg (a3 u + (t.map (f3 u)).sum),square (a4 u) (f4 u) t,
    sq_nonneg (a4 u + (t.map (f4 u)).sum)]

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
  1.308867 * BQ16.cross N 0 4 +
  2.1603586 * BQ16.cross N 0 5 +
  4.9716494 * BQ16.cross N 0 6 +
  4.9247209 * BQ16.cross N 0 7 +
  1.6937848 * BQ16.cross N 1 4 +
  5.0935248 * BQ16.cross N 1 5 +
  4.6093848 * BQ16.cross N 1 6 +
  1.7549265 * BQ16.cross N 2 4 +
  3.2820348 * BQ16.cross N 2 5 +
  4.4348648 * BQ16.cross N 1 7 +
  2.2521048 * BQ16.cross N 2 6 +
  4.2909048 * BQ16.cross N 0 8 +
  4.2289848 * BQ16.cross N 1 8 +
  0.3826308 * BQ16.cross N 1 3 +
  0.4617648 * BQ16.cross N 2 3 +
  4.1118048 * BQ16.cross N 0 9 +
  4.5800748 * BQ16.cross N 1 9 +
  3.8355848 * BQ16.cross N 0 10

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
    pc 2 5 (by decide) (by decide),
    pc 1 7 (by decide) (by decide),
    pc 2 6 (by decide) (by decide),
    pc 0 8 (by decide) (by decide),
    pc 1 8 (by decide) (by decide),
    pc 1 3 (by decide) (by decide),
    pc 2 3 (by decide) (by decide),
    pc 0 9 (by decide) (by decide),
    pc 1 9 (by decide) (by decide),
    pc 0 10 (by decide) (by decide)]
  push_cast
  ring

open BQ16

open Fine66

/-- Transpose the survivor bound without replacing any prime sum by an average. -/
theorem moments (hn : threshold ≤ N) :
    15.746882 * (∑ p ∈ V20.survivors N, ((Anchor57.start N p).card.choose 2 : ℝ)) +
      15.8540880 * cross N 0 1 + 15.5507861 * cross N 0 2 +
      20.7169813 * diag N 1 + 9.8490564 * cross N 1 2 + 9.4572329 * diag N 2 -
      5.3881809 * (∑ p ∈ V20.survivors N, ((Duo55.hits (V20.low N (N-p))).choose 3 : ℝ)) -
      4.2311713 * BQ14.sideTriples N - 7.2686639 * Base58.triples N -
      5.5865213 * tri N 0 1 - 12.2101089 * tri N 1 0 -
      9.5248323 * cube N 1 - 2.1924568 * tri N 1 2 -
      7.4314713 * tri N 2 0 - 4.2627348 * tri N 2 1 + reserve N - 5.3207547 * Third58.refund N ≤ BP16.refund N := by
  rw [reserve_eq N]
  simp only [BQ16.diag,BQ16.cross,Base58.triples,Third58.refund,tri,cube,BQ14.sideTriples,BP16.refund,mul_sum,← sum_add_distrib,← sum_sub_distrib]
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


/-! The enlarged grid reaches band 10. The largest upper endpoint sum
used is 0.32475, so throughout these rectangles s exceeds 2.005. -/
section Mixed
open A80N17 (wideErr)
open Next75A17 (rows pairErr tripleErr)
open private Article169.A80N17.expanded Article169.A80N17.cellErr
  Article169.A80N17.mix14 Article169.A80N17.mix15 Article169.A80N17.mix16
  Article169.A80N17.mix24 Article169.A80N17.mix25 from A80N17
open private Article169.B76N06.cross_eq from B76N06
local notation "cellErr" => Article169.A80N17.cellErr
local notation "expanded" => Article169.A80N17.expanded
open Duo55 GoldbachBelowTwo.Sieve
open private Article169.R66A14.edge Article169.R66A14.vertex Article169.R66A14.chord
  Article169.R66A14.certified Article169.R66A14.level Article169.R66A14.ps
  Article169.R66A14.range_gap Article169.R66A14.width Article169.R66A14.gap
  Article169.R66A14.x0 Article169.R66A14.ap Article169.R66A14.X from R66A14
open private Article169.BQ11.poly Article169.BQ11.poly_le Article169.BQ11.product_eq
  Article169.BQ11.early from Route60.Q11
open private Article169.R66A03.moment Article169.R66A03.block from R66A03
open private Article169.BP08.eps_le from Route59.P08
attribute [local irreducible] Mertens52.eps
variable {k l : ℕ} {a b x y : ℝ}

local notation "ed" => Article169.R66A14.edge
local notation "bl" => Article169.R66A03.block
local notation "X" => Article169.R66A14.X
local notation "sz" => V04.size

private def steps : ℕ := 8
private def pt (i k : ℕ) : ℚ := ed i + (ed (i+1) - ed i) * k / steps
private def weights (i k : ℕ) : ℕ × ℕ :=
  (([[(12793541041, 12685347716), (12474347621, 12371464068), (12170694488, 12072739178), (11881473626, 11788100840), (11605680042, 11516575513), (11342399855, 11257277431), (11090800248, 11009398881), (10850120758, 10772201709)],
    [(8581713711, 8532897005), (8436905129, 8389717578), (8296902598, 8251263894), (8161470684, 8117305856), (8030389186, 7987627966), (7903451806, 7862028301), (7780465038, 7740317491), (7661247318, 7622317634)],
    [(7804475141, 7764080096), (7684526178, 7645360131), (7568208447, 7530216263), (7455359609, 7418489212), (7345826677, 7310029199), (7239465655, 7204694950), (7136140813, 7102353174), (7035723798, 7002878307)],
    [(3823881302, 3814160689), (3794859067, 3785285185), (3766274017, 3756843647), (3738116316, 3728826396), (3710376612, 3701223849), (3683045532, 3674026999), (3656114115, 3647226965), (3629573736, 3620815048)],
    [(3930143216, 3919875287), (3899492017, 3889383359), (3869315151, 3859362218), (3839601798, 3829800939), (3810341339, 3800689057), (3781523334, 3772016564), (3753138162, 3743773250), (3725175787, 3715949905)],
    [(6152635011, 6127502933), (6077844807, 6053318923), (6004851162, 5980909581), (5933589885, 5910212200), (5864000157, 5841166647), (5796023911, 5773715634), (5729605515, 5707804713), (5664692166, 5643381590)],
    [(6344917893, 6318193589), (6265410174, 6239350046), (6187870344, 6162450092), (6112226349, 6087422621), (6038409523, 6014200040), (5966354379, 5942718067), (5895998581, 5872915379), (5827282705, 5804733495)],
    [(3922551061, 3912322260), (3892017665, 3881947316), (3861955966, 3852040378), (3832355046, 3822590783), (3803204474, 3793588038), (3774494001, 3765022098), (3746213755, 3736883149), (3718354172, 3709161654)],
    [(939407285, 938827724), (937645731, 937068124), (935890442, 935315436), (934141828, 933569177), (932400006, 931829157), (930664801, 930095478), (928935747, 928368533), (927212624, 926648470)],
    [(1023887229, 1023196390), (1021794768, 1021106859), (1019710855, 1019025832), (1017635478, 1016953217), (1015568702, 1014888846), (1013510180, 1012832963), (1011459648, 1010785730), (1009417922, 1008746232)],
    [(5639427277, 5618305927), (5576529975, 5555876261), (5515020196, 5494818788), (5454852543, 5435088743), (5395983551, 5376643314), (5338371590, 5319441532), (5281976949, 5263443995), (5226761350, 5208613168)]] :
    List (List (ℕ × ℕ))).getD i []).getD k (0,0)
private def wl (i k : ℕ) : ℚ := (weights i k).1 / (10^12:ℚ)
private def wr (i k : ℕ) : ℚ := (weights i k).2 / (10^12:ℚ)
private def wt (i k : ℕ) := wl i k + if k = 0 then 0 else wr i (k-1)
private def coeff (a b : ℚ) : ℚ :=
  let s := (0.499899 - (a+b))*11.49
  (⌊3.5621448359457 * Article169.BQ11.poly s / s * 10^10⌋ - 1 : ℤ) / (10^10:ℚ)
private def quad (i : ℕ) (f : ℚ → ℚ) := ∑ k ∈ range (steps+1), wt i k * f (pt i k)
private def rate (i j : ℕ) := 12.9023388 * quad i (fun a ↦ quad j (coeff a))
private theorem geometry : ∀ i ∈ range 11, pt i 0 = ed i ∧ pt i steps = ed (i+1) ∧
    wl i steps = 0 ∧ (∀ k ∈ range (steps+1), 0.08 ≤ pt i k ∧
      pt i k ≤ ed (i+1) ∧ pt i k ≤ 1 ∧ 0 ≤ wt i k) ∧
    ∀ k ∈ range steps, pt i k < pt i (k+1) ∧
      wl i k + wr i k + 2/10^12 ≤ Article169.BQ11.poly (pt i (k+1) / pt i k + 1) ∧
      (pt i (k+1) - pt i k) + 1/10^12 ≤ pt i k * wl i k + pt i (k+1) * wr i k := by
  decide +kernel


private def ker (x y : ℝ) := buchstabf cBuchstab ((0.499899 - (x+y))*11.49) - 1/10^10
private theorem positive (h : x+y ≤ 0.325) : 0 ≤ ker x y := by
  have hv : Article169.R66A14.certified 2.005 0 := by unfold Article169.R66A14.certified; decide +kernel
  have ht := Article169.R66A14.vertex hv
  norm_num at ht
  have hm := buchstabf_monotoneOn cBuchstab_pos (Set.mem_Ioi.mpr (by norm_num : (0:ℝ) < 2.005))
    (Set.mem_Ioi.mpr (show (0:ℝ) < (0.499899-(x+y))*11.49 by linarith only [h]))
    (by linarith only [h])
  unfold ker
  linarith only [ht,hm]

private theorem affine (hab : a < b) (hx : x+b ≤ 0.325) :
    ∃ m : ℝ, 0 ≤ m ∧ ker x a = ker x b + m*(b-a) ∧
      ∀ z, a ≤ z → z ≤ b → ker x b + m*(b-z) ≤ ker x z := by
  have hw := sub_pos.mpr hab
  have hs : 2 ≤ (0.499899-(x+b))*11.49 := by linarith only [hx]
  have hm : ker x b ≤ ker x a :=
    sub_le_sub (buchstabf_monotoneOn cBuchstab_pos (Set.mem_Ioi.mpr (by linarith only [hs]))
      (Set.mem_Ioi.mpr (by linarith only [hs,hab])) (by linarith only [hab])) le_rfl
  let m := (ker x a - ker x b)/(b-a)
  have he : ker x a = ker x b + m*(b-a) := by
    rw [show m*(b-a) = _ from div_mul_cancel₀ _ hw.ne']
    ring
  refine ⟨m, div_nonneg (sub_nonneg.mpr hm) hw.le,he,fun z hl hu ↦ ?_⟩
  have h := Article169.R66A14.chord hs hw (sub_nonneg.mpr hu)
    (sub_le_sub_left hl b) (fun t ↦ ker x b + m*t) (by ring) (by
      rintro t (rfl|rfl)
      · simp [ker]
      · rw [← he,show (0.499899-(x+b))*11.49 + (b-a)*11.49 = (0.499899-(x+a))*11.49 by ring]
        exact le_rfl)
  rw [show (0.499899-(x+b))*11.49 + (b-z)*11.49 = (0.499899-(x+z))*11.49 by ring] at h
  exact h

private theorem cell (hn : threshold ≤ N) (ha : 0.08 ≤ a) (hab : a < b) (hb : b ≤ 1)
    (hx : x+b ≤ 0.325) {u v : ℝ} (hL : u + v ≤ log (b/a) - 2/10^12)
    (hU : b-a + 1/10^12 ≤ a*u + b*v) :
    u*ker x a + v*ker x b ≤ ∑ p ∈ bl N a b, ker x (sz N p) * Z13.a p := by
  obtain ⟨m,hm,he,hf⟩ := affine hab hx
  have ha' : 0.01 ≤ a := by linarith only [ha]
  have hmass : u+v ≤ ∑ p ∈ bl N a b, Z13.a p :=
    hL.trans (BD11.interval_lower hn ha' hab.le hb)
  have hmoment : (∑ p ∈ bl N a b, sz N p * Z13.a p) ≤ a*u + b*v := by
    simpa only [V04.size,Z13.a,mul_one_div] using (Article169.R66A03.moment hn ha' hab.le).trans hU
  have hh := mul_le_mul_of_nonneg_left hmass (add_nonneg (positive hx)
    (mul_nonneg hm (by linarith only [ha,hab] : 0 ≤ b)))
  have ht := mul_le_mul_of_nonneg_left hmoment hm
  refine le_trans (le_of_eq ?_) ((sub_le_sub hh ht).trans ?_)
  · rw [he]; ring
  rw [mul_sum,mul_sum,← sum_sub_distrib]
  refine sum_le_sum fun p hp ↦ ?_
  obtain ⟨hup,hlo⟩ := mem_sdiff.mp (mem_filter.mp hp).1
  obtain ⟨hu,hp'⟩ := mem_filter.mp hup
  have hl : Cut.z N a ≤ p := le_of_not_gt fun hl ↦ hlo (mem_filter.mpr ⟨mem_range.mpr hl,hp'⟩)
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have h0 := zero_lt_one.trans hN
  have hs : a ≤ sz N p ∧ sz N p ≤ b := by
    rw [V04.size,le_div_iff₀ (log_pos hN),div_le_iff₀ (log_pos hN),← log_rpow h0,← log_rpow h0]
    exact ⟨log_le_log (by positivity) (Nat.ceil_le.mp hl),
      log_le_log (by exact_mod_cast hp'.pos) (Nat.lt_ceil.mp (mem_range.mp hu)).le⟩
  have hp0 : 0 ≤ Z13.a p := one_div_nonneg.mpr (sub_nonneg.mpr (by exact_mod_cast hp'.one_le))
  exact (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_right (hf _ hs.1 hs.2) hp0)

private def cum (N : ℕ) (x a : ℝ) := ∑ p ∈ primes (Cut.z N a),
  if ¬ p ∣ N then ker x (sz N p)*Z13.a p else 0
private theorem diff (hn : threshold ≤ N) (hab : a ≤ b) (x : ℝ) :
    (∑ p ∈ bl N a b, ker x (sz N p) * Z13.a p) = cum N x b - cum N x a := by
  have hN : (1:ℝ) ≤ N := by exact_mod_cast (show 1 < N from above hn).le
  have hs : primes (Cut.z N a) ⊆ primes (Cut.z N b) :=
    Nat.primesBelow_mono (Nat.ceil_mono (rpow_le_rpow_of_exponent_le hN hab))
  unfold Article169.R66A03.block cum
  rw [sum_filter, sum_sdiff_eq_sub hs]

private theorem node (hi : i < 11) (hk : k ∈ range (steps+1)) :
    0.08 ≤ (pt i k:ℝ) ∧ (pt i k:ℝ) ≤ ed (i+1) ∧ (pt i k:ℝ) ≤ 1 ∧ 0 ≤ (wt i k:ℝ) := by
  obtain ⟨h1,h2,h3,h4⟩ := (geometry i (mem_range.mpr hi)).2.2.2.1 k hk
  exact ⟨by simpa using (Rat.cast_le (K:=ℝ)).mpr h1,Rat.cast_le.mpr h2,by exact_mod_cast h3,Rat.cast_nonneg.mpr h4⟩

private theorem oneCell (hn : threshold ≤ N) (hi : i < 11) (hx : x + (ed (i+1):ℝ) ≤ 0.325)
    (hk : k ∈ range steps) :
    (wl i k:ℝ)*ker x (pt i k) + (wr i k:ℝ)*ker x (pt i (k+1)) ≤
      cum N x (pt i (k+1)) - cum N x (pt i k) := by
  have ha := (node hi (k := k) (mem_range.mpr ((mem_range.mp hk).trans (Nat.lt_succ_self _)))).1
  have hb := node hi (k := k+1) (mem_range.mpr (Nat.succ_lt_succ (mem_range.mp hk)))
  obtain ⟨hab,hL,hU⟩ := (geometry i (mem_range.mpr hi)).2.2.2.2 k hk
  have hab' : (pt i k:ℝ) < pt i (k+1) := Rat.cast_lt.mpr hab
  rw [← diff hn hab'.le]
  refine cell hn ha hab' hb.2.2.1 (by linarith only [hx,hb.2.1]) ?_ ?_
  · have h1 : 2 ≤ ((pt i (k+1) / pt i k + 1 : ℚ) : ℝ) := by
      push_cast
      have h : 1 ≤ (pt i (k+1):ℝ) / pt i k :=
        (one_le_div (by linarith only [ha] : 0 < (pt i k:ℝ))).mpr hab'.le
      linarith only [h]
    have h := (Rat.cast_le (K:=ℝ)).mpr hL |>.trans (Article169.BQ11.poly_le h1)
    push_cast at h
    rw [add_sub_cancel_right] at h
    exact le_sub_iff_add_le.mpr h
  · have h := (Rat.cast_le (K:=ℝ)).mpr hU
    push_cast at h
    exact h

private def dot (i : ℕ) (f : ℝ → ℝ) := ∑ k ∈ range (steps+1), (wt i k:ℝ) * f (pt i k)
private theorem axis (hn : threshold ≤ N) (hi : i < 11) (hx : x + (ed (i+1):ℝ) ≤ 0.325) :
    dot i (ker x) ≤ ∑ p ∈ J12a.band N i, ker x (sz N p) * Z13.a p := by
  have h := sum_le_sum (s := range steps) fun k hk ↦ oneCell hn hi hx hk
  obtain ⟨h0,h1,h2,_⟩ := geometry i (mem_range.mpr hi)
  rw [sum_range_sub (fun k ↦ cum N x (pt i k)),h0,h1,sum_add_distrib] at h
  rw [BD11.band_eq hn (show i < 16 by omega)]
  change _ ≤ ∑ p ∈ bl N (Range52.edge i) (Range52.edge (i+1)), _
  rw [diff hn (BL09.endpoints (show i < 16 by omega)).2]
  refine le_trans (le_of_eq ?_) h
  unfold dot wt
  simp only [Rat.cast_add,add_mul,sum_add_distrib]
  congr 1
  · rw [sum_range_succ,h2,Rat.cast_zero,zero_mul,add_zero]
  · rw [sum_range_succ']
    simp


private theorem upper (hi : i < 11) (hp : p ∈ J12a.band N i) : sz N p ≤ ed (i+1) := by
  have hl : Tables.level N p = i := (mem_filter.mp hp).2
  exact le_of_lt (lt_of_not_ge fun h ↦ (show Tables.level N p < i+1 by omega).not_ge
    ((V18.le_level_iff (by omega : 1 ≤ i+1) (by omega)).mpr h))

open private Article169.R70A08.c_lower from R70A08
private def good (s v : ℚ) : Prop :=
  2 ≤ s ∧ s ≤ 4 ∧ v + 1/10^10 ≤ 3.5621448359457 * Article169.BQ11.poly s / s
private theorem sharp {s v : ℚ} (h : good s v) :
    (v : ℝ) ≤ buchstabf cBuchstab (s : ℝ) - 1/10^10 := by
  obtain ⟨hl,hu,hv⟩ := h
  have hl' : 2 ≤ (s:ℝ) := by exact_mod_cast hl
  have hu' : (s:ℝ) ≤ 4 := by exact_mod_cast hu
  have h' := (Rat.cast_le (K := ℝ)).mpr hv
  push_cast at h'
  rw [buchstabf_eq_on_2_4 _ hl' hu',le_sub_iff_add_le]
  refine h'.trans (div_le_div_of_nonneg_right ?_ (by linarith only [hl']))
  exact (mul_le_mul_of_nonneg_left (Article169.BQ11.poly_le hl')
    (by norm_num : (0:ℝ) ≤ 3.5621448359457)).trans
    (mul_le_mul_of_nonneg_right Article169.R70A08.c_lower (log_nonneg (by linarith only [hl'])))

private theorem vert {a b : ℚ} (ha : 0.08 ≤ (a:ℝ)) (hb : 0.08 ≤ (b:ℝ))
    (h : (a:ℝ)+b ≤ 0.325) : (coeff a b:ℝ) ≤ ker a b := by
  let s : ℚ := (0.499899-(a+b))*11.49
  have he : (s:ℝ) = (0.499899-((a:ℝ)+b))*11.49 := by unfold s; norm_num
  have ht : good s (coeff a b) := by
    refine ⟨?_,?_,?_⟩
    · have hl : 2 ≤ (s:ℝ) := by linarith only [he,h]
      exact_mod_cast hl
    · have hu : (s:ℝ) ≤ 4 := by linarith only [he,ha,hb]
      exact_mod_cast hu
    · let v := 3.5621448359457 * Article169.BQ11.poly s / s
      change ((↑(⌊v * 10^10⌋ - 1 : ℤ) : ℚ) / 10^10 + 1/10^10) ≤ v
      push_cast
      rw [← add_div,sub_add_cancel,div_le_iff₀ (by norm_num)]
      exact Int.floor_le _
  have hv := sharp ht
  rw [he] at hv
  exact hv

private def pairMass (N i j : ℕ) :=
  ∑ p ∈ J12a.band N i, ∑ q ∈ J12a.band N j,
    ker (sz N p) (sz N q) * Z13.a q * Z13.a p

private theorem rectangle (hn : threshold ≤ N) (hi : i < 11) (hj : j < 11)
    (hu : ed (i+1) + ed (j+1) ≤ 0.325) :
    (quad i (fun a ↦ quad j (coeff a)):ℝ) ≤ pairMass N i j := by
  have hh : (ed (i+1):ℝ) + ed (j+1) ≤ 0.325 := by
    have h := (Rat.cast_le (K:=ℝ)).mpr hu
    norm_num at h ⊢
    exact h
  have ha : (quad i (fun a ↦ quad j (coeff a)):ℝ) ≤
      dot i (fun a ↦ ∑ q ∈ J12a.band N j, ker a (sz N q)*Z13.a q) := by
    unfold quad dot
    push_cast
    refine sum_le_sum fun k hk ↦ ?_
    obtain ⟨h1,h2,_,h3⟩ := node hi hk
    apply mul_le_mul_of_nonneg_left _ h3
    refine le_trans ?_ (axis hn hj (add_le_add_left h2 _ |>.trans hh))
    refine sum_le_sum fun l hl ↦ ?_
    obtain ⟨h4,h5,_,h6⟩ := node hj hl
    exact mul_le_mul_of_nonneg_left (vert h1 h4 ((add_le_add h2 h5).trans hh)) h6
  refine ha.trans ?_
  unfold dot pairMass
  simp only [mul_sum]
  rw [sum_comm, sum_comm (s := J12a.band N i)]
  refine sum_le_sum fun q hq ↦ ?_
  have hq' := upper hj hq
  have ax := mul_le_mul_of_nonneg_right
    (axis hn hi (x := sz N q) (by linarith only [hh,hq'])) (Article169.R66A14.ap hq)
  unfold dot at ax
  rw [sum_mul,sum_mul] at ax
  refine le_trans (le_of_eq ?_) (ax.trans_eq ?_)
  · refine sum_congr rfl fun k _ ↦ ?_
    unfold ker
    rw [add_comm (pt i k:ℝ)]; ring
  · refine sum_congr rfl fun p _ ↦ ?_
    unfold ker
    rw [add_comm (sz N q)]; ring

open private Article169.BQ16.inject Article169.BQ16.keys Article169.BQ16.acts
  Article169.BQ16.apart Article169.BQ16.diag_eq Article169.BQ16.cross_eq from Route60.Q16
open private Article169.Next75A17.base Article169.Next75A17.base_id Article169.Next75A17.base_pos
  Article169.Next75A17.fee Article169.Next75A17.fee_bound Article169.Next75A17.crossTag
  Article169.Next75A17.digit Article169.Next75A17.same Article169.Next75A17.price
  Article169.Next75A17.price00 Article169.Next75A17.full Article169.Next75A17.price_loss
  Article169.Next75A17.together from Next75A17
local notation "base" => Article169.Next75A17.base
local notation "fee" => Article169.Next75A17.fee
local notation "digit" => Article169.Next75A17.digit
local notation "keys" => Article169.BQ16.keys
local notation "acts" => Article169.BQ16.acts

private theorem pair (hn : threshold ≤ N) (he : Even N)
    (hi : i < 11) (hj : j < 11) (hu : ed (i+1) + ed (j+1) ≤ 0.325)
    (hne : i ≠ j) (hp : p ∈ J12a.band N i) (hq : q ∈ J12a.band N j) :
    X N * (ker (sz N p) (sz N q) * Z13.a q * Z13.a p) ≤
      Ideal53.price false N (modulus {p,q}) ordinary (BE07.radius N {p,q}) (T09.X N) := by
  have hne' := Article169.BQ16.apart hne hp hq
  have hN : (0:ℝ) < N := by exact_mod_cast zero_lt_one.trans (above hn)
  have hm : (N:ℝ)^(sz N p + sz N q) = modulus {p,q} := by
    rw [rpow_add hN,Article169.R66A14.ps hn hp,Article169.R66A14.ps hn hq,modulus,prod_pair hne',Nat.cast_mul]
  have hh := (Rat.cast_le (K:=ℝ)).mpr hu
  norm_num at hh
  have hd := (Article169.R66A14.level hn hm rfl
    (by linarith only [hh,upper hi hp,upper hj hq])).2
  have hv : 1 / ((modulus {p,q}).totient:ℝ) = Z13.a p * Z13.a q := by
    have ht' : ∀ r ∈ ({p,q} : Finset ℕ), r.Prime := by
      simp [(Prime55.facts hn (mem_filter.mp hp).1).1,(Prime55.facts hn (mem_filter.mp hq).1).1]
    rw [← Z13.rho_eq ht',Y05.rho,prod_pair hne']
  have hf : ker (sz N p) (sz N q) ≤ Kernel53.factor false N ordinary (BE07.radius N {p,q}) := by
    simp only [ker,Kernel53.factor,Bool.false_eq_true,ite_false,hd]
    exact sub_le_sub le_rfl Article169.BP08.eps_le
  have hw := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hf (Article169.R66A14.x0 he))
    (mul_nonneg (Article169.R66A14.ap hp) (Article169.R66A14.ap hq))
  refine le_trans (le_of_eq (by ring)) (hw.trans_eq ?_)
  rw [← hv]
  unfold Article169.R66A14.X Ideal53.price
  ring

private theorem off (hn : threshold ≤ N) (he : Even N)
    (hi : i < 11) (hj : j < 11) (hu : ed (i+1) + ed (j+1) ≤ 0.325)
    (hne : i ≠ j)
    {B : ℚ} (hB : B ≤ rate i j) :
    (B:ℝ) * base N - cellErr N i j ≤ BQ16.cross N i j := by
  rw [Article169.B76N06.cross_eq (hi.trans (by decide)) (hj.trans (by decide)) hne]
  have hm : (B:ℝ) * base N ≤ ∑ t ∈ keys N i j,
      Ideal53.price false N (modulus t) ordinary (BE07.radius N t) (T09.X N) := by
    have h := (Rat.cast_le (K:=ℝ)).mpr hB
    unfold rate at h
    rw [Rat.cast_mul,show ((12.9023388:ℚ):ℝ) = 12.9023388 by norm_num] at h
    refine (mul_le_mul_of_nonneg_right h (Article169.Next75A17.base_pos N he)).trans ?_
    rw [mul_right_comm,Article169.Next75A17.base_id,Article169.BQ16.keys,
      sum_image (Article169.BQ16.inject hne N),sum_product]
    refine (mul_le_mul_of_nonneg_left (rectangle hn hi hj hu) (Article169.R66A14.x0 he)).trans ?_
    unfold pairMass
    rw [mul_sum]
    refine sum_le_sum fun p hp ↦ ?_
    rw [mul_sum]
    exact sum_le_sum fun q hq ↦ pair hn he hi hj hu hne hp hq
  unfold Article169.A80N17.cellErr
  refine (sub_le_sub hm le_rfl).trans ?_
  rw [← sum_sub_distrib]
  refine sum_le_sum fun t _ ↦ le_trans ?_
    (Test53.tests hn he (by norm_num [ordinary] : 0 < ordinary) (modulus t) (BE07.radius N t)).1
  rw [BG08.loss,sub_le_comm,abs_sub_comm]
  exact le_abs_self _

private theorem num17 : 0.03878192946499 ≤ rate 1 7 := by decide +kernel

private theorem mix17 (hn : threshold ≤ N) (he : Even N) :
    0.03878192946499 * base N - cellErr N 1 7 ≤ BQ16.cross N 1 7 := by
  rw [show (0.03878192946499:ℝ) = ((0.03878192946499:ℚ):ℝ) by norm_num]
  exact off (i := 1) (j := 7) hn he (by decide) (by decide) (by decide +kernel) (by decide) num17

private theorem num26 : 0.05540017405927 ≤ rate 2 6 := by decide +kernel

private theorem mix26 (hn : threshold ≤ N) (he : Even N) :
    0.05540017405927 * base N - cellErr N 2 6 ≤ BQ16.cross N 2 6 := by
  rw [show (0.05540017405927:ℝ) = ((0.05540017405927:ℚ):ℝ) by norm_num]
  exact off (i := 2) (j := 6) hn he (by decide) (by decide) (by decide +kernel) (by decide) num26

private theorem num08 : 0.01741343064722 ≤ rate 0 8 := by decide +kernel

private theorem mix08 (hn : threshold ≤ N) (he : Even N) :
    0.01741343064722 * base N - cellErr N 0 8 ≤ BQ16.cross N 0 8 := by
  rw [show (0.01741343064722:ℝ) = ((0.01741343064722:ℚ):ℝ) by norm_num]
  exact off (i := 0) (j := 8) hn he (by decide) (by decide) (by decide +kernel) (by decide) num08

private theorem num18 : 0.00713014720935 ≤ rate 1 8 := by decide +kernel

private theorem mix18 (hn : threshold ≤ N) (he : Even N) :
    0.00713014720935 * base N - cellErr N 1 8 ≤ BQ16.cross N 1 8 := by
  rw [show (0.00713014720935:ℝ) = ((0.00713014720935:ℚ):ℝ) by norm_num]
  exact off (i := 1) (j := 8) hn he (by decide) (by decide) (by decide +kernel) (by decide) num18

private theorem num13 : 0.07683619726122 ≤ rate 1 3 := by decide +kernel

private theorem mix13 (hn : threshold ≤ N) (he : Even N) :
    0.07683619726122 * base N - cellErr N 1 3 ≤ BQ16.cross N 1 3 := by
  rw [show (0.07683619726122:ℝ) = ((0.07683619726122:ℚ):ℝ) by norm_num]
  exact off (i := 1) (j := 3) hn he (by decide) (by decide) (by decide +kernel) (by decide) num13

private theorem num23 : 0.06317032071438 ≤ rate 2 3 := by decide +kernel

private theorem mix23 (hn : threshold ≤ N) (he : Even N) :
    0.06317032071438 * base N - cellErr N 2 3 ≤ BQ16.cross N 2 3 := by
  rw [show (0.06317032071438:ℝ) = ((0.06317032071438:ℚ):ℝ) by norm_num]
  exact off (i := 2) (j := 3) hn he (by decide) (by decide) (by decide +kernel) (by decide) num23

private theorem num09 : 0.01769182752442 ≤ rate 0 9 := by decide +kernel

private theorem mix09 (hn : threshold ≤ N) (he : Even N) :
    0.01769182752442 * base N - cellErr N 0 9 ≤ BQ16.cross N 0 9 := by
  rw [show (0.01769182752442:ℝ) = ((0.01769182752442:ℚ):ℝ) by norm_num]
  exact off (i := 0) (j := 9) hn he (by decide) (by decide) (by decide +kernel) (by decide) num09

private theorem num19 : 0.00653693180789 ≤ rate 1 9 := by decide +kernel

private theorem mix19 (hn : threshold ≤ N) (he : Even N) :
    0.00653693180789 * base N - cellErr N 1 9 ≤ BQ16.cross N 1 9 := by
  rw [show (0.00653693180789:ℝ) = ((0.00653693180789:ℚ):ℝ) by norm_num]
  exact off (i := 1) (j := 9) hn he (by decide) (by decide) (by decide +kernel) (by decide) num19

private theorem num010 : 0.06661479561751 ≤ rate 0 10 := by decide +kernel

private theorem mix010 (hn : threshold ≤ N) (he : Even N) :
    0.06661479561751 * base N - cellErr N 0 10 ≤ BQ16.cross N 0 10 := by
  rw [show (0.06661479561751:ℝ) = ((0.06661479561751:ℚ):ℝ) by norm_num]
  exact off (i := 0) (j := 10) hn he (by decide) (by decide) (by decide +kernel) (by decide) num010

open private Article169.A77N06.grid Article169.A77N06.blocks Article169.A77N06.fibers
  Article169.A77N06.unique_cell Article169.A77N06.support_dynamic from A77N06
local notation "blocks" => Article169.A77N06.blocks
private def cells : Finset (ℕ × ℕ) := {(1,4),(1,5),(1,6),(2,4),(2,5),(1,7),(2,6),(0,8),(1,8),(1,3),(2,3),(0,9),(1,9),(0,10)}

private theorem cells_le (N : ℕ) :
    pairErr N + (cellErr N 1 4 + cellErr N 1 5 + cellErr N 1 6 + cellErr N 2 4 + cellErr N 2 5 + cellErr N 1 7 + cellErr N 2 6 + cellErr N 0 8 + cellErr N 1 8 + cellErr N 1 3 + cellErr N 2 3 + cellErr N 0 9 + cellErr N 1 9 + cellErr N 0 10) ≤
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
    have bounds : ∀ z ∈ cells, (1 ≤ z.1 ∨ 8 ≤ z.2) ∧ 3 ≤ z.2 := by decide
    obtain ⟨hi,hj⟩ := bounds (i,j) hij
    change 1 ≤ i ∨ 8 ≤ j at hi
    change 3 ≤ j at hj
    obtain ⟨⟨p,q⟩,hpq,rfl⟩ := mem_image.mp hu
    obtain ⟨hp,hq⟩ := mem_product.mp hpq
    have h1 : Tables.level N p = i := (mem_filter.mp hp).2
    have h2 : Tables.level N q = j := (mem_filter.mp hq).2
    rcases mem_union.mp ht with h|h
    · have hh : q ∈ early N := (mem_powersetCard.mp h).1 (by simp)
      have hl : Tables.level N q < 3 := (mem_filter.mp hh).2
      omega
    obtain ⟨l,hl,h⟩ := mem_biUnion.mp h
    have hlt := (mem_Ico.mp hl).2
    obtain ⟨⟨x,y⟩,hxy,eq⟩ := mem_image.mp h
    have hx : Tables.level N x = 0 := (mem_filter.mp (mem_product.mp (mem_filter.mp hxy).1).1).2
    change ({x,y} : Finset ℕ) = {p,q} at eq
    have hxp : x ∈ ({p,q} : Finset ℕ) := eq ▸ mem_insert_self _ _
    simp only [mem_insert,mem_singleton] at hxp
    have hy : Tables.level N y = l := (mem_filter.mp (mem_product.mp (mem_filter.mp hxy).1).2).2
    have hqy : q ∈ ({x,y} : Finset ℕ) := by rw [eq]; simp
    simp only [mem_insert,mem_singleton] at hqy
    rcases hxp with rfl|rfl <;> rcases hqy with hq'|hq' <;> subst_vars <;> omega
  have sub : rows N ∪ cells.biUnion (Article169.A77N06.fibers N) ⊆ expanded N :=
    union_subset subset_union_left hl
  have hx := sum_le_sum_of_subset_of_nonneg (f := BG08.loss N (BE07.radius N)) sub
    (fun _ _ _ ↦ abs_nonneg _)
  rw [sum_union sep,sum_biUnion hd] at hx
  change pairErr N + (∑ z ∈ cells, cellErr N z.1 z.2) ≤ wideErr N at hx
  norm_num [cells,sum_insert] at hx
  linarith only [hx]

private theorem cell_nn (N i j : ℕ) : 0 ≤ cellErr N i j := sum_nonneg fun _ _ ↦ abs_nonneg _

end Mixed

section Prices

open private Article169.R70A16.code Article169.R70A16.loss from R70A16
open Filter Real
open A78N17 (price00 plus00 plus_nonneg)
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

open A79N17 (singleCredit singleCredit_nonneg single_price)
open private Article169.A78N06.block_cross from A78N06
open private Article169.A77N17.new04 Article169.A77N17.new05
  Article169.A77N17.new06 Article169.A77N17.new07 from A77N17

open A80N17 (wideErr joint_error)
open private Article169.A80N17.cellErr Article169.A80N17.mix14 Article169.A80N17.mix15
  Article169.A80N17.mix16 Article169.A80N17.mix24 Article169.A80N17.mix25 from A80N17
local notation "cellErr" => Article169.A80N17.cellErr

private theorem reserve_price (hn : threshold ≤ N) (he : Even N) :
    3.928208439918177944386 * Article169.Next75A17.base N -
      (1.308867 * Article169.Next75A17.fee N 14 +
       2.1603586 * Article169.Next75A17.fee N 15 +
       4.9716494 * Article169.Next75A17.fee N 16 +
       4.9247209 * Article169.Next75A17.fee N 17 +
       1.6937848 * cellErr N 1 4 +
       5.0935248 * cellErr N 1 5 +
       4.6093848 * cellErr N 1 6 +
       1.7549265 * cellErr N 2 4 +
       3.2820348 * cellErr N 2 5 +
       4.4348648 * cellErr N 1 7 +
       2.2521048 * cellErr N 2 6 +
       4.2909048 * cellErr N 0 8 +
       4.2289848 * cellErr N 1 8 +
       0.3826308 * cellErr N 1 3 +
       0.4617648 * cellErr N 2 3 +
       4.1118048 * cellErr N 0 9 +
       4.5800748 * cellErr N 1 9 +
       3.8355848 * cellErr N 0 10) ≤ reserve N := by
  unfold reserve
  rw [← Article169.A78N06.block_cross (by decide : 4 ∈ Ico 3 12),
      ← Article169.A78N06.block_cross (by decide : 5 ∈ Ico 3 12),
      ← Article169.A78N06.block_cross (by decide : 6 ∈ Ico 3 12),
      ← Article169.A78N06.block_cross (by decide : 7 ∈ Ico 3 12)]
  linarith only [Article169.A77N17.new04 hn he,Article169.A77N17.new05 hn he,
    Article169.A77N17.new06 hn he,Article169.A77N17.new07 hn he,
    Article169.A80N17.mix14 hn he,
    Article169.A80N17.mix15 hn he,
    Article169.A80N17.mix16 hn he,
    Article169.A80N17.mix24 hn he,
    Article169.A80N17.mix25 hn he,
    mix17 hn he,mix26 hn he,mix08 hn he,mix18 hn he,mix13 hn he,mix23 hn he,mix09 hn he,mix19 hn he,mix010 hn he]

/-- All original pair rows and all additional cells are charged together. -/
def pairCredit (N : ℕ) := 10.8679245 * wideErr N - (
    10.4261271 * Article169.Next75A17.fee N 0 +
    10.8679245 * Article169.Next75A17.fee N 1 + 10.0754717 * Article169.Next75A17.fee N 4 +
    10.0754717 * Article169.Next75A17.fee N 2 + 9.2830189 * Article169.Next75A17.fee N 5 +
    8.490566 * Article169.Next75A17.fee N 8 +
       1.308867 * Article169.Next75A17.fee N 14 +
       2.1603586 * Article169.Next75A17.fee N 15 +
       4.9716494 * Article169.Next75A17.fee N 16 +
       4.9247209 * Article169.Next75A17.fee N 17 +
       1.6937848 * cellErr N 1 4 +
       5.0935248 * cellErr N 1 5 +
       4.6093848 * cellErr N 1 6 +
       1.7549265 * cellErr N 2 4 +
       3.2820348 * cellErr N 2 5 +
       4.4348648 * cellErr N 1 7 +
       2.2521048 * cellErr N 2 6 +
       4.2909048 * cellErr N 0 8 +
       4.2289848 * cellErr N 1 8 +
       0.3826308 * cellErr N 1 3 +
       0.4617648 * cellErr N 2 3 +
       4.1118048 * cellErr N 0 9 +
       4.5800748 * cellErr N 1 9 +
       3.8355848 * cellErr N 0 10)

theorem pairCredit_nonneg (N : ℕ) : 0 ≤ pairCredit N := by
  unfold pairCredit
  have hf (k : ℕ) : 0 ≤ Article169.Next75A17.fee N k := sum_nonneg fun _ _ ↦ abs_nonneg _
  have h : (∑ k ∈ ({0,1,4,2,5,8,14,15,16,17} : Finset ℕ), Article169.Next75A17.fee N k) ≤ pairErr N := by
    unfold Article169.Next75A17.fee pairErr
    rw [sum_fiberwise_eq_sum_filter]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ abs_nonneg _
  norm_num [sum_insert] at h
  linarith only [h,cells_le N,hf 0,hf 1,hf 4,hf 2,hf 5,hf 8,hf 14,hf 15,hf 16,hf 17,
    cell_nn N 1 4, cell_nn N 1 5, cell_nn N 1 6, cell_nn N 2 4, cell_nn N 2 5, cell_nn N 1 7, cell_nn N 2 6, cell_nn N 0 8, cell_nn N 1 8, cell_nn N 1 3, cell_nn N 2 3, cell_nn N 0 9, cell_nn N 1 9, cell_nn N 0 10]

private theorem price_point (k : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    4.2311713 * (if 4 ≤ k ∧ k ≤ 6 then x else 0) +
    5.5865213 * (if k = 6 then x else 0) + 12.2101089 * (if k = 9 then x else 0) +
    9.5248323 * (if k = 3 then x else 0) + 2.1924568 * (if k = 1 then x else 0) +
    7.4314713 * (if k = 8 then x else 0) + 4.2627348 * (if k = 2 then x else 0)
      ≤ 12.2101089 * x := by
  by_cases hk : k ≤ 9
  · interval_cases k <;> norm_num <;> linarith only [hx]
  · simp only [ite_eq_right (by omega : ¬ (4 ≤ k ∧ k ≤ 6)),
      ite_eq_right (by omega : k ≠ 6),ite_eq_right (by omega : k ≠ 9),
      ite_eq_right (by omega : k ≠ 3),ite_eq_right (by omega : k ≠ 1),
      ite_eq_right (by omega : k ≠ 8),ite_eq_right (by omega : k ≠ 2)]
    linarith only [hx]

private theorem local_loss (N : ℕ) :
    4.2311713 * Article169.R70A16.loss N (fun k ↦ 4 ≤ k ∧ k ≤ 6) +
    5.5865213 * Article169.R70A16.loss N (fun k ↦ k = 6) + 12.2101089 * Article169.R70A16.loss N (fun k ↦ k = 9) +
    9.5248323 * Article169.R70A16.loss N (fun k ↦ k = 3) + 2.1924568 * Article169.R70A16.loss N (fun k ↦ k = 1) +
    7.4314713 * Article169.R70A16.loss N (fun k ↦ k = 8) + 4.2627348 * Article169.R70A16.loss N (fun k ↦ k = 2) +
    12.2101089 * pureErr N ≤ 12.2101089 * tripleErr N := by
  simp only [pureErr, Article169.R70A16.loss, tripleErr, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun t _ ↦ ?_
  by_cases hc : Article169.R70A16.code N t = 12
  · rw [hc]
    norm_num
  · rw [ite_eq_right hc, mul_zero, add_zero]
    exact price_point _ _ (abs_nonneg _)

def splitSaving (N : ℕ) :=
  12.5894186 * (Next75A17.cap N - Base58.triples N + pureErr N) +
  0.3793097 * (tripleErr N - pureErr N)

theorem splitSaving_nonneg (hn : threshold ≤ N) (he : Even N) : 0 ≤ splitSaving N := by
  obtain ⟨h,h'⟩ := Next75A17.pure_bounds hn he
  unfold splitSaving
  linarith only [h',(le_max_right _ _).trans h]

-- The diagonal pair rebate is priced after transferring the survivor refund.
-- Pure triples use 12.5894186 and the other triple codes at most 12.2101089.
private theorem shared (hn : threshold ≤ N) (he : Even N) :
    12.572047118773448060126400000 * Article169.Next75A17.base N +
      (12.559363152919924565162247312 / 3) * (T09.X N * Q11.density (small N ordinary)) +
      singleCredit N + pairCredit N +
      5.3881809 * A78N06.tripleSlack N + 20.8522542 * plus00 N + 18.00000000000018 * R70A12.markedErr N - 14.8301887 * singleErr N +
      12.5894186 * (Next75A17.cap N - Base58.triples N) + 12.2101089 * pureErr N -
      18.00000000000018 * totalErr N - 10.8679245 * wideErr N - 17.5982898 * tripleErr N ≤ Budget64.S N := by
  have h00 : 0.01651472386280223624 * (T09.X N * Q11.density (small N ordinary)) + 2 * plus00 N -
      Article169.Next75A17.fee N 0 ≤ ∑ p ∈ V20.survivors N, ((Anchor57.start N p).card.choose 2 : ℝ) :=
    price00 hn he
  unfold Next75A17.cap Budget64.S pairCredit A78N06.tripleSlack
  rw [← BP16.ledger hn, R64A01.price hn]
  linarith only [moments hn, reserve_price hn he, h00,
    Article169.A77N17.new01 hn he, Article169.A77N17.new02 hn he,
    Article169.A77N17.new11 hn he, Article169.A77N17.new12 hn he, Article169.A77N17.new22 hn he,
    Article169.Side75A17.side_explicit_local hn he, Article169.Side75A17.tri01_local hn he, Article169.Side75A17.tri10_local hn he,
    Article169.Side75A17.cube1_local hn he, Article169.Side75A17.tri12_local hn he, Article169.Side75A17.tri20_local hn he, Article169.Side75A17.tri21_local hn he,
    A80N16.root_unmarked hn he, single_price hn he, Article169.Next75A17.full hn he,
    local_loss N]

/-- The separate charges expose both actual errors and the pure-triple credit. -/
theorem directional (hn : threshold ≤ N) (he : Even N) :
    66.587100635527746096 * (H N + 0.999999999999 * (H N / log N)) +
      singleCredit N + pairCredit N +
      5.3881809 * A78N06.tripleSlack N + 20.8522542 * plus00 N + 18.00000000000018 * R70A12.markedErr N - 14.8301887 * singleErr N +
      12.5894186 * (Next75A17.cap N - Base58.triples N) + 12.2101089 * pureErr N -
      18.00000000000018 * totalErr N - 10.8679245 * wideErr N - 17.5982898 * tripleErr N ≤ Budget64.S N := by
  have h := shared hn he
  have hid := Article169.Next75A17.base_id N
  linarith only [h, hid, R71A08.base_tight hn he, P13.hpos (above hn),
    div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)]

/-- The signed 190-row lower bound with the enlarged pair support. -/
theorem sieve_signed (hn : threshold ≤ N) (he : Even N) :
    66.587100635527746096 * (H N + 0.999999999999 * (H N / Real.log N)) +
      singleCredit N + pairCredit N +
      5.3881809 * A78N06.tripleSlack N + 20.8522542 * plus00 N + splitSaving N +
      7.1096750 * wideErr N + 3.1474108 * singleErr N +
      17.977599500000179775995 * A77N10.windowErr N -
      18.00000000000018 * totalErr N + 0.022400500000000224005 * R70A12.markedErr N ≤
      Budget64.S N := by
  unfold splitSaving
  linarith only [directional hn he,joint_error hn he,A77N10.partition N]

/-- The root is charged only on unmarked moduli. All marked charges
are smaller than the unmarked price, even after the multiplicative error. -/
theorem floor_bound (hn : threshold ≤ N) (he : Even N) :
    66.587100635527746096 * H N - 18.00000000000018 * totalErr N ≤ Budget64.S N := by
  have hf : 0 ≤ R70A12.markedErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  have hp : 0 ≤ wideErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  have hs : 0 ≤ singleErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  linarith only [sieve_signed hn he, hf,hp,hs, singleCredit_nonneg N, plus_nonneg N,
    pairCredit_nonneg N,A78N06.tripleSlack_nonneg hn he,splitSaving_nonneg hn he,
    A77N10.window_nonneg N,div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)]

theorem sieve_lower (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    66.587100635527746095 * H N < Budget64.S N := by
  linarith only [floor_bound hn he,Band55.small_error hn hb,P13.hpos (above hn)]

theorem eventual : ∀ᶠ N : ℕ in atTop, Even N →
    66.587100635527746095 * H N < Budget64.S N ∧
    Joint.Pooled N 1.542183257464048224 ∧ Budget64.rowFee N ≤ 1.542183257464048224 ∧
    Joint.Pooled N 1.699998 := by
  filter_upwards [Prefix54.eventual,eventually_ge_atTop threshold] with N hb hn he
  have hp := P13.hpos (above hn)
  have hs := sieve_lower hn he hb
  have hj : Joint.Pooled N 1.542183257464048224 := by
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
  pairCredit N + 5.3881809 * A78N06.tripleSlack N + splitSaving N +
  singleCredit N + 20.8522542 * A78N17.plus00 N +
    7.1096750 * wideErr N + 3.1474108 * singleErr N +
    17.977599500000179775995 * A77N10.windowErr N + 0.022400500000000224005 * R70A12.markedErr N

theorem returned_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ returned N := by
  have hf : 0 ≤ R70A12.markedErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  have hp : 0 ≤ wideErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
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
    Joint.Pooled N (1.542183257464048224 +
      (18.00000000000018 * totalErr N -
        66.587100635461 * (H N / Real.log N) - returned N) / (18 * H N)) := by
  apply (Budget64.exact_rows hn _).mpr
  have hp := P13.hpos (above hn)
  have hs := sieve_signed hn he
  unfold Budget64.rowFee R returned
  have hl := div_nonneg hp.le (log_natCast_nonneg N)
  generalize H N / log N = L at hl hs ⊢
  field_simp
  linarith only [hs,hp,hl]

theorem pooled (hn : threshold ≤ N) (he : Even N)
    (h : 18.00000000000018 * totalErr N ≤
      2.840665365647131980 * H N + 66.587100635461 * (H N / Real.log N) + returned N) :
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
    (h : totalErr N ≤ 0.157814742535950198 * H N) : Joint.Pooled N 1.699998 := by
  refine ⟨(small N ordinary).card, ?_⟩
  rw [Joint.full_lower]
  have hs := floor_bound hn he
  unfold Budget64.S at hs
  unfold R
  linarith only [hs,h,P13.hpos (above hn)]

/-- A finite sufficient bound for the smaller row fee. -/
theorem below_160 (hn : threshold ≤ N) (he : Even N)
    (h : totalErr N ≤ 0.057816742535951198 * H N) :
    Joint.Pooled N 1.60 ∧ Budget64.rowFee N < 1.60 := by
  have hp := P13.hpos (above hn)
  have hs : Budget64.rowFee N < 1.60 := by
    unfold Budget64.rowFee R
    rw [div_lt_iff₀ (by norm_num),sub_lt_comm,lt_div_iff₀ hp]
    linarith only [floor_bound hn he,h,hp]
  exact ⟨(Budget64.exact_rows hn _).mpr hs.le,hs⟩

theorem pooled_of_grid (hn : threshold ≤ N) (he : Even N)
    (h : A78N12.residual N ≤ 0.143324871535950198 * H N) :
    Joint.Pooled N 1.699998 ∧ Budget64.rowFee N ≤ 1.699998 := by
  have hp := pooled_of_error hn he (by linarith only [A78N12.total hn he,h])
  exact ⟨hp,(Budget64.exact_rows hn _).mp hp⟩

#print axioms reserve_price
#print axioms pairCredit_nonneg
#print axioms floor_bound
#print axioms pooled_signed
#print axioms pooled
#print axioms pooled_of_grid

/-- Uniform affine row-fee bound in the normalized maximum over the
actual R79 sample points. No estimate on these samples is assumed. -/
theorem sampled (hn : threshold ≤ N) (he : Even N) :
    Joint.Pooled N (1.543143257464048233 + 1.515100000000015151 * A79N09.normal N) := by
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

section Nodes
set_option maxHeartbeats 3600000
open A78N12 Wider51 Invert80 LeanLab.PNTPort
variable {k : ℕ}

/-- Each small modulus at a nonzero node may use the final numerator N.
Only the seventh log power in the conductor cutoff depends on the node. -/
def allowance (N m : ℕ) : ℝ :=
  0.079876 * N / (10^30 * log m ^ 7 * log N ^ 2)

def nodeTest (N : ℕ) : Prop := ∀ k ∈ Nodes78.indices N, k ≠ 0 →
  ∀ q ∈ lower N (A78N12.node N k), Prefix54.err N (A78N12.node N k) q ≤ allowance N (A78N12.node N k)

private theorem node_price (hn : threshold ≤ N) (hk : k ≠ 0) (hq : q ∈ lower N (A78N12.node N k))
    (h : Prefix54.err N (A78N12.node N k) q ≤ allowance N (A78N12.node N k)) :
    Invert80.error N (A78N12.node N k) q ≤
      0.079877 * N / (10^30 * log (A78N12.node N k) ^ 7 * log N ^ 2) := by
  have hl : 0 < log N := by linarith only [Grid80.tall hn]
  have ht := (Small80.at_node hn hk).2.1
  have hp : 0 < log (A78N12.node N k) := by linarith only [ht]
  have hm : (A78N12.node N k : ℝ) ≤ N := Nat.cast_le.mpr ((min_le_left _ _).trans (Nat.sub_le _ _))
  have h2 := pow_le_pow_left₀ (by positivity) (A80N05.node_log hn hk) 2
  have h3 : (10:ℝ)^36 * log N ^ 2 ≤ log (A78N12.node N k) ^ 3 := by
    linarith only [mul_le_mul ht h2 (sq_nonneg _) hp.le,sq_nonneg (log N)]
  refine (add_le_add h (Single80.bad hn hk (mem_filter.mp hq).1)).trans ?_
  unfold allowance
  field_simp
  linarith only [mul_le_mul_of_nonneg_right hm (sq_nonneg (log N)),
    mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg (α:=ℝ) N),
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) N) (sq_nonneg (log N))]

private theorem at_sample (hn : threshold ≤ N) (he : Even N) (hk : k ∈ Nodes78.indices N)
    (h : nodeTest N) :
    A79N09.ap N (A78N12.node N k) N ≤ 0.1035274 * N / log N := by
  have hl : 0 < log N := by linarith only [Grid80.tall hn]
  have heq : A79N09.ap N (A78N12.node N k) N = Modal79.discrepancy N 1 (fun _ => 0) (A78N12.node N k) := by
    simp only [Modal79.discrepancy, Modal79.target,Bias79.bias,zero_div,ite_self,add_zero]
    rfl
  rw [heq]
  by_cases hz : k = 0
  · subst k
    simp [A78N12.node,Modal79.discrepancy,Modal79.target,F20.psiAP,Bias79.bias]
    exact div_nonneg (by positivity) hl.le
  let m := A78N12.node N k
  have hm : m ≤ N := (min_le_left _ _).trans (Nat.sub_le _ _)
  obtain ⟨hx,ht,ha⟩ := Small80.at_node hn hz
  have hp : 0 < log m := by unfold m; linarith only [ht]
  have hb : 1 ≤ Large80.bound m := one_le_mul_of_one_le_of_one_le (by norm_num)
    (one_le_pow₀ (show 1 ≤ log m by unfold m; linarith only [ht]))

  let U := 0.079877 * (N:ℝ) / (10^30 * log m ^ 7 * log N ^ 2)
  have hU : 0 ≤ U := by unfold U; positivity
  have hlow : 4 * Large80.bound m * U = 0.319508 * N / log N ^ 2 := by
    unfold Large80.bound U
    field_simp
    ring
  have hlarge : A80N05.large m ≤ 0.00000005 * N / (0.99999 * log N)^2 := by
    exact ha.trans ((div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hm) (by norm_num)) (sq_nonneg _)).trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_left₀ (by positivity) (A80N05.node_log hn hz) 2)))
  have hg := add_le_add hlow.le hlarge
  have hbase : (N:ℝ)/(1+log N)^136 ≤ (1/10^30:ℝ)*N/log N := by
    have ha' := A79N05.tiny hn
    unfold A79N05.remainder at ha'
    exact (le_mul_of_one_le_left (by positivity) (by norm_num : (1:ℝ) ≤ 2)).trans ha'
  refine (Residue80.transfer hn he hm (A80N05.node_coverage hn hz) hb hU
    (fun q hq => node_price hn hz hq (h k hk hz q hq))).trans
    ((add_le_add hbase (mul_le_mul_of_nonneg_left hg (by positivity : 0 ≤ 0.324021 * log N))).trans ?_)
  have hpN : 0 < (N:ℝ) := Nat.cast_pos.mpr (zero_lt_two.trans_le (above hn))
  field_simp
  linarith


theorem pooled_of_nodes (hn : threshold ≤ N) (he : Even N) (h : nodeTest N) :
    Joint.Pooled N 1.699998 ∧ Budget64.rowFee N ≤ 1.699998 := by
  have hN : 0 < (N:ℝ) := Nat.cast_pos.mpr (zero_lt_two.trans_le (above hn))
  have hl : 0 < log N := by linarith only [Grid80.tall hn]
  have hs : A79N09.normal N ≤ 0.1035274 :=
    sup'_le _ _ fun k hk => (div_le_iff₀ hN).mpr
      ((le_div_iff₀ hl).mp (at_sample hn he hk h))
  have hp := pooled_of_error hn he ((A79N09.normal_total hn he).trans
    (mul_le_mul_of_nonneg_right (by linarith only [hs]) (P13.hpos (above hn)).le))
  exact ⟨hp,(Budget64.exact_rows hn _).mp hp⟩

#print axioms pooled_of_nodes
end Nodes

#print axioms pooled_of_error
#print axioms returned_nn

end Article169.A81N17
