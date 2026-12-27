import Close85
import A85N03

/-! Joint repricing with four affine squares and the product of each
nonnegative tail multiplier with its remaining cost. -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 240000000
open scoped Classical
namespace Article169.A86N17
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
  hit 15609229 [0,4] v +
  hit 29750086 [0,5] v +
  hit 50943396 [0,6] v +
  hit 48490566 [0,7] v +
  hit 13895848 [1,4] v +
  hit 43663348 [1,5] v +
  hit 39708548 [1,6] v +
  hit 20632148 [2,4] v +
  hit 36584648 [2,5] v +
  hit 44536701 [1,7] v +
  hit 34953048 [2,6] v +
  hit 44496470 [0,8] v +
  hit 42512648 [1,8] v +
  hit 2912108 [1,3] v +
  hit 7495548 [2,3] v +
  hit 42441534 [0,9] v +
  hit 45622648 [1,9] v +
  hit 41739848 [0,10] v
private def leftPair (v : List ℕ) := Article169.BP16.pair v - hold v
local notation "pair" => leftPair
local notation "mix" => Article169.BP16.mix
private def single (u y : List ℕ) := mix pair 1 u y + mix cf 2 u y
local notation "pen" => Article169.BP16.pen
local notation "cap" => tailCap
private def tailPair (u y : List ℕ) :=
  pair y + mix cf 1 u y - (cap u - 2) * pen y

def gain (e z x y : ℕ) : ℤ :=
  169803320 * (z.choose 2 : ℤ) + 158540880 * (z : ℤ) * x + 155507861 * (z : ℤ) * y +
  207169813 * (x.choose 2 : ℤ) + 98490564 * (x : ℤ) * y + 94572329 * (y.choose 2 : ℤ) -
  58856815 * (e.choose 3:ℤ) - 41060323 * (z:ℤ) * ((e-z).choose 2:ℤ) -
  102262640 * (z.choose 3:ℤ) - 47141913 * (z:ℤ) * (x.choose 2:ℤ) -
  127028799 * (x:ℤ) * (z.choose 2:ℤ) - 68528123 * (x.choose 3:ℤ) -
  14828398 * (x:ℤ) * (y.choose 2:ℤ) - 87562413 * (y:ℤ) * (z.choose 2:ℤ) -
  34629538 * (y:ℤ) * (x.choose 2:ℤ) -
  53207547 * ((z-1).choose 3:ℤ)

private def target (u : List ℕ) := gain u.length (u.count 0) (u.count 1) (u.count 2)

-- Intercept and slopes for 3 through 10, with 11 through 15 pooled.
private def forms1 (u : List ℕ) : List ℤ × List ℤ :=
  if u == [0,0,0] then ([-11369, 1307, 1482, 3243, 3381, 2495, 2884, 2689, 3099, 233], [195, -2350, -1618, 2326, 251, -158, -25, -46, -37, -1]) else
  if u == [0,0,1] then ([-10425, 724, 1541, 998, 2447, 2475, 2709, 2652, 0, 0], [453, 209, 838, 728, 1331, 16, -190, -88, 0, 0]) else
  if u == [0,0,2] then ([-6501, 0, 0, 0, 3360, 0, 0, 0, 0, 0], []) else
  if u == [0,1,1] then ([-8807, 0, 0, 4641, 2740, 2639, 2291, 2305, 0, 85], [-318, 0, 0, -1248, 920, 36, -55, 212, 0, 163]) else
  if u == [0,1,2] then ([-4796, 0, 0, 0, 3236, 0, 0, 0, 0, 0], []) else
  if u == [0,2,2] then ([2053, 0, 0, 0, -1385, 0, 0, 0, 0, 0], []) else
  if u == [1,1,1] then ([-8085, 0, 0, 3231, 1337, 2631, 1482, 1451, 0, 0], []) else
  if u == [1,1,2] then ([6345, 0, 0, -2300, -4203, 0, 0, 0, 0, 0], []) else
  if u == [0,0,0,0] then ([-4084, -457, 802, 1312, 2868, 0, 0, 0, 0, 0], [-574, 2780, 1924, -2956, 440, 0, 0, 0, 0, 0]) else
  if u == [0,0,0,1] then ([-5685, 189, 1324, 1471, 3964, 2094, 0, 0, 0, 0], [334, -2790, -580, 3023, -244, -136, 0, 0, 0, 0]) else
  if u == [0,0,0,2] then ([-12486, 3140, 2198, 3580, 3759, 2896, 2377, 0, 0, 0], [69, -215, -47, 127, -322, -1998, 3439, 0, 0, 0]) else
  if u == [0,0,1,1] then ([10797, -1701, -2571, -3285, -2804, -3357, -2434, -3305, 0, 0], [6, -2327, -357, 2107, -1007, 10, 326, 5, 0, 0]) else
  if u == [0,0,1,2] then ([-16207, 4516, 3999, 3586, 4410, 6228, 3908, 2597, 0, 0], [1049, -451, -316, -64, -314, 2251, 3795, -2673, 0, 0]) else
  if u == [0,0,2,2] then ([-8297, 338, 165, 1660, 3391, 0, 0, 0, 0, 0], [-369, -631, -126, -2215, 250, 0, 0, 0, 0, 0]) else
  if u == [0,1,1,1] then ([-15834, 3127, 3739, 4493, 3078, 4711, 4857, 4857, 0, 0], [32, -2304, -21, 1876, 0, -4, -63, -63, 0, 0]) else
  if u == [0,1,1,2] then ([-13977, 3118, 3602, 3545, 3967, 3617, 5248, 420, 0, 228], [633, -265, -48, 249, -173, 1031, 1282, -1465, 0, -799]) else
  if u == [0,1,2,2] then ([12338, -3188, -2218, -2911, -4020, 0, 0, 0, 0, 0], []) else
  if u == [0,2,2,2] then ([4666, 0, 0, -2034, -3111, 0, 0, 0, 0, 0], []) else
  if u == [1,1,1,1] then ([-15713, 3033, 2857, 4915, 2708, 4827, 2662, 1925, 0, 3194], [342, -580, -537, -247, -1793, -77, 1487, -1470, 0, 4376]) else
  if u == [1,1,1,2] then ([-10758, 1662, 2668, 4380, 3942, 933, 0, 0, 0, 0], []) else
  if u == [1,1,2,2] then ([-8263, 1479, 682, 4070, 3791, 0, 0, 0, 0, 0], []) else
  if u == [1,2,2,2] then ([-7256, 0, 0, 3443, 4117, 0, 0, 0, 0, 0], []) else
  if u == [2,2,2,2] then ([-7813, 0, 0, 5595, 0, 0, 0, 0, 0, 0], []) else
  if u == [0,1,1,1,2] then ([8666, 0, 0, -4737, -5893, 0, 0, 0, 0, 0], []) else
  if u == [0,1,1,2,2] then ([-10801, 1502, 3382, 3641, 4649, 0, 0, 0, 0, 0], [-306, 695, -1531, 82, 114, 0, 0, 0, 0, 0]) else
  if u == [0,1,2,2,2] then ([-18989, 4752, 6114, 7312, 6301, 0, 0, 0, 0, 0], []) else
  if u == [0,2,2,2,2] then ([-6299, 0, 0, 4510, 0, 0, 0, 0, 0, 0], []) else
  if u == [1,1,1,1,1] then ([-5869, 0, 0, 4203, 0, 0, 0, 0, 0, 0], []) else
  if u == [1,1,1,1,2] then ([-9605, 0, 0, 4410, 1447, 0, 0, 0, 0, 0], []) else
  if u == [1,1,1,2,2] then ([-19785, 4008, 6427, 6722, 5223, 1136, 0, 0, 0, 0], []) else
  if u == [1,1,2,2,2] then ([-17582, 4863, 6576, 6143, 6143, 0, 0, 0, 0, 0], [105, -1597, 1529, -37, -37, 0, 0, 0, 0, 0]) else
  if u == [1,2,2,2,2] then ([-14957, 4434, 5466, 5659, 10105, 0, 0, 0, 0, 0], [68, 2296, -1776, 1, 53, 0, 0, 0, 0, 0]) else
  if u == [2,2,2,2,2] then ([-14259, 3634, 5185, 5279, 1634, 0, 0, 0, 0, 0], []) else
  if u == [2,2,2,2,2,2,2] then ([-18567, 0, 8917, 5655, 0, 0, 0, 0, 0, 0], []) else
  ([], [])
private def a1 (u : List ℕ) : ℤ := (forms1 u).1.getD 0 0
private def f1 (u : List ℕ) (i : ℕ) : ℤ := (forms1 u).1.getD (min (i-2) 9) 0
private def a2 (u : List ℕ) : ℤ := (forms1 u).2.getD 0 0
private def f2 (u : List ℕ) (i : ℕ) : ℤ := (forms1 u).2.getD (min (i-2) 9) 0
private def forms3 (u : List ℕ) : List ℤ × List ℤ :=
  if u == [0,0,0] then ([-325, -63, 133, 197, -1344, -88, -2, 66, 66, -270], [-84, 144, -375, -116, -21, -179, 38, 46, 25, -23]) else
  if u == [0,0,1] then ([53, 1132, 148, -967, 235, 5, -30, -13, 0, 0], []) else
  if u == [0,1,1] then ([566, 0, 0, 563, 1023, -128, -55, 29, 0, -387], []) else
  if u == [0,0,0,1] then ([139, -579, 1263, -314, -69, -17, 0, 0, 0, 0], []) else
  if u == [0,0,0,2] then ([53, 2002, 873, -2146, -25, -63, 176, 0, 0, 0], [-11, -237, 386, -65, -6, 9, -2, 0, 0, 0]) else
  if u == [0,0,1,1] then ([-137, 153, 114, -147, -134, 661, 1769, -2329, 0, 0], [-178, 507, 137, -316, -1719, -72, 499, 528, 0, 0]) else
  if u == [0,0,1,2] then ([-33, -1455, -90, 1853, 3, -27, -72, 73, 0, 0], [-8, 466, -844, 325, 3, -4, -4, 1, 0, 0]) else
  if u == [0,0,2,2] then ([29, -1118, 1192, 246, 4, 0, 0, 0, 0, 0], []) else
  if u == [0,1,1,2] then ([-88, 851, -264, -1199, 26, 145, 145, -126, 0, -65], []) else
  if u == [1,1,1,1] then ([-163, 788, 359, -1004, -344, 205, -1549, 482, 0, 655], [-365, -1140, -54, 149, -144, -242, -606, 79, 0, 49]) else
  ([], [])
private def a3 (u : List ℕ) : ℤ := (forms3 u).1.getD 0 0
private def f3 (u : List ℕ) (i : ℕ) : ℤ := (forms3 u).1.getD (min (i-2) 9) 0
private def a4 (u : List ℕ) : ℤ := (forms3 u).2.getD 0 0
private def f4 (u : List ℕ) (i : ℕ) : ℤ := (forms3 u).2.getD (min (i-2) 9) 0

-- Cost multipliers for tail labels, indexed by the early word.
private def multipliers (u : List ℕ) : List ℕ :=
  if u == [0,0] then [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6725, 0, 0, 0, 0, 0] else
  if u == [0,1] then [0, 0, 0, 0, 0, 0, 0, 0, 3009, 0, 0, 0, 0, 0, 0, 0] else
  if u == [1,1] then [0, 0, 0, 0, 0, 21378, 0, 1293, 0, 0, 0, 0, 0, 0, 0, 0] else
  if u == [0,0,0] then [0, 0, 0, 0, 0, 0, 7396, 0, 24634, 31101, 41642, 0, 0, 0, 0, 9106] else
  if u == [0,0,1] then [0, 0, 0, 0, 0, 0, 0, 0, 20284, 8041, 0, 0, 0, 0, 0, 0] else
  if u == [0,1,1] then [0, 0, 0, 0, 0, 69330, 0, 0, 10855, 11202, 0, 0, 0, 0, 0, 3326] else
  if u == [1,1,1] then [0, 0, 0, 0, 122113, 0, 0, 0, 0, 2822, 0, 0, 0, 0, 0, 310] else
  if u == [2,2,2] then [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11456, 0] else
  if u == [0,0,0,0] then [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 67476, 0, 0, 0, 0, 0] else
  if u == [0,0,0,1] then [0, 0, 0, 0, 0, 0, 20373, 0, 0, 0, 0, 0, 0, 0, 0, 0] else
  if u == [0,0,0,2] then [0, 0, 0, 0, 0, 0, 12288, 0, 0, 0, 0, 0, 0, 0, 0, 0] else
  if u == [0,0,1,1] then [0, 0, 0, 0, 0, 0, 0, 22817, 30237, 61104, 0, 0, 0, 0, 0, 157915] else
  if u == [0,0,1,2] then [0, 0, 0, 0, 0, 0, 40099, 194717, 119858, 0, 0, 0, 0, 0, 0, 0] else
  if u == [0,0,2,2] then [0, 0, 0, 0, 0, 5356, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] else
  if u == [0,1,1,1] then [0, 0, 0, 0, 0, 0, 3341, 72153, 143240, 149865, 0, 0, 0, 0, 0, 0] else
  if u == [0,1,1,2] then [0, 0, 0, 0, 0, 14619, 20310, 87246, 0, 0, 0, 0, 0, 0, 0, 3461] else
  if u == [0,1,2,2] then [0, 0, 0, 0, 0, 0, 28787, 0, 0, 0, 0, 0, 0, 0, 0, 0] else
  if u == [1,1,1,1] then [0, 0, 0, 261107, 0, 31430, 0, 77891, 41271, 14803, 0, 0, 0, 0, 0, 31932] else
  if u == [1,1,1,2] then [0, 0, 0, 0, 174933, 0, 34353, 0, 0, 63528, 0, 0, 0, 0, 0, 0] else
  if u == [1,1,2,2] then [0, 0, 0, 0, 88151, 0, 23077, 0, 0, 0, 0, 0, 0, 0, 0, 0] else
  if u == [1,2,2,2] then [0, 0, 0, 179560, 64782, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] else
  if u == [0,0,0,0,1] then [0, 0, 0, 472616, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] else
  if u == [0,0,0,2,2] then [0, 0, 0, 424269, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] else
  if u == [0,1,1,1,2] then [0, 0, 0, 0, 36517, 58485, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] else
  if u == [0,1,1,2,2] then [0, 0, 0, 0, 0, 0, 59225, 0, 0, 0, 0, 0, 0, 0, 0, 0] else
  if u == [0,1,2,2,2] then [0, 0, 0, 0, 0, 231230, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] else
  if u == [1,1,1,2,2] then [0, 0, 0, 0, 0, 145948, 112492, 17786, 0, 0, 0, 0, 0, 0, 0, 0] else
  if u == [1,1,2,2,2] then [0, 0, 0, 0, 293777, 103035, 234771, 181274, 0, 0, 0, 0, 0, 0, 0, 0] else
  if u == [1,2,2,2,2] then [0, 0, 0, 0, 0, 70197, 468073, 0, 0, 0, 0, 0, 0, 0, 0, 0] else
  if u == [2,2,2,2,2] then [0, 0, 0, 364832, 185737, 46416, 9868, 0, 0, 0, 0, 0, 0, 0, 0, 0] else
  if u == [2,2,2,2,2,2,2] then [0, 0, 0, 0, 3263720, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] else

  []
private def mult (u : List ℕ) (i : ℕ) : ℤ := ((multipliers u).getD i 0 : ℕ)
private def avail (u : List ℕ) : ℤ := 1148 - ((u.map X08.pr).sum : ℤ)
private def linear (c : ℤ) (f : ℕ → ℤ) : List ℕ → ℤ
  | [i] => f i * (c - X08.pr i)
  | _ => 0
private def bilinear (f : ℕ → ℤ) : List ℕ → ℤ
  | [i,j] => (-f i) * X08.pr j + (-(X08.pr i : ℤ)) * f j
  | _ => 0

-- Each label can spend the actual remaining cost, including repetitions.
private theorem cost_id (c : ℤ) (f : ℕ → ℤ) (t : List ℕ) :
    P (linear c f) 1 t + P (bilinear f) 2 t =
      (t.map f).sum * (c - ((t.map X08.pr).sum : ℤ)) := by
  induction t with
  | nil => simp [Article169.BE09.part]
  | cons i t ih =>
    have e : P (fun x ↦ bilinear f (i :: x)) 1 t =
        (-f i) * ((t.map X08.pr).sum : ℤ) + (-(X08.pr i : ℤ)) * (t.map f).sum := by
      simp only [Article169.BE09.part, List.sublistsLen_one, List.map_map, Function.comp_def,
        bilinear, List.sum_map_add, List.sum_map_mul_left]
      simp [Function.comp_def]
    have h : P (fun x ↦ linear c f (i :: x)) 0 t = f i * (c - X08.pr i) := by
      simp [Article169.BE09.part,List.sublistsLen_zero,linear]
    rw [Article169.BE09.step (linear c f) 0,Article169.BE09.step (bilinear f) 1,e,h,
      List.map_cons,List.sum_cons,List.map_cons,List.sum_cons]
    rw [Nat.cast_add]
    linarith only [ih]

private theorem cost_nonneg (u t : List ℕ)
    (hw : (u.map X08.pr).sum + (t.map X08.pr).sum ≤ 1148) :
    0 ≤ P (linear (avail u) (mult u)) 1 t + P (bilinear (mult u)) 2 t := by
  rw [cost_id]
  refine mul_nonneg (List.sum_nonneg ?_) (by unfold avail; omega)
  intro x hx
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
  exact Int.natCast_nonneg _

private def bias (a : ℤ) (f : ℕ → ℤ) : List ℕ → ℤ
  | [i] => (2 * a * f i + f i * f i)
  | _ => 0
private def interaction (f : ℕ → ℤ) : List ℕ → ℤ
  | [i,j] => 2 * f i * f j
  | _ => 0
private def s1 (u y : List ℕ) :=
  single u y - (bias (a1 u) (f1 u) y + bias (a2 u) (f2 u) y + bias (a3 u) (f3 u) y + bias (a4 u) (f4 u) y + linear (avail u) (mult u) y)
private def s2 (u y : List ℕ) :=
  tailPair u y - (interaction (f1 u) y + interaction (f2 u) y + interaction (f3 u) y + interaction (f4 u) y + bilinear (mult u) y)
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
  rw [sd,sd,ha,hb,base,sa,sa,sa,sa,sa,sa,sa,sa] at h
  rw [Article169.BP16.split2, Article169.BP16.split3]
  linarith only [h,hq,cost_nonneg u t hw,Article169.BP16.late t (fun i h ↦ (hi i h).1),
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
  1.5609229 * BQ16.cross N 0 4 +
  2.9750086 * BQ16.cross N 0 5 +
  5.0943396 * BQ16.cross N 0 6 +
  4.8490566 * BQ16.cross N 0 7 +
  1.3895848 * BQ16.cross N 1 4 +
  4.3663348 * BQ16.cross N 1 5 +
  3.9708548 * BQ16.cross N 1 6 +
  2.0632148 * BQ16.cross N 2 4 +
  3.6584648 * BQ16.cross N 2 5 +
  4.4536701 * BQ16.cross N 1 7 +
  3.4953048 * BQ16.cross N 2 6 +
  4.449647 * BQ16.cross N 0 8 +
  4.2512648 * BQ16.cross N 1 8 +
  0.2912108 * BQ16.cross N 1 3 +
  0.7495548 * BQ16.cross N 2 3 +
  4.2441534 * BQ16.cross N 0 9 +
  4.5622648 * BQ16.cross N 1 9 +
  4.1739848 * BQ16.cross N 0 10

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
    16.980332 * (∑ p ∈ V20.survivors N, ((Anchor57.start N p).card.choose 2 : ℝ)) +
      15.8540880 * cross N 0 1 + 15.5507861 * cross N 0 2 +
      20.7169813 * diag N 1 + 9.8490564 * cross N 1 2 + 9.4572329 * diag N 2 -
      5.8856815 * (∑ p ∈ V20.survivors N, ((Duo55.hits (V20.low N (N-p))).choose 3 : ℝ)) -
      4.1060323 * BQ14.sideTriples N - 10.2262640 * Base58.triples N -
      4.7141913 * tri N 0 1 - 12.7028799 * tri N 1 0 -
      6.8528123 * cube N 1 - 1.4828398 * tri N 1 2 -
      8.7562413 * tri N 2 0 - 3.4629538 * tri N 2 1 + reserve N - 5.3207547 * Third58.refund N ≤ BP16.refund N := by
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

/-- Unspent signed tickets retain the full discrepancy on each early fibre. -/
def rest (N : ℕ) := BP16.refund N - (
    16.980332 * (∑ p ∈ V20.survivors N, ((Anchor57.start N p).card.choose 2 : ℝ)) +
      15.8540880 * cross N 0 1 + 15.5507861 * cross N 0 2 +
      20.7169813 * diag N 1 + 9.8490564 * cross N 1 2 + 9.4572329 * diag N 2 -
      5.8856815 * (∑ p ∈ V20.survivors N, ((Duo55.hits (V20.low N (N-p))).choose 3 : ℝ)) -
      4.1060323 * BQ14.sideTriples N - 10.2262640 * Base58.triples N -
      4.7141913 * tri N 0 1 - 12.7028799 * tri N 1 0 -
      6.8528123 * cube N 1 - 1.4828398 * tri N 1 2 -
      8.7562413 * tri N 2 0 - 3.4629538 * tri N 2 1 + reserve N - 5.3207547 * Third58.refund N)

theorem rest_nn (hn : threshold ≤ N) : 0 ≤ rest N := sub_nonneg.mpr (moments hn)

#print axioms point
#print axioms moments

end Comb

open private Article169.A81N17.mix17 Article169.A81N17.mix26 Article169.A81N17.mix08 Article169.A81N17.mix18 Article169.A81N17.mix13 Article169.A81N17.mix23 Article169.A81N17.mix09 Article169.A81N17.mix19 Article169.A81N17.mix010 Article169.A81N17.cells_le Article169.A81N17.cell_nn from A81N17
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
    4.114341569402919058249 * Article169.Next75A17.base N -
      (1.5609229 * Article169.Next75A17.fee N 14 +
       2.9750086 * Article169.Next75A17.fee N 15 +
       5.0943396 * Article169.Next75A17.fee N 16 +
       4.8490566 * Article169.Next75A17.fee N 17 +
       1.3895848 * cellErr N 1 4 +
       4.3663348 * cellErr N 1 5 +
       3.9708548 * cellErr N 1 6 +
       2.0632148 * cellErr N 2 4 +
       3.6584648 * cellErr N 2 5 +
       4.4536701 * cellErr N 1 7 +
       3.4953048 * cellErr N 2 6 +
       4.449647 * cellErr N 0 8 +
       4.2512648 * cellErr N 1 8 +
       0.2912108 * cellErr N 1 3 +
       0.7495548 * cellErr N 2 3 +
       4.2441534 * cellErr N 0 9 +
       4.5622648 * cellErr N 1 9 +
       4.1739848 * cellErr N 0 10) ≤ reserve N := by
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
    Article169.A81N17.mix17 hn he,Article169.A81N17.mix26 hn he,Article169.A81N17.mix08 hn he,Article169.A81N17.mix18 hn he,Article169.A81N17.mix13 hn he,Article169.A81N17.mix23 hn he,Article169.A81N17.mix09 hn he,Article169.A81N17.mix19 hn he,Article169.A81N17.mix010 hn he]

/-- All original pair rows and all additional cells are charged together. -/
def pairCredit (N : ℕ) := 11.6603773 * wideErr N - (
    11.6595771 * Article169.Next75A17.fee N 0 +
    10.8679245 * Article169.Next75A17.fee N 1 + 10.0754717 * Article169.Next75A17.fee N 4 +
    10.0754717 * Article169.Next75A17.fee N 2 + 9.2830189 * Article169.Next75A17.fee N 5 +
    8.490566 * Article169.Next75A17.fee N 8 +
       1.5609229 * Article169.Next75A17.fee N 14 +
       2.9750086 * Article169.Next75A17.fee N 15 +
       5.0943396 * Article169.Next75A17.fee N 16 +
       4.8490566 * Article169.Next75A17.fee N 17 +
       1.3895848 * cellErr N 1 4 +
       4.3663348 * cellErr N 1 5 +
       3.9708548 * cellErr N 1 6 +
       2.0632148 * cellErr N 2 4 +
       3.6584648 * cellErr N 2 5 +
       4.4536701 * cellErr N 1 7 +
       3.4953048 * cellErr N 2 6 +
       4.449647 * cellErr N 0 8 +
       4.2512648 * cellErr N 1 8 +
       0.2912108 * cellErr N 1 3 +
       0.7495548 * cellErr N 2 3 +
       4.2441534 * cellErr N 0 9 +
       4.5622648 * cellErr N 1 9 +
       4.1739848 * cellErr N 0 10)

theorem pairCredit_nonneg (N : ℕ) : 0 ≤ pairCredit N := by
  unfold pairCredit
  have hf (k : ℕ) : 0 ≤ Article169.Next75A17.fee N k := sum_nonneg fun _ _ ↦ abs_nonneg _
  have h : (∑ k ∈ ({0,1,4,2,5,8,14,15,16,17} : Finset ℕ), Article169.Next75A17.fee N k) ≤ pairErr N := by
    unfold Article169.Next75A17.fee pairErr
    rw [sum_fiberwise_eq_sum_filter]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ abs_nonneg _
  norm_num [sum_insert] at h
  linarith only [h,Article169.A81N17.cells_le N,hf 0,hf 1,hf 4,hf 2,hf 5,hf 8,hf 14,hf 15,hf 16,hf 17,
    Article169.A81N17.cell_nn N 1 4, Article169.A81N17.cell_nn N 1 5, Article169.A81N17.cell_nn N 1 6, Article169.A81N17.cell_nn N 2 4, Article169.A81N17.cell_nn N 2 5, Article169.A81N17.cell_nn N 1 7, Article169.A81N17.cell_nn N 2 6, Article169.A81N17.cell_nn N 0 8, Article169.A81N17.cell_nn N 1 8, Article169.A81N17.cell_nn N 1 3, Article169.A81N17.cell_nn N 2 3, Article169.A81N17.cell_nn N 0 9, Article169.A81N17.cell_nn N 1 9, Article169.A81N17.cell_nn N 0 10]

private theorem price_point (k : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    4.1060323 * (if 4 ≤ k ∧ k ≤ 6 then x else 0) +
    4.7141913 * (if k = 6 then x else 0) + 12.7028799 * (if k = 9 then x else 0) +
    6.8528123 * (if k = 3 then x else 0) + 1.4828398 * (if k = 1 then x else 0) +
    8.7562413 * (if k = 8 then x else 0) + 3.4629538 * (if k = 2 then x else 0)
      ≤ 12.7028799 * x := by
  by_cases hk : k ≤ 9
  · interval_cases k <;> norm_num <;> linarith only [hx]
  · simp only [ite_eq_right (by omega : ¬ (4 ≤ k ∧ k ≤ 6)),
      ite_eq_right (by omega : k ≠ 6),ite_eq_right (by omega : k ≠ 9),
      ite_eq_right (by omega : k ≠ 3),ite_eq_right (by omega : k ≠ 1),
      ite_eq_right (by omega : k ≠ 8),ite_eq_right (by omega : k ≠ 2)]
    linarith only [hx]

private theorem local_loss (N : ℕ) :
    4.1060323 * Article169.R70A16.loss N (fun k ↦ 4 ≤ k ∧ k ≤ 6) +
    4.7141913 * Article169.R70A16.loss N (fun k ↦ k = 6) + 12.7028799 * Article169.R70A16.loss N (fun k ↦ k = 9) +
    6.8528123 * Article169.R70A16.loss N (fun k ↦ k = 3) + 1.4828398 * Article169.R70A16.loss N (fun k ↦ k = 1) +
    8.7562413 * Article169.R70A16.loss N (fun k ↦ k = 8) + 3.4629538 * Article169.R70A16.loss N (fun k ↦ k = 2) +
    12.7028799 * pureErr N ≤ 12.7028799 * tripleErr N := by
  simp only [pureErr, Article169.R70A16.loss, tripleErr, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun t _ ↦ ?_
  by_cases hc : Article169.R70A16.code N t = 12
  · rw [hc]
    norm_num
  · rw [ite_eq_right hc, mul_zero, add_zero]
    exact price_point _ _ (abs_nonneg _)

def splitSaving (N : ℕ) :=
  15.5470187 * (Next75A17.cap N - Base58.triples N + pureErr N) +
  2.8441388 * (tripleErr N - pureErr N)

theorem splitSaving_nonneg (hn : threshold ≤ N) (he : Even N) : 0 ≤ splitSaving N := by
  obtain ⟨h,h'⟩ := Next75A17.pure_bounds hn he
  unfold splitSaving
  linarith only [h',(le_max_right _ _).trans h]

variable {L : Finset ℕ} {Y : ℝ}
private theorem biasedCore (hM : Bias79.Model N L Y) (hn : threshold ≤ N) (he : Even N) :
    12.758180248258189173989400000 * Article169.Next75A17.base N +
      (12.575214085998762982842935312 / 3) * (T09.X N * Q11.density (small N ordinary)) +
      rest N + singleCredit N + pairCredit N +
      5.8856815 * A78N06.tripleSlack N + 23.3191542 * plus00 N + 18 * Bias79.hard N (modulus L) Y - 0.00000234 * H N - 14.8301887 * singleErr N +
      15.5470187 * (Next75A17.cap N - Base58.triples N) + 12.7028799 * pureErr N -
      18.00000000000018 * Bias79.error N (modulus L) Y - 11.6603773 * wideErr N - 18.5885614 * tripleErr N ≤ Budget64.S N := by
  have h00 : 0.01651472386280223624 * (T09.X N * Q11.density (small N ordinary)) + 2 * plus00 N -
      Article169.Next75A17.fee N 0 ≤ ∑ p ∈ V20.survivors N, ((Anchor57.start N p).card.choose 2 : ℝ) :=
    price00 hn he
  unfold Next75A17.cap Budget64.S pairCredit A78N06.tripleSlack rest
  rw [← BP16.ledger hn, R64A01.price hn]
  linarith only [reserve_price hn he, h00,
    Article169.A77N17.new01 hn he, Article169.A77N17.new02 hn he,
    Article169.A77N17.new11 hn he, Article169.A77N17.new12 hn he, Article169.A77N17.new22 hn he,
    Article169.Side75A17.side_explicit_local hn he, Article169.Side75A17.tri01_local hn he, Article169.Side75A17.tri10_local hn he,
    Article169.Side75A17.cube1_local hn he, Article169.Side75A17.tri12_local hn he, Article169.Side75A17.tri20_local hn he, Article169.Side75A17.tri21_local hn he,
    Pooled79.root_lower hM hn he, single_price hn he, Article169.Next75A17.full hn he,
    local_loss N]

/-- The separate charges expose both actual errors and the pure-triple credit. -/
theorem biased (hM : Bias79.Model N L Y) (hn : threshold ≤ N) (he : Even N) :
    66.841405137234721558 * (H N + 0.999999999999 * (H N / log N)) +
      rest N + singleCredit N + pairCredit N +
      5.8856815 * A78N06.tripleSlack N + 23.3191542 * plus00 N + 18 * Bias79.hard N (modulus L) Y - 0.00000234 * H N - 14.8301887 * singleErr N +
      15.5470187 * (Next75A17.cap N - Base58.triples N) + 12.7028799 * pureErr N -
      18.00000000000018 * Bias79.error N (modulus L) Y - 11.6603773 * wideErr N - 18.5885614 * tripleErr N ≤ Budget64.S N := by
  have h := biasedCore hM hn he
  have hid := Article169.Next75A17.base_id N
  linarith only [h, hid, R71A08.base_tight hn he, P13.hpos (above hn),
    div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)]

private theorem plainCore (hn : threshold ≤ N) (he : Even N) :
    12.758180248258189173989400000 * Article169.Next75A17.base N +
      (12.575214085998762982842935312 / 3) * (T09.X N * Q11.density (small N ordinary)) +
      rest N + singleCredit N + pairCredit N +
      5.8856815 * A78N06.tripleSlack N + 23.3191542 * plus00 N + 18.00000000000018 * R70A12.markedErr N - 14.8301887 * singleErr N +
      15.5470187 * (Next75A17.cap N - Base58.triples N) + 12.7028799 * pureErr N -
      18.00000000000018 * totalErr N - 11.6603773 * wideErr N - 18.5885614 * tripleErr N ≤ Budget64.S N := by
  have h00 : 0.01651472386280223624 * (T09.X N * Q11.density (small N ordinary)) + 2 * plus00 N -
      Article169.Next75A17.fee N 0 ≤ ∑ p ∈ V20.survivors N, ((Anchor57.start N p).card.choose 2 : ℝ) :=
    price00 hn he
  unfold Next75A17.cap Budget64.S pairCredit A78N06.tripleSlack rest
  rw [← BP16.ledger hn, R64A01.price hn]
  linarith only [reserve_price hn he, h00,
    Article169.A77N17.new01 hn he, Article169.A77N17.new02 hn he,
    Article169.A77N17.new11 hn he, Article169.A77N17.new12 hn he, Article169.A77N17.new22 hn he,
    Article169.Side75A17.side_explicit_local hn he, Article169.Side75A17.tri01_local hn he, Article169.Side75A17.tri10_local hn he,
    Article169.Side75A17.cube1_local hn he, Article169.Side75A17.tri12_local hn he, Article169.Side75A17.tri20_local hn he, Article169.Side75A17.tri21_local hn he,
    A80N16.root_unmarked hn he, single_price hn he, Article169.Next75A17.full hn he,
    local_loss N]

theorem plainDir (hn : threshold ≤ N) (he : Even N) :
    66.841405137234721558 * (H N + 0.999999999999 * (H N / log N)) +
      rest N + singleCredit N + pairCredit N +
      5.8856815 * A78N06.tripleSlack N + 23.3191542 * plus00 N + 18.00000000000018 * R70A12.markedErr N - 14.8301887 * singleErr N +
      15.5470187 * (Next75A17.cap N - Base58.triples N) + 12.7028799 * pureErr N -
      18.00000000000018 * totalErr N - 11.6603773 * wideErr N - 18.5885614 * tripleErr N ≤ Budget64.S N := by
  have h := plainCore hn he
  have hid := Article169.Next75A17.base_id N
  linarith only [h, hid, R71A08.base_tight hn he, P13.hpos (above hn),
    div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)]



def saved (N : ℕ) :=
    rest N + singleCredit N + pairCredit N + 5.8856815 * A78N06.tripleSlack N +
      23.3191542 * plus00 N + splitSaving N +
      6.6025115 * singleErr N + 9.7723229 * wideErr N

theorem saved_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ saved N := by
  have hw : 0 ≤ wideErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  have hs : 0 ≤ singleErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  unfold saved
  linarith only [rest_nn hn,hw,hs,singleCredit_nonneg N,pairCredit_nonneg N,
    A78N06.tripleSlack_nonneg hn he,plus_nonneg N,splitSaving_nonneg hn he]

theorem corrected (hM : Bias79.Model N L Y) (hn : threshold ≤ N) (he : Even N) :
    66.841405137234721558 * (H N + 0.999999999999 * (H N / log N)) + saved N -
      0.000038561263338 * H N - 21.432700200000394327002 * Bias79.error N (modulus L) Y ≤ Budget64.S N := by
  have h : Bias79.hard N (modulus L) Y ≤ Bias79.error N (modulus L) Y :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ abs_nonneg _
  have hp : 0 ≤ Bias79.error N (modulus L) Y := sum_nonneg fun _ _ ↦ abs_nonneg _
  unfold saved splitSaving
  linarith only [Mixed84.joint_error hM hn he,biased hM hn he,h,hp]

theorem regular (hn : threshold ≤ N) (he : Even N) :
    66.841405137234721558 * (H N + 0.999999999999 * (H N / log N)) + saved N -
      21.432700200000394327002 * totalErr N ≤ Budget64.S N := by
  have h : R70A12.markedErr N ≤ totalErr N := sum_le_sum_of_subset_of_nonneg
    (filter_subset _ _) fun _ _ _ ↦ abs_nonneg _
  have hp : 0 ≤ totalErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  unfold saved splitSaving
  linarith only [plainDir hn he,A80N17.joint_error hn he,A77N10.partition N,
    A77N10.window_nonneg N,h,hp]

def strengthened (N : ℕ) := 66.841366575971383557 * H N + 66.841405137167880152 * (H N / log N) + saved N

theorem signed (hn : threshold ≤ N) (he : Even N) : strengthened N < Budget64.S N := by
  have hp := P13.hpos (above hn)
  have hh := div_nonneg hp.le (Real.log_natCast_nonneg N)
  unfold strengthened
  rcases A85N03.dichotomy hn he with ht | ⟨d,Y,hx,hd,hy,hb⟩
  · linarith only [regular hn he,ht,hp,hh]
  by_cases hs : d.primeFactors ⊆ small N ordinary
  · have hq : modulus d.primeFactors = d := Nat.prod_primeFactors_of_squarefree hd
    have hM : Bias79.Model N d.primeFactors Y := ⟨hs,by rw [hq]; exact le_trans (by norm_num) hx,hy⟩
    have hu := corrected hM hn he
    rw [hq] at hu
    linarith only [hp,hh,hb,hu]
  linarith only [hp,hh,hb,regular hn he,Conductor79.outside hn he hs Y]

theorem positive (hn : threshold ≤ N) (he : Even N) :
    66.841366575971383557 * H N < Budget64.S N := by
  have h := signed hn he
  unfold strengthened at h
  linarith only [h,saved_nn hn he,div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)]

theorem improved (hn : threshold ≤ N) (he : Even N) :
    Joint.Pooled N 1.528057371883846143 ∧ Budget64.rowFee N < 1.528057371883846143 := by
  have hp := P13.hpos (above hn)
  have hs : Budget64.rowFee N < 1.528057371883846143 := by
    unfold Budget64.rowFee R
    rw [div_lt_iff₀ (by norm_num),sub_lt_comm,lt_div_iff₀ hp]
    linarith only [positive hn he,hp]
  exact ⟨(Budget64.exact_rows hn _).mpr hs.le,hs⟩


theorem count_lower (hn : threshold ≤ N) (he : Even N) :
    66.841304669327383557 * H N + 66.841405137167880152 * (H N / log N) +
      saved N - 2 * (H N / 10^143) - Close83.rowBill N +
      18 * ((3439258:ℝ)/10^12 * H N) < 18 * (D b170 N:ℝ) := by
  have h := signed hn he
  unfold strengthened at h
  unfold Close83.rowBill
  linarith only [h,Ledger77.account hn]

theorem count_floor (hn : threshold ≤ N) (he : Even N) :
    66.841304669327383556 * H N - Close83.rowBill N +
      18 * ((3439258:ℝ)/10^12 * H N) < 18 * (D b170 N:ℝ) := by
  have hp := P13.hpos (above hn)
  linarith only [count_lower hn he,saved_nn hn he,hp,div_nonneg hp.le (log_natCast_nonneg N)]

#print axioms saved_nn
#print axioms signed
#print axioms positive
#print axioms improved
#print axioms count_lower
#print axioms count_floor
end Prices

end Article169.A86N17
