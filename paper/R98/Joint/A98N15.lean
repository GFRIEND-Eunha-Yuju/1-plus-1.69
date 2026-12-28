import Score97

/-! A dual certificate for changing the uniform charge of each first-band
prime. Excess has weight one. The linear objective is three times the
variable part of the leading score, before dividing by two for D12.
The common error budget and all terms independent of the weights are
excluded. The feasible set below is a relaxation using only nine rows. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5000000
namespace Article169.A98N15
structure Prices where
  a : ℝ
  d : ℝ
  b : ℝ
  c : ℝ
  p : ℝ
  k : ℝ
  j : ℝ
  w : ℝ
  t : ℝ

/-- d prices ordered diagonal pairs, b columns 1 through 11, c column 12,
p the exclusive two-anchor payment, k the fourth and j the crowded charge.
w and t are the wing and its anchor-free part. -/
structure Test (x : Prices) : Prop where
  wing : x.w ≤ x.a
  tail : x.w ≤ x.t
  two : x.d ≤ x.a
  one : x.b ≤ x.a
  last : x.c ≤ x.a
  paid : 2*x.d+2*x.b+x.p ≤ 2*x.a+1
  three : 6*x.d+21*x.b ≤ 3*x.a+8
  four : 12*x.d+20*x.b ≤ 4*x.a+7+x.k
  six : 12*x.d+24*x.b ≤ 4*x.a+8+x.k+x.j

def old : Prices := ⟨1/3,1/3,1/3,1/3,1/3,7/3,1/3,1/3,1/3⟩
theorem feasible : Test old := by constructor <;> norm_num [old]

def base : ℝ := 12.902338932367021202558811075889
def objective (x : Prices) : ℝ := 3 * (
  x.d * (2 * 0.01651472386280223624 * base + 2 * 3.4317376904e-7) +
  x.b * ((0.1335124925132254668117 - 2 * 0.01651472386280223624) * base +
    6 * 0.00000169291982041659858 + 0.000001419254165516881536) +
  x.c * 0.001498273691403545110 + x.p * 0.00000113827 -
  x.a * (0.1885317657223222490904582 * base) +
  (x.w * A95N20.wingVol - x.t * A95N20.tailVol) * A94N20.coeff -
  x.k * 0.0017823657047933931 - x.j * 0.000013866541046671)

theorem peak : objective old =
    0.255494151988101985692334843589946864568912603378096639892541484164462836249463474171210300 := by
  norm_num [old,objective,base,A95N20.wingVol,A95N20.tailVol,A94N20.coeff,
    A94N20.massCap,A94N20.excCap]

/-- A nonzero change of the normalized first charge costs at least
one tenth of its absolute size on the D12 scale. -/
theorem optimal (x : Prices) (h : Test x) :
    objective x + 0.6 * |x.a - 1/3| ≤ objective old := by
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := h
  unfold objective old base A95N20.wingVol A95N20.tailVol A94N20.coeff
    A94N20.massCap A94N20.excCap
  rcases le_total (1/3:ℝ) x.a with ha | ha
  · rw [abs_of_nonneg (sub_nonneg.mpr ha)]
    linarith only [h1,h2,h3,h5,h6,h7,h8,h9,ha]
  · rw [abs_of_nonpos (sub_nonpos.mpr ha)]
    linarith only [h1,h2,h3,h4,h5,h6,h8,h9,ha]

theorem maximum : IsGreatest {r : ℝ | ∃ x : Prices, Test x ∧ objective x = r}
    (objective old) := by
  refine ⟨⟨old,feasible,rfl⟩,?_⟩
  rintro r ⟨x,h,rfl⟩
  exact (le_add_of_nonneg_right (by positivity)).trans (optimal x h)

#print axioms optimal
#print axioms peak
#print axioms maximum

open Finset Anchor57
open A90N18 (Y marksAt)
open A92N06.Extra (more)
open BQ16 (countAt)
open private Article169.A96N06.broad Article169.A96N06.occupancy
  Article169.A96N06.split_band from A96N06

private theorem table :
    ∀ a ∈ range 12, ∀ b ∈ range 10, 100*a+120*b ≤ 1148 →
      5*(a*b + (if a = 2 then b else 0)) ≤
      15*(a+b-2) + a.choose 4 + (if a = 1 ∧ b = 1 then 5 else 0) := by
  decide +kernel

def lone (N p : ℕ) := if (start N p).card = 1 ∧ marksAt N p Y = 2 ∧
    more N p + countAt N p 12 = 1 then (1:ℝ) else 0

theorem free_row {N p : ℕ} (hn : threshold ≤ N) (hp : p ∈ V20.survivors N) :
    ((start N p).card:ℝ) * ((more N p:ℝ) + countAt N p 12) + Mix97.pay N p ≤
      3 * Anchor90.excess N p + ((start N p).card.choose 4:ℝ)/5 + lone N p := by
  have ho := Article169.A96N06.occupancy hn hp
  have hb := Full96.budget hp
  rw [Article169.A96N06.split_band] at ho hb
  have h := table (start N p).card (mem_range.mpr (by omega))
    (more N p + countAt N p 12) (mem_range.mpr (by omega)) (by omega)
  have h' : 5*((start N p).card * (more N p + countAt N p 12) +
      (if (start N p).card = 2 then more N p else 0)) ≤
      15 * Anchor90.excess N p + (start N p).card.choose 4 +
      (if (start N p).card = 1 ∧ marksAt N p Y = 2 ∧ more N p + countAt N p 12 = 1
        then 5 else 0) := by
    unfold Anchor90.excess
    split_ifs at h ⊢ <;> omega
  have hx := Nat.cast_le (α:=ℝ) |>.mpr h'
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,apply_ite Nat.cast,Nat.cast_zero] at hx
  unfold Mix97.pay lone
  split_ifs at hx ⊢ <;> linarith only [hx]

def exceptions (N : ℕ) := ∑ p ∈ V20.survivors N, lone N p
theorem free {N : ℕ} (hn : threshold ≤ N) :
    (∑ i ∈ range 12, BQ16.cross N 0 (i+1)) + Mix97.paid N ≤
      3 * Clip90.saved N Y + Quartic70.fourth N / 5 + exceptions N := by
  have h := sum_le_sum fun p hp ↦ free_row hn hp
  simp only [sum_add_distrib,← sum_div,← mul_sum] at h
  unfold Mix97.paid Clip90.saved Quartic70.fourth exceptions BQ16.cross
  rw [sum_comm (s:=range 12)]
  refine le_trans (le_of_eq ?_) h
  congr 1
  refine sum_congr rfl fun p _ ↦ ?_
  rw [← mul_sum,← Nat.cast_sum,← Nat.cast_add,← Article169.A96N06.split_band]
  rfl

#print axioms free_row
#print axioms free

/-- Leading coefficient comparison before charging the exceptional rows.
This is a comparison of prices, not a count of those rows. -/
def alternative : Prices := ⟨0,0,1/3,1/3,1/3,1/15,0,0,0⟩

theorem comparison : objective old + 1.04212666441153233 < objective alternative := by
  norm_num [objective,old,alternative,base,A95N20.wingVol,A95N20.tailVol,A94N20.coeff,
    A94N20.massCap,A94N20.excCap]

#print axioms comparison
end Article169.A98N15
