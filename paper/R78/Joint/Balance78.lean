import Exact78

/-! Positive remainder on clean non-semiprimes. The complementary
negative part is retained. Pair and triple expenses use disjoint
multiplicities. The two side intervals are charged at their true size. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 20000000
open scoped Classical
namespace Article169.Balance78
open Finset Sift Base57 BQ16 Charge55 Filter Exact78
open private Article169.BQ16.side_eq from Route60.Q16
open private Article169.B76N04.no_anchor from B76N04
variable {N p : ℕ}

def units (x y : ℕ) :=
  845 * x.choose 2 + 700 * (x*y) + 555 * y.choose 2 + 115 * y.choose 3

theorem table : ∀ x ∈ range 12, ∀ y ∈ range 12,
    (3 ≤ x+y → 1780 ≤ units x y) ∧
    (x+y ≤ 2 → 1895*x + 1750*y ≤ 2945 + units x y) := by decide +kernel

def fee (N p : ℕ) : ℝ := (units (countAt N p 1) (countAt N p 2):ℝ) / 10000
def spent (N : ℕ) := ∑ p ∈ V20.survivors N, fee N p
def weight (N p : ℕ) := raw N p - fee N p
def rows (N : ℕ) := (Unified77.free N).filter fun p ↦ 0 < weight N p
def charge (N : ℕ) := ∑ p ∈ rows N, weight N p
def rebate (N : ℕ) : ℝ :=
  (∑ p ∈ V20.survivors N \ Unified77.free N, fee N p) +
  ∑ p ∈ Unified77.free N, max (-weight N p) 0

theorem rebate_nonneg (N : ℕ) : 0 ≤ rebate N :=
  add_nonneg (sum_nonneg fun _ _ ↦ by unfold fee; positivity)
    (sum_nonneg fun _ _ ↦ le_max_right _ _)

theorem separate (hn : threshold ≤ N) :
    Exact78.signed N + rebate N = charge N + spent N := by
  have hsub : Unified77.free N ⊆ V20.survivors N := fun _ hp ↦
    (mem_inter.mp (Support77.clean hn hp)).1
  unfold Exact78.signed rebate charge rows spent
  rw [← sum_sdiff hsub, sum_filter]
  rw [add_left_comm,← sum_add_distrib,add_left_comm (∑ p ∈ Unified77.free N, _)
    (∑ p ∈ V20.survivors N \ Unified77.free N, fee N p),← sum_add_distrib]
  refine congrArg (_ + ·) (sum_congr rfl fun p _ ↦ ?_)
  by_cases hw : 0 < weight N p
  · rw [ite_eq_left hw, max_eq_right (by linarith only [hw])]
    unfold weight
    ring
  rw [ite_eq_right hw, max_eq_left (by linarith only [hw])]
  unfold weight
  ring

theorem raw_cap (hn : threshold ≤ N) (hp : p ∈ Unified77.free N) :
    raw N p + Clip76.tail N p ≤ 0.178 := by
  have ht := payment hn (mem_inter.mp (Support77.clean hn hp)).1
  rw [Article169.B76N04.no_anchor (mem_filter.mp hp).2,(mem_filter.mp hp).2] at ht
  unfold raw score
  push_cast at ht
  linarith only [ht,tail_le N p]

theorem labels (hn : threshold ≤ N) (hp : p ∈ rows N) :
    Base60.b N p ≤ 2 ∧ (N-p).primeFactorsList.length ≤ 4 := by
  obtain ⟨hf,hw⟩ := mem_filter.mp hp
  have hs := (mem_inter.mp (Support77.clean hn hf)).1
  have h := Clip76.cap hs
  have ht := table (countAt N p 1) (mem_range.mpr (by omega))
    (countAt N p 2) (mem_range.mpr (by omega))
  have hu := cap hn hs
  rw [zero (mem_filter.mp hf).2] at hu
  rw [Article169.BQ16.side_eq hs]
  unfold weight fee at hw
  have hb : countAt N p 1 + countAt N p 2 ≤ 2 := by
    by_contra! hbad
    have hbig : (1780:ℝ) ≤ units (countAt N p 1) (countAt N p 2) := by
      exact_mod_cast ht.1 (by omega)
    linarith only [hbig,hw,hu]
  refine ⟨hb,?_⟩
  by_contra! hk
  have hk' : (5:ℝ) ≤ (N-p).primeFactorsList.length := by
    exact_mod_cast (show 5 ≤ (N-p).primeFactorsList.length by omega)
  have hi : 1895*(countAt N p 1:ℝ) + 1750*(countAt N p 2:ℝ) ≤
      2945 + units (countAt N p 1) (countAt N p 2) := by exact_mod_cast ht.2 hb
  unfold raw at hw
  linarith only [BG09.score_rank (Support77.clean hn hf),hw,hi,hk',side_cap N p]

theorem spent_eq (N : ℕ) :
    spent N = 0.0845 * BQ16.diag N 1 + 0.070 * cross N 1 2 + 0.0555 * BQ16.diag N 2 +
      0.0115 * Fine66.cube N 2 := by
  simp only [spent,BQ16.diag,cross,Fine66.cube,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun p _ ↦ ?_
  unfold fee units
  push_cast
  ring

theorem charge_cap (hn : threshold ≤ N) :
    charge N + (∑ p ∈ rows N, fee N p) + (∑ p ∈ rows N, Clip76.tail N p) ≤
      0.178 * (rows N).card := by
  unfold charge
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine le_trans (sum_le_sum (g := fun _ ↦ (0.178:ℝ)) ?_) ?_
  · intro p hp
    unfold weight
    linarith only [raw_cap hn (mem_filter.mp hp).1]
  rw [sum_const,nsmul_eq_mul,mul_comm]

#print axioms labels
#print axioms separate
end Article169.Balance78
