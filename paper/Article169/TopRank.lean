import Article169.Top
import Article169.Six
import Article169.U20
import Article169.U18
import Article169.U17

/-! The rank-eleven contribution vanishes identically. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1500000
open scoped Classical
namespace Article169.Top
open Tables Angle Pricing Finset Sift

theorem nonpositive {N q : ℕ} (hq : q ∈ live N)
    (hi : (N-q).primeFactorsList.length = 11) : W N (N-q) ≤ 0 := by
  obtain ⟨hl,hs⟩ := budget hq hi
  obtain ⟨a,b,hab,hs',hm⟩ := zeros _ 9 hl hs (List.pairwise_insertionSort _ _)
  have h : units (marks N (N-q)) ≤ 0 := by
    rw [hm]
    obtain ⟨h0,h1,h2,h3,_,_⟩ := six
    rcases (show a = 0 ∧ b = 0 ∨ a = 0 ∧ b = 1 ∨ a = 0 ∧ b = 2 ∨
        a = 1 ∧ b = 1 by omega) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact h0
    · exact h1
    · exact h2
    · exact h3
  rw [W,ite_eq_left (mem_filter.mp hq).2.1]
  exact div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast h) (by norm_num)

theorem rank11 (N : ℕ) : reduced N (charge N) 11 = 0 := by
  rw [U19.reduced_eq (by decide : 10 ≤ 11)]
  refine sum_eq_zero fun q hq => ?_
  obtain ⟨hp,hi⟩ := mem_filter.mp hq
  exact max_eq_right (nonpositive hp hi)

def feeAP (N i : ℕ) :=
  (∑ r ∈ U20.band N i, ap N (U20.liveWeight N) r) *
      (penalties.getD i 0:ℝ) / 10^7

def rankSum (N k : ℕ) :=
  ∑ t ∈ (primes N).powersetCard k, ∑ q ∈ U20.block N k t, U20.residual N (N-q)

def Bands (N : ℕ) (e : ℝ) : Prop :=
  (∀ k : ℕ, 2 ≤ k → k < 10 → rankSum N k ≤
    ((k+1:ℕ):ℝ) * ((p (k+1)+16/25*e)*H N)) ∧
  (∀ i : ℕ, i < 19 → feeAP N i ≤ (a i + 16/25*e)*H N)

theorem bands_iff {N : ℕ} {e : ℝ} (hn : threshold ≤ N) (he : 0 ≤ e) :
    Bands N e ↔ Joint.Groups N e := by
  constructor
  · rintro ⟨hr,ha⟩
    constructor
    · intro i hi hi'
      by_cases h : i = 11
      · subst i
        rw [rank11]
        exact mul_nonneg (by unfold p; positivity) (P13.hpos (above hn)).le
      cases i with
      | zero => omega
      | succ k =>
        have h₁ := hr k (by omega) (by omega)
        unfold rankSum at h₁
        rw [← U20.reduced_blocks] at h₁
        exact le_of_mul_le_mul_left h₁ (by positivity)
    · intro i hi
      rw [U20.charge_ap]
      exact ha i hi
  · rintro ⟨hr,ha⟩
    constructor
    · intro k hk hk'
      rw [rankSum,← U20.reduced_blocks]
      exact mul_le_mul_of_nonneg_left (hr (k+1) (by omega) (by omega)) (by positivity)
    · intro i hi
      rw [feeAP,← U20.charge_ap]
      exact ha i hi

def total (N : ℕ) :=
  (∑ i ∈ Ico 3 11, reduced N (charge N) i) + ∑ i ∈ range 19, feeAP N i

theorem total_bound {N : ℕ} (hn : threshold ≤ N) :
    loss N (W N) ≤ total N + H N/10^100 := by
  have eq : ∑ i ∈ range 12, reduced N (charge N) i =
      ∑ i ∈ Ico 3 11, reduced N (charge N) i := by
    rw [sum_range_succ, rank11, add_zero]
    symm
    refine sum_subset (fun i h => mem_range.mpr (mem_Ico.mp h).2) ?_
    intro i hi ho
    have hlo : i < 3 := by
      have := mem_range.mp hi
      simp only [mem_Ico] at ho
      omega
    apply sum_eq_zero
    intro q hq
    obtain ⟨hl,hr⟩ := mem_filter.mp hq
    have := (live_rank hn hl).1
    omega
  have h := Angle.split hn (charge N) (fun i _ m => charge_nonneg N i m)
  rw [eq,show 20 = 19+1 from rfl, sum_range_succ] at h
  simpa only [Joint.zero_charge,sum_const_zero,add_zero,U20.charge_ap,total,feeAP] using h

end Article169.Top
