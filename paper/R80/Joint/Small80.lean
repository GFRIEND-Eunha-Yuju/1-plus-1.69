import Grid80
import A80N05

/-! A proof at the printed threshold now only needs the principal term
and primitive conductors at most 10^30 (log x)^7. One possible real
secondary term is allowed on the same interval. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 5000000
open scoped Classical
namespace Article169.Small80
open Real Finset LeanLab.PNTPort BV Wider51 A78N12
open A80N05 (Pair active small packet low spike proj)
variable {N k : ℕ} {r : Pair} {β σ x : ℝ}

def bill (N : ℕ) (x : ℝ) (f : Pair → ℝ) :=
  |Chebyshev.psi x - x| + small N x f

theorem at_node (hn : threshold ≤ N) (hk : k ≠ 0) :
    2 ≤ (node N k:ℝ) ∧ 10^38 ≤ log (node N k) ∧
    A80N05.large (node N k) ≤ 0.00000005 * node N k / log (node N k) ^ 2 := by
  have hm : (2:ℝ) ≤ node N k := by exact_mod_cast
    (le_trans (by decide : 2 ≤ 9) (Power79.node_large hn hk))
  have hl : 10^38 ≤ log (node N k) := by
    linarith only [Grid80.tall hn,A80N05.node_log hn hk]
  exact ⟨hm,hl,Large80.estimate hm (by linarith only [hl])⟩

def Principal (N : ℕ) := ∀ k ∈ Nodes78.indices N, k ≠ 0 →
  bill N (node N k) (fun _ ↦ 0) ≤ 0.08794995 * node N k / log (node N k) ^ 2

theorem pooled (hn : threshold ≤ N) (he : Even N) (h : Principal N) :
    Joint.Pooled N 1.699998 ∧ Budget64.rowFee N ≤ 1.699998 := by
  apply A80N05.pooled hn he
  intro k hi hk
  refine (add_le_add (h k hi hk) (at_node hn hk).2.2).trans_eq ?_
  ring

theorem locate (hn : threshold ≤ N) (he : Even N) (h : ¬ Joint.Pooled N 1.699998) :
    ∃ k ∈ Nodes78.indices N, k ≠ 0 ∧ 0.08794995 * node N k / log (node N k) ^ 2 <
      bill N (node N k) (fun _ ↦ 0) := by
  have hh : ¬ Principal N := fun hp ↦ h (pooled hn he hp).1
  unfold Principal at hh
  push Not at hh
  exact hh

theorem exceptional (hn : threshold ≤ N) (he : Even N) (hr : r ∈ packet (capN N))
    (hβ : 1/2 ≤ β) (hb : β ≤ 1) (hs : |σ| ≤ 1)
    (hc : (Squarefree r.1 ∧ 10^20 ≤ r.1) ∨ ¬ r.1.Coprime N ∨ Decay79.Decays N r.1 β)
    (ht : (r.1:ℝ) ≤ 10^30 * (0.99999 * log N)^7)
    (h : ∀ k ∈ Nodes78.indices N, k ≠ 0 →
      bill N (node N k) (spike r (Power79.value β σ (node N k))) ≤
        0.08774995 * node N k / log (node N k)^2) :
    Joint.Pooled N 1.699998 ∧ Budget64.rowFee N ≤ 1.699998 := by
  apply A80N05.pooled_spike hn he hr hβ hb hs hc
  · intro k _ hk
    have hp := log_natCast_nonneg N
    exact ht.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (A80N05.node_log hn hk) 7) (by positivity))
  intro k hi hk
  refine (add_le_add (h k hi hk) (at_node hn hk).2.2).trans_eq ?_
  ring

theorem mass (N : ℕ) (x : ℝ) :
    ∑ p ∈ low N x, (p.1.totient:ℝ)⁻¹ ≤ Large80.bound x ∨ log x < 0 := by
  by_cases h : log x < 0
  · exact .inr h
  left
  have hL : 0 ≤ log x := le_of_not_gt h
  let Q := ⌊Large80.bound x⌋₊
  let grid : Finset Pair := (Icc 1 Q).sigma (fun d => (univ : Finset (DirichletCharacter ℂ d)))
  have hs : low N x ⊆ grid := by
    intro p hp
    obtain ⟨ha,hh⟩ := mem_filter.mp hp
    have ht := (A80N05.in_packet.mp (mem_filter.mp ha).1).1
    exact mem_sigma.mpr ⟨mem_Icc.mpr ⟨by omega,Nat.le_floor hh⟩,mem_univ _⟩
  refine (sum_le_sum_of_subset_of_nonneg (f:=fun p : Pair ↦ (p.1.totient:ℝ)⁻¹)
    hs (by intros; positivity)).trans ?_
  unfold grid
  rw [sum_sigma]
  refine le_trans (b := ∑ _d ∈ Icc 1 Q, (1:ℝ)) (sum_le_sum fun d hd ↦ ?_) ?_
  · have hd1 := (mem_Icc.mp hd).1
    have : NeZero d := ⟨by omega⟩
    have ht : (d.totient:ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hd1).ne'
    simp only [sum_const, nsmul_eq_mul,card_univ,← Nat.card_eq_fintype_card,
      DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ d,mul_inv_cancel₀ ht,le_refl]
  · rw [sum_const,Nat.card_Icc,nsmul_eq_mul,mul_one,Nat.add_sub_cancel]
    exact Nat.floor_le (by unfold Large80.bound; positivity)

theorem uniform {f : Pair → ℝ} (hx : 0 < x) (hl : 10^38 ≤ log x)
    (h0 : |Chebyshev.psi x - x| ≤ 0.08 * x / log x ^ 2)
    (h : ∀ p ∈ low N x, |proj x N p - f p| ≤ x / log x ^ 10) :
    bill N x f ≤ 0.08000001 * x / log x ^ 2 := by
  have hl0 : 0 < log x := by linarith
  have hw := (mass N x).resolve_right (not_lt.mpr hl0.le)
  have hm : small N x f ≤ x / log x ^ 10 * Large80.bound x := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hw (by positivity))
    rw [mul_sum]
    exact sum_le_sum fun p hp ↦ by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (h p hp) (by positivity)
  have ht : x / log x ^ 10 * Large80.bound x ≤ 0.00000001 * x / log x ^ 2 := by
    unfold Large80.bound
    field_simp
    linarith only [hl]
  refine (add_le_add h0 (hm.trans ht)).trans_eq ?_
  ring

#print axioms pooled
#print axioms exceptional
#print axioms uniform
end Article169.Small80
