import Route52.J01a
import Route52.J02a
import Route52.J04a
import Route52.Book52

/-! The diagonal band has two different prime factors. Ordered pairs
off the prime diagonal represent each of its incidences exactly twice. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 5000000
open scoped Classical
namespace Article169.Pair52
open Finset Tables Sift J04a Book52
variable {N i j : ℕ} {r : Row}

def multiplicity (i j : ℕ) : ℝ := if i = j then 2 else 1
def pair (N a b : ℕ) := sumAP N (small N ordinary)
  (V04.mark N b (V04.mark N a (fun _ => 1)))

theorem same (N i : ℕ) :
    ∑ a ∈ bandPrimes N i, pair N a a =
    ∑ p ∈ pool N, if rough N (N-p) then ((marks N (N-p)).count i:ℝ) else 0 := by
  simp only [pair, expand _ _ _ (is_prime N ordinary)]
  rw [sum_comm]
  refine sum_congr rfl fun p hp => ?_
  have hc : rough N (N-p) ↔ ∀ q ∈ small N ordinary, ¬q ∣ N-p := root_iff hp ordinary
  by_cases h : rough N (N-p)
  · rw [ite_eq_left h, count_band hp h, ← sum_boole]
    simp only [Sift.indicator, ← hc, ite_eq_left h,one_mul,V04.mark]
    refine sum_congr rfl fun a _ => ?_
    by_cases ha : a ∣ N-p <;> simp [ha]
  · simp [Sift.indicator, ← hc,h]

private theorem twice (n : ℕ) : 2 * (n.choose 2 : ℝ) + n = (n:ℝ)*n := by
  induction n with
  | zero => norm_num
  | succ k ih =>
    rw [Nat.choose_succ_succ k 1,Nat.choose_one_right]
    push_cast
    linarith only [ih]

theorem diagonal (hr : r ∈ rows) (hi : i < 16) (hk : r.key = [i,i]) :
    2 * obs N r = ∑ a ∈ bandPrimes N i, ∑ b ∈ (bandPrimes N i).erase a, pair N a b := by
  refine add_right_cancel (show _ + (∑ a ∈ bandPrimes N i, pair N a a) = _ + _ from ?_)
  conv_rhs =>
    rw [← sum_add_distrib]
  have h₁ : ∑ a ∈ bandPrimes N i,
      ((∑ b ∈ (bandPrimes N i).erase a, pair N a b) + pair N a a) =
      ∑ a ∈ bandPrimes N i, ∑ b ∈ bandPrimes N i, pair N a b :=
    sum_congr rfl fun a ha => sum_erase_add _ _ ha
  rw [h₁,same,obs,row_pool,mul_sum,← sum_add_distrib]
  refine Eq.trans ?_ (pairs_eq N i i)
  refine sum_congr rfl fun p _ => ?_
  rw [term,J02a.incidence_diag_of_mem _ i hi r hr hk,Int.cast_natCast]
  split
  · exact twice _
  · ring

theorem exact_row (N : ℕ) (hr : r ∈ rows) (hij : i ≤ j) (hj : j < 16) (hk : r.key = [i,j]) :
    multiplicity i j * obs N r =
    ∑ a ∈ bandPrimes N i, ∑ b ∈ (bandPrimes N j).erase a, pair N a b := by
  rcases hij.eq_or_lt with h|h
  · subst j
    simpa [multiplicity] using (diagonal (N:=N) hr hj hk)
  rw [multiplicity,ite_eq_right h.ne,one_mul]
  refine Eq.trans ?_ (show (∑ a ∈ bandPrimes N i, ∑ b ∈ bandPrimes N j, pair N a b) =
      ∑ a ∈ bandPrimes N i, ∑ b ∈ (bandPrimes N j).erase a, pair N a b from ?_)
  · refine Eq.trans ?_ (pairs_eq N i j)
    rw [obs,row_pool]
    refine sum_congr rfl fun p _ => ?_
    rw [term,J01a.incidence_pair (marks N (N-p)) (List.pairwise_insertionSort _ _) h hj r hk,
      J02a.pair_sign r hr (by rw [hk]; rfl),one_mul,Int.cast_mul,Int.cast_natCast,Int.cast_natCast]
  · refine sum_congr rfl fun a ha => ?_
    rw [erase_eq_of_notMem (show a ∉ bandPrimes N j from fun hb => distinct h.ne ha hb rfl)]

def price (N : ℕ) (lo : ℝ) (u : ℕ → ℕ → ℕ → ℝ) (a b : ℕ) :=
  V04.restricted N lo (fun _ => 1) (a*b) -
    (∑ q ∈ V04.band N lo ordinary, V04.restricted N (u a b q) (fun _ => 1) (a*b*q)) +
    ∑ q ∈ V04.band N lo ordinary, ∑ l ∈ V04.band N (u a b q) (V04.size N q),
      V04.restricted N (V04.size N l) (fun _ => 1) (a*b*q*l)

theorem buchstab (N : ℕ) (hr : r ∈ rows) (hij : i ≤ j) (hj : j < 16) (hk : r.key = [i,j])
    {lo : ℝ} (hl : lo ≤ ordinary) (u : ℕ → ℕ → ℕ → ℝ)
    (hu : ∀ a ∈ bandPrimes N i, ∀ b ∈ (bandPrimes N j).erase a,
      ∀ q ∈ V04.band N lo ordinary, u a b q ≤ V04.size N q) :
    multiplicity i j * obs N r =
      ∑ a ∈ bandPrimes N i, ∑ b ∈ (bandPrimes N j).erase a, price N lo u a b := by
  rw [exact_row N hr hij hj hk]
  refine sum_congr rfl fun a ha => sum_congr rfl fun b hb => ?_
  obtain ⟨hne,hb'⟩ := mem_erase.mp hb
  exact V04.two_marks (fun _ => 1) (mem_filter.mp (mem_filter.mp ha).1).2
    (mem_filter.mp (mem_filter.mp hb').1).2 hne.symm
    (mem_filter.mp ha).2.2 (mem_filter.mp hb').2.2 hl (u a b) (hu a ha b hb)

end Article169.Pair52
