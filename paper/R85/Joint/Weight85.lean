import High85

/-! Specialize to the tower range and the moduli in the row sieve.
Only primitive conductors above U are charged here. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000
open scoped Classical
namespace Article169.Product85
open Finset Real Wider51 LeanLab.PNTPort BV
open A80N05 (Pair atMod active packet)
variable {N : ℕ}

def U (N : ℕ) : ℝ := 10^30 * log N ^ 7
def w (N : ℕ) := ⌈(log N * U N) ^ 2⌉₊

theorem sizeU (hn : threshold ≤ N) : 1 ≤ U N := by
  have h : 1 ≤ log N := by linarith only [Sector.at_tower hn]
  unfold U
  exact one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ h)

theorem w_upper (hn : threshold ≤ N) : log (w N) ≤ 0.01 * log N := by
  have h := Sector.at_tower hn
  have hl : 1 ≤ log N := by linarith
  have hl' : 0 < log N := by linarith
  have hu := sizeU hn
  have hu' : 0 < U N := by linarith
  have h1 : 1 ≤ (log N * U N) ^ 2 :=
    one_le_pow₀ (one_le_mul_of_one_le_of_one_le hl hu)
  have h2 : (w N:ℝ) < (log N * U N) ^ 2 + 1 := Nat.ceil_lt_add_one (by positivity)
  have hw : 0 < (w N:ℝ) := lt_of_lt_of_le (by positivity) (Nat.le_ceil _)
  refine (log_le_log hw (show (w N:ℝ) ≤ 2 * (log N * U N)^2 by linarith)).trans ?_
  rw [log_mul (by norm_num) (by positivity), log_pow, log_mul hl'.ne' hu'.ne']
  unfold U
  rw [log_mul (by positivity) (by positivity), log_pow, log_pow]
  norm_num only [Nat.cast_ofNat]
  have h3 := log_le_log hl' (show log N ≤ 1 + log N by linarith)
  linarith only [h, h3, Sector.log_cut h, log_two_lt_d9,
    log_le_sub_one_of_pos (show (0:ℝ)<10 by norm_num)]

theorem large_factor (hn : threshold ≤ N) {r : ℕ} (hr : r ∈ OffDiagonal.outer N) :
    w N < r := by
  obtain ⟨hr,hlog⟩ := mem_filter.mp hr
  by_contra! h
  have hp : (0:ℝ) < r := by exact_mod_cast (mem_filter.mp hr).2.pos
  linarith only [hlog, log_le_log hp (Nat.cast_le.mpr h), w_upper hn, Sector.at_tower hn]

theorem rangeQ (hn : threshold ≤ N) : (capN N:ℝ) ≤ √N / U N := by
  have hl := Sector.at_tower hn
  have hp : (0:ℝ) < N := by exact_mod_cast (show 0 < N by have := above hn; omega)
  have hu := sizeU hn
  have h := A80N05.coverage hn (x := N) le_rfl hp (by linarith)
  exact (Nat.cast_le.mpr h).trans (Nat.floor_le (div_nonneg (sqrt_nonneg _) (by
    change 0 ≤ U N; linarith)))

def largeMod (N : ℕ) (F : Pair → ℝ) :=
  ∑ q ∈ slice N, (q.totient:ℝ)⁻¹ *
    ∑ p ∈ atMod (capN N) q, if U N < p.1 then F p else 0

theorem weight (hn : threshold ≤ N) (he : Even N)
    (f g : ℕ → ℂ) (hf : ∀ n, ‖f n‖ ≤ 1) (hg : ∀ n, ‖g n‖ ≤ 1) :
    largeMod N (fun p => ‖cut f g N (w N) p.2‖) ≤
      (N:ℝ) / (10^25 * log N ^ 4) := by
  have hL := Sector.at_tower hn
  have hL0 : 0 < log N := by linarith
  have hN : (2:ℝ) ≤ N := by exact_mod_cast above hn
  have hU := sizeU hn
  have hU0 : 0 < U N := by linarith
  have hw : log N * U N ≤ √(w N) :=
    (le_sqrt (by positivity) (by positivity)).mpr (Nat.le_ceil _)
  have h := large f g hf hg hN (by linarith) hU hw (rangeQ hn)
  let F : Pair → ℝ := fun p => if U N < p.1 then ‖cut f g N (w N) p.2‖ else 0
  have hF : ∀ p, 0 ≤ F p := by intro p; unfold F; split <;> positivity
  have hsum : ∑ p ∈ active N, F p / p.1.totient ≤ tail f g N (w N) (capN N) (U N) := by
    have hsub : active N ⊆ primSigma (capN N) :=
      (filter_subset _ _).trans (filter_subset _ _)
    refine (sum_le_sum_of_subset_of_nonneg hsub
      (fun p _ _ => div_nonneg (hF p) (by positivity))).trans_eq ?_
    unfold tail
    rw [sum_filter]
    apply sum_congr rfl
    intro p _
    unfold F
    by_cases h : U N < p.1 <;> simp [h]
  refine (A80N05.weight_sum hn he F hF).trans
    ((mul_le_mul_of_nonneg_left (hsum.trans h) (by positivity)).trans ?_)
  unfold U
  field_simp
  linarith only [hN]

#print axioms large_factor
#print axioms weight
end Article169.Product85
