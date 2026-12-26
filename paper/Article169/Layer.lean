import Article169.PMom
import Article169.M59
import Article169.M60
import Article169.M61
import Article169.M62
import Article169.M63
import Article169.M64
import Article169.M65
import Article169.M66

/-! Uniform prime moments and effective local corrections. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2100000
open scoped Classical
namespace Article169.Layer
open Finset Real M50 PMom M62
variable {N : ℕ}

theorem endpoint (hn : threshold ≤ N) :
    F (T N) = ∑ p ∈ (Level.cap N).primesLE, log p / (p:ℝ) := by
  rw [F,cap_eq hn]

theorem layer (hn : threshold ≤ N) (j : ℕ) :
    |(T N)^j * F (T N) - PMom.B N j - ((j:ℝ)/(j+1))*(T N)^(j+1)| ≤ 10 * (T N)^j := by
  have ht : 0 < T N := by linarith only [T_gt hn]
  by_cases hj : j = 0
  · subst j
    simp [endpoint hn,PMom.B]
  have hj' : 1 ≤ j := by omega
  let s := (Level.cap N).primesLE
  let w : ℕ → ℝ := fun p => log p / (p:ℝ)
  let x : ℕ → ℝ := fun p => log p
  let f : ℝ → ℝ := fun u => ∑ p ∈ s, if x p ≤ u then w p else 0
  have hi := M60.layer_integrable s w x (T N) j
  have eq := M60.layer_integral s w x ht hj' (fun _ hp => log_bounds hn hp)
  have hb : ∀ u ∈ Set.Icc (0:ℝ) (T N), u - 10 ≤ f u ∧ f u ≤ u + 10 := by
    intro u hu
    have he : F u = f u := F_eq_sum hn hu.2
    rw [← he]
    exact M59.F_bounds hu.1
  have hm := M61.weighted_integral_bound ht hj' hb hi
  rw [eq] at hm
  have hsum : (∑ p ∈ s, w p * (T N ^ j - (x p) ^ j)) = T N ^ j * F (T N) - PMom.B N j := by
    rw [endpoint hn,PMom.B,mul_sum,← sum_sub_distrib]
    refine sum_congr rfl fun p _ => ?_
    dsimp only [x,w]
    ring
  rwa [hsum] at hm

theorem prime_moments (hn : threshold ≤ N) (j : ℕ) :
    |W N (j+1) - 2 / ((j:ℝ)+1)| ≤ 0.0001 :=
  PMom.normalize j (T_gt hn) (M59.F_bounds (by linarith only [T_gt hn])) (layer hn j)

theorem local_bounds (hn : threshold ≤ N) (he : Even N) :
    1.999 ≤ mu N (S N) ∧ V N (S N) ≤ 1.001 ∧
      0.66 ≤ C N (S N) ∧ K N (S N) ≤ 0.51 := by
  have h1 := (abs_le.mp (prime_moments hn 0)).1
  have h2 := (abs_le.mp (prime_moments hn 1)).2
  have h3 := (abs_le.mp (prime_moments hn 2)).1
  have h4 := (abs_le.mp (prime_moments hn 3)).2
  norm_num at h1 h2 h3 h4
  have hd := M63.divisor_bound hn
  obtain ⟨hm,hv,hk⟩ := M65.bounds hn he (by linarith only [h1])
    (by linarith only [h2]) (by linarith only [h4]) hd
  exact ⟨hm,hv,M66.C_lower hn he (by linarith only [h3]) hd (M64.sum_t_div_sq_le hn),hk⟩

end Article169.Layer
