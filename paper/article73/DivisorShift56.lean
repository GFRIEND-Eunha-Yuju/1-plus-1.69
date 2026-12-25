import ExactAxis53
import GcdBookDiv208
/-! A finite oldspace computation. It uses the regular large sieve only on
    divisors of the level. No pointwise n^θ bound on a full spectral sum
    is an input. The coefficient decomposition remains a mathematical input. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
noncomputable section
open Finset Geo208.BookSieve Audit236 GoldbachBelowTwo.V7Port.Lichtman
namespace GoldbachBelowTwo.Hydra051.Shift56

variable {ι : Type} {J : ℝ → Finset ι} {W : ι → ℝ} {x : ι → ℕ → ℂ}
  {C d Y θ K : ℝ} {q h n : ℕ}

/-- Only columns b dividing both h and q are needed; τ(h) bounds their count. -/
def small (q h : ℕ) := h.divisors.filter fun b => b ∣ q

/-- `u` includes the square root of the positive spectral weight. An orthonormal
    change of basis is allowed before applying a linear coefficient identity. -/
def OldBlock (q h : ℕ) (θ : ℝ) (V : ℕ → ℝ) : Prop :=
  ∃ (I : Type) (S : Finset I) (u : I → ℕ → ℂ),
    (∀ b : ℕ, 0 < b → V b = ∑ i ∈ S, ‖u i b‖^2) ∧
    ∀ i ∈ S, ∃ a : ℕ → ℂ,
      (∀ b ∈ small q h, ‖a b‖ ≤ (h.divisors.card:ℝ) * (h:ℝ)^θ) ∧
      u i h = ∑ b ∈ small q h, a b * u i b

theorem small_cost (hz : 1 ≤ q) (hd : 0 < d) (hc : 0 < C) (hy : 1 ≤ Y)
    (hn : 0 < n) (hnq : n ∣ q) :
    rhs26 C d Y ((n:ℝ)/2) q 1 q ≤ 2*C*(q:ℝ)^d*Y^2 := by
  have hq : 1 ≤ (q:ℝ) := by exact_mod_cast hz
  have hp : 0 < (q:ℝ) := by linarith
  have hle : (n:ℝ) ≤ q := by exact_mod_cast Nat.le_of_dvd hz hnq
  have ha : ((n:ℝ)/2)^(1+d) / q ≤ (q:ℝ)^d := by
    apply (div_le_iff₀ hp).mpr
    have hn0 : 0 < (n:ℝ) := by exact_mod_cast hn
    calc
      _ ≤ (q:ℝ)^(1+d) := Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)
      _ = _ := by rw [Real.rpow_add hp,Real.rpow_one,mul_comm]
  rw [rhs26,den_gcd hz (Or.inl rfl),Nat.cast_one,Real.sqrt_one,one_mul,one_mul]
  have h1 := le_mul_of_one_le_left (sq_nonneg Y) (Real.one_le_rpow hq hd.le)
  have h2 := le_mul_of_one_le_right (Real.rpow_nonneg hp.le d) (one_le_pow₀ hy (n:=2))
  exact (mul_le_mul_of_nonneg_left (add_le_add h1 (ha.trans h2)) hc.le).trans_eq (by ring)

theorem row_sum {V : ℕ → ℝ} (hh : 0 < h) (old : OldBlock q h θ V)
    {B : ℝ} (hB : 0 ≤ B) (price : ∀ b ∈ small q h, V b ≤ B) :
    V h ≤ (h.divisors.card:ℝ)^4 * ((h:ℝ)^θ)^2 * B := by
  classical
  obtain ⟨I,S,u,gram,rep⟩ := old
  let D := small q h
  let τ : ℝ := h.divisors.card
  let A : ℝ := τ * (h:ℝ)^θ
  have hτ : 0 ≤ τ := Nat.cast_nonneg _
  have hD : (D.card:ℝ) ≤ τ := Nat.cast_le.mpr (card_filter_le _ _)
  have row (i : I) (hi : i ∈ S) : ‖u i h‖^2 ≤ (τ*A^2) * ∑ b ∈ D, ‖u i b‖^2 := by
    obtain ⟨a,ha,e⟩ := rep i hi
    have hc : (∑ b ∈ D, ‖a b‖^2) ≤ τ*A^2 := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_right hD (sq_nonneg A))
      simpa only [nsmul_eq_mul] using sum_le_card_nsmul D (fun b => ‖a b‖^2) (A^2)
        (fun b hb => pow_le_pow_left₀ (norm_nonneg _) (ha b hb) 2)
    rw [e]
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le D (fun b => a b * u i b)) 2).trans ?_
    simp only [norm_mul]
    exact (sum_mul_sq_le_sq_mul_sq D (fun b => ‖a b‖) (fun b => ‖u i b‖)).trans
      (mul_le_mul_of_nonneg_right hc (by positivity))
  have tot : (∑ b ∈ D, ∑ i ∈ S, ‖u i b‖^2) ≤ τ*B := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hD hB)
    simp only [← nsmul_eq_mul]
    apply sum_le_card_nsmul
    intro b hb
    rw [← gram b (Nat.pos_of_mem_divisors (mem_filter.mp hb).1)]
    exact price b hb
  rw [gram h hh]
  refine (sum_le_sum row).trans ?_
  rw [← mul_sum,sum_comm]
  refine (mul_le_mul_of_nonneg_left tot (by positivity : 0 ≤ τ*A^2)).trans_eq ?_
  unfold A τ
  ring

/-- d is unchanged. The factor q^d pays for all low columns; h^d pays
    for τ(h)^4. The constant is chosen before the level and the window. -/
theorem lift (hz : 1 ≤ q) (hd : 0 < d) (hc : 0 < C) (hy : 1 ≤ Y) (hh : 0 < h)
    (hK : 0 < K) (tau : ∀ b : ℕ, 0 < b → (b.divisors.card:ℝ) ≤ K * (b:ℝ)^(d/4))
    (band : Band26 J W x q q C d) (hw : ∀ i, 0 ≤ W i)
    (old : OldBlock q h θ (point (J Y) W x)) :
    point (J Y) W x h ≤ (2*C*K^4) * ((q:ℝ)*h*Y)^d * Y^2 * (h:ℝ)^(2*θ) := by
  have hz' : 0 < (q:ℝ) := by exact_mod_cast hz
  have hh' : 0 < (h:ℝ) := by exact_mod_cast hh
  have price : ∀ b ∈ small q h, point (J Y) W x b ≤ 2*C*(q:ℝ)^d*Y^2 := by
    intro b hb
    obtain ⟨hb,hbq⟩ := mem_filter.mp hb
    have bp := Nat.pos_of_mem_divisors hb
    exact (band.spike hw hy bp).trans (small_cost hz hd hc hy bp hbq)
  have tt : (h.divisors.card:ℝ)^4 ≤ K^4 * (h:ℝ)^d := by
    refine (pow_le_pow_left₀ (by positivity) (tau h hh) 4).trans_eq ?_
    rw [mul_pow,← Real.rpow_mul_natCast hh'.le,show d/4 * ((4:ℕ):ℝ) = d by push_cast; ring]
  have inc : (q:ℝ)^d * (h:ℝ)^d ≤ ((q:ℝ)*h*Y)^d := by
    rw [← Real.mul_rpow hz'.le hh'.le]
    exact Real.rpow_le_rpow (by positivity) (le_mul_of_one_le_right (by positivity) hy) hd.le
  refine (row_sum hh old (by positivity) price).trans ?_
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right tt
    (sq_nonneg _)) (by positivity : 0 ≤ 2*C*(q:ℝ)^d*Y^2)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left inc (by positivity : 0 ≤ 2*C*K^4)) (sq_nonneg Y))
    (Real.rpow_nonneg hh'.le (2*θ)))
  rw [show 2*θ = θ*((2:ℕ):ℝ) by push_cast; ring, Real.rpow_mul_natCast hh'.le]
  exact le_of_eq (by ring)

#print axioms small_cost
#print axioms row_sum
#print axioms lift
end GoldbachBelowTwo.Hydra051.Shift56
