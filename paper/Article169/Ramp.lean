import Article169.Moment
import Article169.First

/-! A logarithmic triangular weight on odd integers. A step of length two
gives a bound with leading coefficient 1/4 for the harmonic sum. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
open scoped Classical
namespace Article169.Moment
open Finset Sift Real

def gap (L : ℝ) (n : ℕ) := max (L - log n) 0
def ramp (L : ℝ) (n : ℕ) := gap L n / n

theorem step (L : ℝ) (n : ℕ) (hn : 1 ≤ n) :
    4 * ramp L (n+2) + (gap L (n+2))^2 ≤ (gap L n)^2 := by
  have h : (0:ℝ) < n := by exact_mod_cast hn
  have ht : (0:ℝ) < ↑(n+2:ℕ) := by positivity
  have hi := log_le_sub_one_of_pos (div_pos h ht)
  rw [log_div h.ne' ht.ne'] at hi
  have hstep : (2:ℝ)/↑(n+2:ℕ) ≤ log ↑(n+2:ℕ) - log n := by
    have he : (2:ℝ)/↑(n+2:ℕ) + n/↑(n+2:ℕ) = 1 := by
      rw [← add_div,div_eq_iff ht.ne']
      push_cast
      ring
    linarith only [hi,he]
  unfold ramp
  by_cases ha : L ≤ log ↑(n+2:ℕ)
  · rw [show gap L (n+2) = 0 by exact max_eq_right (sub_nonpos.mpr ha)]
    simpa using sq_nonneg (gap L n)
  have hb : 0 ≤ gap L (n+2) := le_max_right _ _
  have hc : gap L (n+2) + 2/↑(n+2:ℕ) ≤ gap L n := by
    unfold gap
    rw [max_eq_left (sub_nonneg.mpr (le_of_not_ge ha))]
    exact le_trans (by linarith only [hstep] : _ ≤ L-log n) (le_max_left _ _)
  calc
    _ ≤ (gap L (n+2) + 2/↑(n+2:ℕ))^2 := by
      rw [add_sq]
      have e : 4 * (gap L (n+2) / ↑(n+2:ℕ)) =
          2 * gap L (n+2) * (2/↑(n+2:ℕ)) := by ring
      linarith only [e,sq_nonneg ((2:ℝ)/↑(n+2:ℕ))]
    _ ≤ _ := pow_le_pow_left₀ (by positivity) hc _

theorem odd_range {L : ℝ} (hL : 0 ≤ L) (n : ℕ) :
    4 * (∑ i ∈ range (n+1), ramp L (2*i+1)) + (gap L (2*n+1))^2 ≤ 4*L + L^2 := by
  induction n with
  | zero => simp [ramp,gap,max_eq_left hL]
  | succ n ih =>
    have h := step L (2*n+1) (by omega)
    rw [sum_range_succ,show 2*n.succ+1 = 2*n+1+2 by omega]
    linarith only [ih,h]

theorem odd_sum {L : ℝ} (hL : 0 ≤ L) (s : Finset ℕ) (hs : ∀ n ∈ s, Odd n) :
    4 * (∑ n ∈ s, ramp L n) ≤ 4*L + L^2 := by
  let b := s.sup id
  have sub : s ⊆ (range (b+1)).image (fun i => 2*i+1) := by
    intro n hn
    have hl : n ≤ b := le_sup (f:=id) hn
    obtain ⟨i,rfl⟩ := hs n hn
    exact mem_image.mpr ⟨i,mem_range.mpr (by omega),rfl⟩
  have h := sum_le_sum_of_subset_of_nonneg (f:=ramp L) sub fun i _ _ =>
    div_nonneg (le_max_right _ _) (Nat.cast_nonneg i)
  rw [sum_image (by intro i _ j _ hij; dsimp at hij; omega)] at h
  linarith only [h,odd_range hL b,sq_nonneg (gap L (2*b+1))]

theorem mass_le (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p) (ho : 2 ∉ s)
    (a : ℝ) (ha : 0 < a) (h : ∑ p ∈ s, log p / (p+1) ≤ a) :
    mass s ≤ a + 2 := by
  have ht (t : Finset ℕ) (ht : t ∈ s.powerset) :
      (modulus t).primeFactors = t :=
    Nat.primeFactors_prod (fun p hp => hs p (mem_powerset.mp ht hp))
  have odd : ∀ n ∈ s.powerset.image modulus, Odd n := by
    intro n hn
    obtain ⟨t,h,rfl⟩ := mem_image.mp hn
    refine Nat.not_even_iff_odd.mp fun he => ?_
    have hm := mp (fun p hp => hs p (mem_powerset.mp h hp))
    have hw := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,even_iff_two_dvd.mp he,hm.ne'⟩
    rw [ht t h] at hw
    exact ho (mem_powerset.mp h hw)
  have u := odd_sum (show 0 ≤ 2*a by positivity) _ odd
  rw [sum_image (by
    intro i hi j hj hij
    exact (ht i hi).symm.trans ((congrArg Nat.primeFactors hij).trans (ht j hj)))] at u
  have hh : (∑ t ∈ s.powerset, (2*a - log (modulus t))*recip t) ≤
      ∑ t ∈ s.powerset, ramp (2*a) (modulus t) := by
    refine sum_le_sum fun t _ => ?_
    rw [recip,← mul_div_assoc,mul_one]
    exact div_le_div_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _)
  simp only [sub_mul,sum_sub_distrib,← mul_sum,← mass_expand,moment s hs] at hh
  have hm : 0 ≤ mass s := by unfold mass; positivity
  apply le_of_mul_le_mul_left _ ha
  linarith only [hh,u,mul_le_mul_of_nonneg_left h hm]
end Article169.Moment
