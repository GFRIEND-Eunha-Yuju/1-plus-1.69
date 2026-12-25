import Article169.Joint

/-! A finite first moment for the squarefree Euler product. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
open scoped Classical
namespace Article169.Moment
open Sift Finset Real

def mass (s : Finset ℕ) : ℝ := ∏ p ∈ s, (1 + 1/(p:ℝ))
def recip (t : Finset ℕ) : ℝ := 1/(modulus t:ℝ)

theorem mass_expand (s : Finset ℕ) :
    mass s = ∑ t ∈ s.powerset, recip t := by
  unfold mass recip modulus
  rw [prod_one_add]
  simp only [prod_div_distrib,prod_const_one,Nat.cast_prod]

theorem mp {t : Finset ℕ} (hs : ∀ p ∈ t, Nat.Prime p) :
    0 < modulus t := prod_pos fun p hp => (hs p hp).pos

theorem moment (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p) :
    ∑ t ∈ s.powerset, log (modulus t) * recip t =
      mass s * ∑ p ∈ s, log p / (p+1) := by
  induction s using Finset.induction_on with
  | empty => simp [modulus]
  | @insert p s hp ih =>
    have hpr := hs p (mem_insert_self p s)
    have hp0 : (0:ℝ) < p := by exact_mod_cast hpr.pos
    have hs' : ∀ q ∈ s, Nat.Prime q := fun q h => hs q (mem_insert_of_mem h)
    have he : ∀ t ∈ s.powerset,
        log (modulus (insert p t)) * recip (insert p t) =
        (log p / p) * recip t + (1/(p:ℝ)) * (log (modulus t) * recip t) := by
      intro t ht
      have ht' : p ∉ t := fun h => hp (mem_powerset.mp ht h)
      have htm : (0:ℝ) < modulus t := by
        exact_mod_cast mp (fun q h => hs' q (mem_powerset.mp ht h))
      have hmod : modulus (insert p t) = p * modulus t := prod_insert ht'
      rw [recip,hmod,Nat.cast_mul, Real.log_mul hp0.ne' htm.ne',recip]
      ring
    rw [sum_powerset_insert hp, sum_congr rfl he,sum_add_distrib,← mul_sum,
      ← mul_sum,← mass_expand,ih hs',sum_insert hp]
    have hm : mass (insert p s) = (1+1/(p:ℝ))*mass s := prod_insert hp
    rw [hm]
    field_simp
    ring
end Article169.Moment
