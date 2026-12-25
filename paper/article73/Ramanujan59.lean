import EulerGood59
import Fibres209
/-! Identify the Möbius coefficients with signed reduced-residue sums. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1900000
noncomputable section
open scoped Classical ArithmeticFunction.Moebius LSeries.notation
open DirichletCharacter Review189 Review209.BM Finset
namespace GoldbachBelowTwo.Hydra051.Ramanujan59
open InvModel59 EulerGood59

theorem mobRam_eq_ram (n c : ℕ) : mobRam n c = Review209.ram 1 (n:ℤ) c := by
  by_cases hz : c = 0
  · simp [hz, mobRam, Review209.ram]
  let g : ℕ → ℂ := fun d => if d ∣ n then (d:ℂ) else 0
  have h : ∀ d > 0, ∑ i ∈ d.divisors, Review209.ram 1 (n:ℤ) i = g d := by
    intro d hd
    simpa only [Int.natAbs_natCast, g] using Review209.ram_sum (n:ℤ) hd
  refine Eq.trans ?_ (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq.mp h c (Nat.pos_of_ne_zero hz))
  unfold mobRam
  refine Finset.sum_equiv (Equiv.prodComm ℕ ℕ) ?_ ?_
  · rintro ⟨a,b⟩
    simp only [Nat.mem_divisorsAntidiagonal, Equiv.prodComm_apply, Prod.swap_prod_mk, mul_comm a b]
  · rintro ⟨a,b⟩ _
    exact mul_comm _ _

theorem signed_series {q n : ℕ} [NeZero q] {s : ℂ} (w : Divs q)
    (χ : DirichletCharacter ℂ (modB w)) (hn : 0 < n) (hs : 1 < s.re) :
    LSeriesHasSum (fun c : ℕ => changeLevel (mod_dvd w) (χ^2) c * Review209.ram 1 (n:ℤ) c) (2*s)
      (invL (changeLevel (mod_dvd w) (χ^2)) s * good w χ n s) := by
  simpa only [mobRam_eq_ram] using good_series w χ hn hs

#print axioms signed_series
end GoldbachBelowTwo.Hydra051.Ramanujan59
