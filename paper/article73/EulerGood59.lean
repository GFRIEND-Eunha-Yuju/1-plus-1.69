import InvModel59
import Mathlib.NumberTheory.LSeries.Dirichlet
/-! Möbius evaluation of the whole good-modulus series, not a bound or a
    conjectural spectral identity. The modulus is unrestricted. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1900000
noncomputable section
open scoped Classical ArithmeticFunction.Moebius LSeries.notation
open DirichletCharacter Review189 Review209.BM Finset
namespace GoldbachBelowTwo.Hydra051.EulerGood59
open InvModel59
variable {q n : ℕ} [NeZero q] {s : ℂ}

def mobRam (n c : ℕ) : ℂ := ∑ p ∈ c.divisorsAntidiagonal,
  (if p.1 ∣ n then (p.1:ℂ) else 0) * (μ p.2:ℂ)

def support (ψ : DirichletCharacter ℂ q) (n j : ℕ) : ℂ :=
  if j ∣ n then ψ j * (j:ℂ) else 0

theorem coeff (ψ : DirichletCharacter ℂ q) (n : ℕ) :
    support ψ n ⍟ (↗ψ * ↗μ) = fun c : ℕ => ψ c * mobRam n c := by
  funext c
  rw [LSeries.convolution_def, mobRam, mul_sum]
  refine sum_congr rfl fun p hp => ?_
  have hp' := (Nat.mem_divisorsAntidiagonal.mp hp).1
  simp only [support, Pi.mul_apply, ← hp', Nat.cast_mul, map_mul]
  split <;> ring

theorem reciprocal (ψ : DirichletCharacter ℂ q) (hs : 1 < s.re) :
    LSeriesHasSum (↗ψ * ↗μ) (2*s) (invL ψ s) := by
  have hs' : 1 < (2*s).re := by simp; linarith
  have hm := DirichletCharacter.LSeriesSummable_mul ψ
    (ArithmeticFunction.LSeriesSummable_moebius_iff.mpr hs')
  have h := DirichletCharacter.LSeries.mul_mu_eq_one ψ hs'
  rw [invL_half ψ hs, LFunction_eq_LSeries ψ hs', inv_eq_of_mul_eq_one_right h]
  exact hm.LSeriesHasSum

theorem lifted (w : Divs q) (χ : DirichletCharacter ℂ (modB w)) {j : ℕ} (h : j.Coprime q) :
    changeLevel (mod_dvd w) χ j = χ j := by
  let u : (ZMod q)ˣ := ZMod.unitOfCoprime j h
  simpa only [u, ZMod.coe_unitOfCoprime, ZMod.cast_natCast (mod_dvd w)] using
    changeLevel_eq_cast_of_dvd χ (mod_dvd w) u

theorem polynomial (w : Divs q) (χ : DirichletCharacter ℂ (modB w))
    (hn : 0 < n) (s : ℂ) :
    LSeriesHasSum (support (changeLevel (mod_dvd w) (χ^2)) n) (2*s) (good w χ n s) := by
  let ψ := changeLevel (mod_dvd w) (χ^2)
  let S := n.divisors.filter (·.Coprime q)
  have h : HasSum (LSeries.term (support ψ n) (2*s))
      (∑ j ∈ S, LSeries.term (support ψ n) (2*s) j) := by
    apply hasSum_sum_of_ne_finset_zero
    intro j hj
    by_cases hz : j = 0
    · simp [hz]
    rw [LSeries.term_of_ne_zero hz, support]
    by_cases hd : j ∣ n
    · have hc : ¬j.Coprime q := fun e => hj (mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hd,hn.ne'⟩,e⟩)
      rw [ite_eq_left hd, MulChar.map_nonunit ψ (by rw [ZMod.isUnit_iff_coprime]; exact hc),zero_mul,zero_div]
    · rw [ite_eq_right hd,zero_div]
  have eq : (∑ j ∈ S, LSeries.term (support ψ n) (2*s) j) = good w χ n s := by
    refine sum_congr rfl fun j hj => ?_
    obtain ⟨hd,hc⟩ := mem_filter.mp hj
    have hj' := Nat.pos_of_mem_divisors hd
    have hjc : (j:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hj'.ne'
    rw [LSeries.term_of_ne_zero hj'.ne', support, ite_eq_left (Nat.mem_divisors.mp hd).1,
        show ψ j = (χ^2) j from lifted w _ hc, powAtom,
        show 2*(s-1/2) = 2*s-1 by ring, Complex.cpow_sub _ _ hjc, Complex.cpow_one, div_div_eq_mul_div]
  rw [eq] at h
  exact h

theorem good_series (w : Divs q) (χ : DirichletCharacter ℂ (modB w)) (hn : 0 < n) (hs : 1 < s.re) :
    LSeriesHasSum (fun c : ℕ => changeLevel (mod_dvd w) (χ^2) c * mobRam n c) (2*s)
      (invL (changeLevel (mod_dvd w) (χ^2)) s * good w χ n s) := by
  have h := (polynomial w χ hn s).convolution (reciprocal (changeLevel (mod_dvd w) (χ^2)) hs)
  rw [coeff, mul_comm (good _ _ _ _)] at h
  exact h

#print axioms good_series
end GoldbachBelowTwo.Hydra051.EulerGood59
