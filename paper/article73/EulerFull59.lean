import Ramanujan59
/-! The signed product over the two independent modulus variables. No GRH.
    Neither the good term nor the bad term is defined by a spectral formula. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2500000
noncomputable section
open scoped Classical ComplexConjugate LSeries.notation
open DirichletCharacter Review189 Review209.BM Finset
namespace GoldbachBelowTwo.Hydra051.EulerFull59
open InvModel59 EulerGood59 Ramanujan59
variable {q n : ℕ} [NeZero q] {s : ℂ} (w : Divs q) (χ : DirichletCharacter ℂ (modB w))

def primeTo (n : ℕ) (s : ℂ) (c : ℕ) : ℂ :=
  if c.Coprime q then (χ^2) c * Review209.ram 1 (n:ℤ) c / (c:ℂ)^(2*s) else 0

def supported (n : ℕ) (s : ℂ) (b : ℕ) : ℂ :=
  letI : NeZero w.val := ⟨(Nat.pos_of_mem_divisors w.property).ne'⟩
  if hb : 0 < b then
    letI : NeZero b := ⟨hb.ne'⟩
    if Review209.AtLevel w.val b ∧ b.Coprime (q/w.val) then
      χ b * twisted (changeLevel (dvd_mul_left w.val b)
        (changeLevel (Nat.gcd_dvd_left w.val (q/w.val)) χ)) (-(n:ZMod (b*w.val))) /
        (b:ℂ)^(2*s)
    else 0
  else 0

theorem good_sum (hn : 0 < n) (hs : 1 < s.re) :
    HasSum (primeTo w χ n s) (invL (changeLevel (mod_dvd w) (χ^2)) s * good w χ n s) := by
  have h := signed_series w χ hn hs
  change HasSum (LSeries.term _ _) _ at h
  refine h.congr_fun (fun c => ?_)
  by_cases hz : c = 0
  · simp [hz,primeTo,Review209.ram]
  rw [LSeries.term_of_ne_zero hz, primeTo]
  split
  · next hc => rw [lifted w _ hc]
  · next hc => rw [MulChar.map_nonunit _ (by rw [ZMod.isUnit_iff_coprime]; exact hc),zero_mul,zero_div]

theorem bad_sum (hn : 0 < n) (s : ℂ) : HasSum (supported w χ n s) (bad w χ n s) := by
  let : NeZero w.val := ⟨(Nat.pos_of_mem_divisors w.property).ne'⟩
  let ψ := changeLevel (Nat.gcd_dvd_left w.val (q/w.val)) χ
  refine (bad_finite ψ q hn (powAtom χ s)).congr_fun (fun b => ?_)
  by_cases hb : 0 < b
  · have hbc : (b:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
    simp only [supported,dite_eq_left hb,Review209.BM.localTerm,badTerm,ψ]
    split
    · rw [powAtom,show 2*(s-1/2) = 2*s-1 by ring,Complex.cpow_sub _ _ hbc,Complex.cpow_one,
        div_div_eq_mul_div]
      field_simp
    · rfl
  · simp [supported,hb,Review209.BM.localTerm,badTerm]

def separated (n : ℕ) (s : ℂ) (p : ℕ × ℕ) : ℂ :=
  primeTo w χ n s p.1 * supported w χ n s p.2

theorem fac_sum (hn : 0 < n) (hs : 1 < s.re) :
    HasSum (separated w χ n s) (fac w χ n s) := by
  have hg := good_sum w χ hn hs
  have hb := bad_sum w χ hn s
  exact hg.mul hb (summable_mul_of_summable_norm hg.summable.norm hb.summable.norm)

def splitRho (n : ℕ) (i : IndexB q) (s : ℂ) : ℂ :=
  (Real.pi:ℂ)^s / Complex.Gamma s * (n:ℂ)^(s-1/2) * (Review209.BM.scale i.1:ℂ)^s *
    average (fun ψ => ∑' p : ℕ × ℕ, separated i.1 ψ n s p) i.2.toMul / (Real.sqrt n : ℂ)

theorem splitRho_eq (hn : 0 < n) (i : IndexB q) (hs : 1 < s.re) :
    splitRho n i s = rho n i s := by
  have h : (fun ψ => ∑' p : ℕ × ℕ, separated i.1 ψ n s p) = (fun ψ => fac i.1 ψ n s) :=
    funext fun ψ => (fac_sum i.1 ψ hn hs).tsum_eq
  rw [splitRho, h, rho]

#print axioms splitRho_eq
end GoldbachBelowTwo.Hydra051.EulerFull59
