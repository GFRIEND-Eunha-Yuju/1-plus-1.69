import Mathlib.Data.Int.GCD
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
/-! Integer rows in the actual cusp unfolding. The sign is (-w*C,D).
    No field division and no squarefree hypothesis. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
namespace GoldbachBelowTwo.Hydra051.BottomRow59
variable {w R C D r u v : ℤ}
/-- `M = [[u,v],[w,r]]`, `q = w*R`. After cancelling nonzero `w`
    in the level condition, `M * [[A,B],[-w*C,D]]` is admissible iff ... -/
def Row (w R C D r A B : ℤ) : Prop :=
  A*D + w*C*B = 1 ∧ R ∣ A-r*C

theorem level_iff (hw : w ≠ 0) (A : ℤ) :
    w*R ∣ w*A + r*(-w*C) ↔ R ∣ A-r*C := by
  rw [show w*A + r*(-w*C) = w*(A-r*C) by ring]
  exact mul_dvd_mul_iff_left hw

/-- The *exact* bottom-row test. `Int.gcd` has values in the naturals. -/
theorem admissible_iff (hM : u*r-w*v=1) :
    (∃ A B, Row w R C D r A B) ↔
    IsCoprime D (w*C) ∧ IsCoprime C R ∧ (Int.gcd w R : ℤ) ∣ C*D-u := by
  constructor
  · rintro ⟨A,B,h, t, ht⟩
    refine ⟨⟨A,B,by rw [mul_comm B]; exact h⟩, ⟨r*D+w*B,t*D,?_⟩, ?_⟩
    · linear_combination h - D*ht
    · obtain ⟨x,hx⟩ := Int.gcd_dvd_left w R
      obtain ⟨y,hy⟩ := Int.gcd_dvd_right w R
      refine ⟨-(u*y*t*D + u*x*C*B + x*v*C*D), ?_⟩
      linear_combination u*h - u*D*ht - C*D*hM - (u*C*B+v*C*D)*hx - u*t*D*hy
  · rintro ⟨⟨a,b,hd⟩,⟨c,d,hc⟩,z,hz⟩
    let g : ℤ := Int.gcd w R
    have hg : g = w * Int.gcdA w R + R * Int.gcdB w R := Int.gcd_eq_gcd_ab w R
    obtain ⟨x,hx⟩ := Int.gcd_dvd_left w R
    change w = g*x at hx
    change C*D-u = g*z at hz
    let P := Int.gcdA w R
    let Q := Int.gcdB w R
    change g = w*P + R*Q at hg
    have hbez : g = w*C*(c*P) + R*(w*P*d+Q) := by linear_combination hg - w*P*hc
    have hbez' : g = w*C*(c*P+R*(w*P*d+Q)*b) + R*D*((w*P*d+Q)*a) := by
      linear_combination hbez - R*(w*P*d+Q)*hd
    let L := -(x*v+r*z)
    have hL : 1-r*C*D = g*L := by
      unfold L
      linear_combination -hM - r*hz - v*hx
    let t := (w*P*d+Q)*a*L
    refine ⟨r*C+R*t,(c*P+R*(w*P*d+Q)*b)*L,?_,t,by ring⟩
    unfold t
    linear_combination -hL - L*hbez'

/-- Adding a multiple of the bottom row preserves the determinant, but at
    level `w*R` the translation parameter must satisfy one extra divisibility. -/
theorem translate_iff {A B : ℤ} (h : Row w R C D r A B) (j : ℤ) :
    Row w R C D r (A-j*(w*C)) (B+j*D) ↔ R ∣ w*C*j := by
  obtain ⟨hd,hq⟩ := h
  have e : A - j*(w*C) - r*C = A-r*C - w*C*j := by ring
  constructor
  · rintro ⟨_, ht⟩
    rw [e] at ht
    simpa using dvd_sub hq ht
  · intro ht
    exact ⟨by linear_combination hd, by rw [e]; exact dvd_sub hq ht⟩

#print axioms admissible_iff
#print axioms level_iff
#print axioms translate_iff
end GoldbachBelowTwo.Hydra051.BottomRow59
