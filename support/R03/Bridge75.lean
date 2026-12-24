import R75
import evidence74.Lock74
import GRH217
/-! A consumer of the finite-cut and Euler estimates. This does not assert the
existence of the analytic certificates for the two Bessel transforms. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 9000000
set_option maxRecDepth 150000
open Z216.Fold.Print.T17
namespace GoldbachBelowTwo.Hydra051.Bridge75

def Certificate (X Y t : ℝ) (u : ℂ) : Prop :=
  R75.FourierCut Y ‖u‖ ∧ (16 * max X 1 < t → R75.EulerData X Y t ‖u‖)

def Analytic75 : Prop := ∀ X Y : ℝ, 0 < X → 0 < Y → Y < X → ∀ g, Test24 X Y g →
  ∀ t : ℝ, 0 < t → Certificate X Y t (tildeJ g t) ∧ Certificate X Y t (checkK g t)

theorem toT24 (a : Analytic75) : LockTrace60.expectedT := by
  refine ⟨1,16,128,13000,?_⟩
  intro X Y hx hy hxy g hg t ht
  rw [one_mul] at hxy
  obtain ⟨j,k⟩ := a X Y hx hy hxy g hg t ht
  exact ⟨R75.estimates hy hxy.le j.1 j.2, R75.estimates hy hxy.le k.1 k.2⟩

theorem standard (g : Audit217.StandardGRH) : LockTrace60.allowed :=
  Audit217.exact_strip.mp (Audit217.critical_of_standard g)

theorem exact75 (a : Analytic75) (trace : T17Bridge74.Printed)
    (sieve : Lock72.expect39) (r : Lock72.expect27) (m : Lock72.expectM)
    (h : Lock72.expectH) (g : Audit217.StandardGRH) (k : Lock64.gapExpected) :
    LockTrace60.requested :=
  Cut59.exact_article74 (toT24 a) trace sieve r m h (standard g) k

#print axioms toT24
#print axioms standard
#print axioms exact75
#print exact75
end GoldbachBelowTwo.Hydra051.Bridge75
