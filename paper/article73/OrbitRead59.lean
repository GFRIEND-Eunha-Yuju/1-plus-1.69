import BottomLift59
import EulerCut59
/-! Choose a genuine SL2(Z) lift for every label. Rewrite the unfolded sum
    with *only* the determinant and original level test, not CRT conditions. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2600000
noncomputable section
open scoped Classical Topology UpperHalfPlane Matrix
open MeasureTheory Filter GoldbachBelowTwo.V7Port.Spectral GoldbachBelowTwo.Zhu
open Review189 Review208 Review200.PrintedRaw DirichletCharacter Review209.BM Finset
namespace GoldbachBelowTwo.Hydra051.OrbitRead59
open Axis53 EulerCut59 BottomRow59
variable {q : ℕ} (i : IndexB q)

theorem lift_exists : ∃ r u v : ℤ, u*r-i.1.val*v=1 ∧ (u:ZMod (modB i.1)) = i.2.toMul.val := by
  obtain ⟨u,v,r,h⟩ := exists_lift (R:=q/i.1.val) (Nat.pos_of_mem_divisors i.1.property) i.2.toMul
  exact ⟨r,u,v,h⟩

def lower : ℤ := (lift_exists i).choose

def admits (C D : ℕ) : Prop := ∃ A B : ℤ,
    A*D+(i.1.val:ℤ)*C*B=1 ∧ (q:ℤ) ∣ (i.1.val:ℤ)*A + lower i*(-(i.1.val:ℤ)*C)

theorem admits_iff (C D : ℕ) : admits i C D ↔
    D.Coprime (C*i.1.val) ∧ C.Coprime (q/i.1.val) ∧ i.2.toMul.val = (C:ZMod (modB i.1))*D := by
  obtain ⟨u,v,hm,ha⟩ := (lift_exists i).choose_spec
  have h := test_iff (C:=C) (D:=D) (R:=q/i.1.val) (Nat.pos_of_mem_divisors i.1.property) i.2.toMul hm ha
  have e : (i.1.val:ℤ)*(↑(q/i.1.val):ℤ) = (q:ℤ) := by
    exact_mod_cast Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors i.1.property)
  rw [e] at h
  exact h

def height (a : Divs q) : ℕ := (q/a.val)/(modB a)

theorem height_eq (a : Divs q) : ((height a:ℝ)*(a.val:ℝ)^2)⁻¹ = Review209.BM.scale a := by
  have hw := Nat.dvd_of_mem_divisors a.property
  have hg : modB a ∣ q/a.val := Nat.gcd_dvd_right _ _
  have eg : (modB a:ℝ)*(height a:ℝ) = (↑(q/a.val):ℝ) := by
    unfold height
    exact_mod_cast Nat.mul_div_cancel' hg
  have eq : (a.val:ℝ)*(↑(q/a.val):ℝ) = q := by exact_mod_cast Nat.mul_div_cancel' hw
  have h : (modB a:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  rw [Review209.BM.scale, ← eq, ← eg,
    show (a.val:ℝ)*(a.val*(modB a*(height a:ℝ))) = (modB a:ℝ)*((height a:ℝ)*a.val^2) by ring,
    div_mul_eq_div_div, div_self h, one_div]

def contribution (m : ℕ) (s : ℂ) (C : ℕ) : ℂ :=
  if 0 < C then (∑ D ∈ range (C*i.1.val), if admits i C D then
      eAdd (-(m:ℝ)*D/(↑(C*i.1.val):ℝ)) else 0) / (C:ℂ)^(2*s) else 0

theorem contribution_eq (m : ℕ) (s : ℂ) (C : ℕ) :
    contribution i m s C = fullTerm i.1 i.2.toMul m s C := by
  by_cases hc : 0 < C
  · by_cases h : C.Coprime (q/i.1.val)
    · rw [contribution,fullTerm,if_pos hc,if_pos ⟨hc,h⟩,EulerProbe59.row]
      refine congrArg (fun x : ℂ => x / (C:ℂ)^(2*s)) ?_
      refine Finset.sum_congr rfl fun D _ => ?_
      simp only [admits_iff,Twist59.term]
      split_ifs <;> simp_all
    · simp [contribution,fullTerm,h,admits_iff]
  · simp [contribution,fullTerm,hc]

def coefficient (m : ℕ) (s : ℂ) : ℂ :=
  (Real.pi:ℂ)^s / Complex.Gamma s * (m:ℂ)^(s-1/2) *
    (((((height i.1:ℝ)*(i.1.val:ℝ)^2)⁻¹ : ℝ):ℂ))^s *
    (∑' C, contribution i m s C) / (Real.sqrt m:ℂ)

theorem coefficient_eq (m : ℕ) (s : ℂ) : coefficient i m s = unfolded m i s := by
  simp only [coefficient,unfolded,contribution_eq,height_eq]

/-- What remains: actual cusps, continuation and the horizontal integral. -/
def OrbitData : Prop :=
  ∀ (q : ℕ) [NeZero q] (m : ℕ), 0 < m →
    ∃ (J : IndexB q ≃ Review205.Seeds q) (E : IndexB q → Review208.Series),
    ∀ i, ContinuesCosets (J i) (E i) ∧
      (∀ (k : ℕ) (t : ℝ), Continuous fun x : ℝ => E i ((1:SL2R) • horizontal k x) (spectral t)) ∧
      (∀ k : ℕ, 0 < k → MeromorphicOn (A (E i) m k) Set.univ) ∧
      (∀ k : ℕ, 0 < k → ∀ s : ℂ, 1 < s.re → A (E i) m k s = coefficient i m s * W m k s)

theorem unfold_of_orbit (h : OrbitData) : UnfoldData := by
  simpa only [OrbitData,UnfoldData,coefficient_eq] using h

#print axioms coefficient_eq
#print axioms unfold_of_orbit
end GoldbachBelowTwo.Hydra051.OrbitRead59
