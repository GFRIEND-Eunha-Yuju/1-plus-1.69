import Twist59
/-! The full CRT lift D=d*v+c*j, with both moduli arbitrary positive
and coprime. No inverse factors are hidden in the additive characters. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2400000
noncomputable section
open scoped Classical
open Review189 Review209.BM Finset GoldbachBelowTwo.V7Port.Spectral
namespace GoldbachBelowTwo.Hydra051.EulerProbe59
open Twist59
variable {c d k g q : ℕ}

lemma reduce {r n a b : ℕ} (hr : r ∣ n) (h : (a : ZMod n) = b) : (a : ZMod r) = b := by
  simpa only [ZMod.cast_natCast hr] using congrArg (fun x : ZMod n => (x.cast : ZMod r)) h

lemma lift_sum [NeZero c] [NeZero d] (h : c.Coprime d) (f : ZMod (c*d) → ℂ) :
    (∑ D ∈ range (c*d), f D) = ∑ j ∈ range d, ∑ v ∈ range c, f ↑(d*v+c*j) := by
  let L (p : ZMod d × ZMod c) : ZMod (c*d) := ↑(d*p.2.val+c*p.1.val)
  have hinj : Function.Injective L := by
    intro x y he
    have e₁ := reduce (dvd_mul_left d c) he
    have e₂ := reduce (dvd_mul_right c d) he
    simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero, zero_add,
      ZMod.natCast_zmod_val] at e₁ e₂
    exact Prod.ext (((ZMod.isUnit_iff_coprime _ _).mpr h).mul_right_inj.mp e₁)
      (((ZMod.isUnit_iff_coprime _ _).mpr h.symm).mul_right_inj.mp e₂)
  have hb : Function.Bijective L := by
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨hinj, by simp only [Fintype.card_prod, ZMod.card, mul_comm]⟩
  rw [RawFourier59.full, ← (Equiv.ofBijective L hb).sum_comp f]
  change (∑ p, f (L p)) = _
  rw [Fintype.sum_prod_type]
  rw [← RawFourier59.full (fun j : ZMod d => ∑ v : ZMod c, f (L (j,v)))]
  refine sum_congr rfl fun j hj => ?_
  rw [← RawFourier59.full (fun v : ZMod c => f (L (j,v)))]
  refine sum_congr rfl fun v hv => ?_
  simp only [L,ZMod.val_natCast,Nat.mod_eq_of_lt (mem_range.mp hv),Nat.mod_eq_of_lt (mem_range.mp hj)]

lemma units (h : c.Coprime d) (v j : ℕ) :
    (d*v + c*j).Coprime (c*d) ↔ v.Coprime c ∧ j.Coprime d := by
  rw [Nat.coprime_mul_iff_right, Nat.add_coprime_iff_left (dvd_mul_right c j),
      Nat.add_coprime_iff_right (dvd_mul_right d v),Nat.coprime_mul_iff_left,
      Nat.coprime_mul_iff_left, and_iff_right h.symm, and_iff_right h]

lemma phase [NeZero c] [NeZero d] (m v j : ℕ) :
    eAdd (-(m:ℝ)*(↑(d*v+c*j):ℝ)/(↑(c*d):ℝ)) = eAdd (-(m:ℝ)*v/c) * eAdd (-(m:ℝ)*j/d) := by
  have hc : (c:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  have hd : (d:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  rw [show -(m:ℝ)*(↑(d*v+c*j):ℝ)/(↑(c*d):ℝ) = -(m:ℝ)*v/c + -(m:ℝ)*j/d by
    push_cast; field_simp; ring]
  unfold eAdd
  rw [← Complex.exp_add]; congr 1; push_cast; ring

def row (u : (ZMod g)ˣ) (m C n : ℕ) : ℂ :=
  ∑ D ∈ range n, if u.val = (C:ZMod g)*D then term m n D else 0

lemma row_eq [NeZero c] [NeZero d] (h : c.Coprime d) (hg : g ∣ d) (u : (ZMod g)ˣ) (m k : ℕ) :
    row u m (c*k) (c*d) = ∑ j ∈ range d, if u.val = (c:ZMod g)^2*k*j then
      Review209.ram 1 (m:ℤ) c * term m d j else 0 := by
  let f (x : ZMod (c*d)) := if u.val = (↑(c*k):ZMod g) * x.cast then
    if IsUnit x then ZMod.stdAddChar (-(m:ZMod (c*d))*x) else 0 else (0:ℂ)
  have hf (v : ℕ) : f v = if u.val = (↑(c*k):ZMod g)*v then term m (c*d) v else 0 := by
    simp only [f, ZMod.cast_natCast (hg.trans (dvd_mul_left d c)),ZMod.isUnit_iff_coprime,term]
    rw [Twist59.phase_eq (d := c*d) m v]
  rw [row, ← show (∑ D ∈ range (c*d), f D) = _ from sum_congr rfl (fun D _ => hf D), lift_sum h]
  refine sum_congr rfl fun j _ => ?_
  have hc (v : ℕ) : (↑(c*k):ZMod g)*↑(d*v+c*j) = (c:ZMod g)^2*k*j := by
    rw [Nat.cast_mul,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,(ZMod.natCast_eq_zero_iff d g).mpr hg]; ring
  simp only [hf, hc]
  split
  · rw [Review209.ram, sum_mul]
    refine sum_congr rfl fun v _ => ?_
    simp only [term, units h, one_mul, Int.cast_natCast,phase (c := c) (d := d)]
    split_ifs <;> first | rfl | simp only [mul_zero, zero_mul] | (exfalso; tauto)
    all_goals exfalso; tauto
  · simp

#print axioms row_eq
end GoldbachBelowTwo.Hydra051.EulerProbe59
