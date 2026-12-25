import EulerFull59
import RawFourier59
/-! Eliminate all characters in the separated sum. The congruence retains
    the second good-modulus factor (from the CRT lift of the numerator). -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2600000
noncomputable section
open scoped Classical ComplexConjugate
open DirichletCharacter Review189 Review209.BM Finset GoldbachBelowTwo.V7Port.Spectral
namespace GoldbachBelowTwo.Hydra051.Twist59
open InvModel59 EulerFull59
variable {q g w b n : ℕ}

lemma phase_eq {d : ℕ} [NeZero d] (n j : ℕ) :
    ZMod.stdAddChar (-(n:ZMod d) * (j:ZMod d)) = eAdd (-(n:ℝ)*j/d) := by
  have h := ZMod.stdAddChar_coe (N := d) (-(n:ℤ)*j)
  push_cast at h
  rw [h, eAdd]
  push_cast
  congr 1
  ring

lemma on_units {a d : ℕ} (hd : a ∣ d) (χ : DirichletCharacter ℂ a) {j : ℕ} (hj : j.Coprime d) :
    changeLevel hd χ j = χ j := by
  let u : (ZMod d)ˣ := ZMod.unitOfCoprime j hj
  simpa only [u,ZMod.coe_unitOfCoprime,ZMod.cast_natCast hd] using changeLevel_eq_cast_of_dvd χ hd u

def term (n d j : ℕ) : ℂ := if j.Coprime d then eAdd (-(n:ℝ)*j/d) else 0

lemma expand [NeZero w] [NeZero b] (hw : g ∣ w) (χ : DirichletCharacter ℂ g) (n : ℕ) :
    twisted (changeLevel (dvd_mul_left w b) (changeLevel hw χ)) (-(n:ZMod (b*w))) =
      ∑ j ∈ range (b*w), χ j * term n (b*w) j := by
  rw [twisted, gaussSum, ← RawFourier59.full]
  refine sum_congr rfl fun j _ => ?_
  rw [AddChar.mulShift_apply, phase_eq,term]
  split
  · next hu => rw [on_units _ _ hu, on_units _ _ (hu.of_dvd_right (dvd_mul_left w b))]
  · next hu => rw [MulChar.map_nonunit _ (by rw [ZMod.isUnit_iff_coprime]; exact hu),zero_mul,mul_zero]

lemma detect [NeZero g] (u : (ZMod g)ˣ) (v : ZMod g) (z : ℂ) :
    average (fun χ => χ v * z) u = if u.val = v then z else 0 := by
  have h := sum_char_inv_mul_char_eq ℂ u.isUnit v
  simp only [ZMod.inv_coe_unit, map_units_inv,Complex.inv_eq_conj (unit_norm_eq_one _ _)] at h
  rw [average, numerator]
  simp only [← mul_assoc, ← sum_mul, h]
  have hp : (g.totient:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (NeZero.pos _)).ne'
  split <;> simp [*,mul_div_cancel_left₀]

lemma av_sum [NeZero g] (u : (ZMod g)ˣ) (S : Finset ℕ) (f : ℕ → DirichletCharacter ℂ g → ℂ) :
    average (fun χ => ∑ j ∈ S, f j χ) u = ∑ j ∈ S, average (f j) u := by
  simp only [average,numerator,mul_sum,← sum_div]
  rw [sum_comm]

variable (a : Divs q) (u : (ZMod (modB a))ˣ) (m : ℕ) (s : ℂ)

def packet (p : ℕ × ℕ) : ℂ :=
  let c := p.1
  let k := p.2
  if c.Coprime q ∧ 0 < k ∧ Review209.AtLevel a.val k ∧ k.Coprime (q/a.val) then
    ∑ j ∈ range (k*a.val), if u.val = (c:ZMod (modB a))^2*k*j then
      (Review209.ram 1 (m:ℤ) c / (c:ℂ)^(2*s)) * (term m (k*a.val) j / (k:ℂ)^(2*s)) else 0
  else 0

lemma average_zero [NeZero g] (v : (ZMod g)ˣ) : average (fun _ => 0) v = 0 := by
  simp [average,numerator]

lemma packet_eq (p : ℕ × ℕ) :
    average (fun χ => separated a χ m s p) u = packet a u m s p := by
  rcases p with ⟨c,k⟩
  let : NeZero a.val := ⟨(Nat.pos_of_mem_divisors a.property).ne'⟩
  by_cases hc : c.Coprime q
  · by_cases hk : 0 < k
    · let : NeZero k := ⟨hk.ne'⟩
      by_cases hw : Review209.AtLevel a.val k ∧ k.Coprime (q/a.val)
      · let f (j : ℕ) (χ : DirichletCharacter ℂ (modB a)) := χ ((c:ZMod (modB a))^2*k*j) *
          ((Review209.ram 1 (m:ℤ) c / (c:ℂ)^(2*s)) * (term m (k*a.val) j / (k:ℂ)^(2*s)))
        have he : (fun χ => separated a χ m s (c,k)) = (fun χ => ∑ j ∈ range (k*a.val), f j χ) := by
          funext χ
          simp only [EulerFull59.separated,primeTo, supported,ite_eq_left hc,dite_eq_left hk,ite_eq_left hw]
          rw [expand (b := k) (Nat.gcd_dvd_left a.val (q/a.val)) χ m]
          simp only [mul_sum,sum_div]
          refine sum_congr rfl fun j _ => ?_
          simp only [f,map_mul,map_pow,MulChar.pow_apply' χ (by decide : (2:ℕ) ≠ 0)]
          ring!
        rw [he,av_sum]
        simp only [f,detect,packet,ite_eq_left (show c.Coprime q ∧ 0 < k ∧ Review209.AtLevel a.val k ∧ k.Coprime (q/a.val) from ⟨hc,hk,hw⟩)]
      · simp [EulerFull59.separated, supported,packet,hk,hw,average_zero]
    · simp [EulerFull59.separated,supported,packet,hk,average_zero]
  · simp [EulerFull59.separated,primeTo,packet,hc,average_zero]

theorem packet_sum [NeZero q] (hm : 0 < m) (hs : 1 < s.re) :
    HasSum (packet a u m s) (average (fun χ => fac a χ m s) u) := by
  have h : HasSum (fun p => numerator (fun χ => separated a χ m s p) u)
      (numerator (fun χ => fac a χ m s) u) := by
    unfold numerator
    exact hasSum_sum fun χ _ => (fac_sum a χ hm hs).mul_left (conj (χ u))
  exact (h.div_const ((modB a).totient:ℂ)).congr_fun (fun p => (packet_eq a u m s p).symm)

#print axioms packet_sum
end GoldbachBelowTwo.Hydra051.Twist59
