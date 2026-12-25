import Projective59
import BMAssemble38
/-! The chart uses the very width in the unfolded Fourier coefficient. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2800000
noncomputable section
open scoped Matrix
open GoldbachBelowTwo.V7Port.Spectral GoldbachBelowTwo.Zhu Review208 Review189
open Review200.PrintedRaw
namespace GoldbachBelowTwo.Hydra051.Projective59
open OrbitRead59 Bridge38
variable {q : ℕ}

lemma width_formula (i : IndexB q) : 0 < (height i.1:ℤ) ∧
    ∀ j : ℤ, (q:ℤ) ∣ (i.1.val:ℤ)^2*j ↔ (height i.1:ℤ) ∣ j := by
  let w : ℤ := i.1.val
  let R : ℤ := ↑(q/i.1.val)
  let g : ℤ := modB i.1
  let H : ℤ := height i.1
  have hw : 0 < w := Nat.cast_pos.mpr (Nat.pos_of_mem_divisors i.1.property)
  have hg : 0 < g := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne _))
  have hq : w*R=q := prod i.1
  have hp : (0:ℤ) < q := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Nat.mem_divisors.mp i.1.property).2)
  have hr : g*H=R := by
    unfold g H R height
    exact_mod_cast Nat.mul_div_cancel' (Nat.gcd_dvd_right i.1.val (q/i.1.val))
  have hR : 0 < R := pos_of_mul_pos_right (by rw [hq]; exact hp : 0 < w*R) hw.le
  have hgw : g ∣ w := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _)
  have he : g = w * Int.gcdA w R + R * Int.gcdB w R := by
    simpa only [w,R,g,modB,Int.gcd_natCast_natCast] using Int.gcd_eq_gcd_ab w R
  refine ⟨pos_of_mul_pos_right (by rw [hr]; exact hR : 0 < g*H) hg.le,fun j => ?_⟩
  change (q:ℤ) ∣ w^2*j ↔ H ∣ j
  rw [← hq,sq,mul_assoc,mul_dvd_mul_iff_left hw.ne']
  have div : H ∣ j ↔ R ∣ g*j := by rw [← hr,mul_dvd_mul_iff_left hg.ne']
  rw [div]
  constructor
  · intro h
    rw [he,add_mul,mul_right_comm w]
    exact dvd_add (dvd_mul_of_dvd_left h _) (dvd_mul_of_dvd_left (dvd_mul_right R _) _)
  · exact fun h => dvd_trans h (mul_dvd_mul hgw (dvd_refl j))

def diag (w : ℤ) (hw : 0 < w) : SL2R :=
  let s := Real.sqrt (w:ℝ)
  ⟨!![s,0;0,s⁻¹],by
    have hs : s ≠ 0 := (Real.sqrt_pos.mpr (Int.cast_pos.mpr hw)).ne'
    rw [Matrix.det_fin_two_of]; simp [hs]⟩

theorem scale_diag {q : ℕ} (u : Review200.PrintedRaw.Lift) (w : ℤ) (hw : 0 < w)
    (hd : ∀ j : ℤ, (q : ℤ) ∣ u.c ^ 2 * j ↔ w ∣ j)
    (hc : ∀ g : SL2R, ent g 1 0 = 0 →
      (InGamma0 q (u.mat * g * u.mat⁻¹) ↔
        ∃ j : ℤ, ent g 0 1 = j ∧ (q : ℤ) ∣ u.c ^ 2 * j ∧
          ((ent g 0 0 = 1 ∧ ent g 1 1 = 1) ∨ (ent g 0 0 = -1 ∧ ent g 1 1 = -1)))) :
    IsScalingMatrix q (u.mat * diag w hw) ∧ ent ((u.mat * diag w hw)⁻¹ * u.mat) 1 0 = 0 := by
  have hw' : 0 < (w : ℝ) := by exact_mod_cast hw
  let s := Real.sqrt (w : ℝ)
  have hs : s ≠ 0 := (Real.sqrt_pos.mpr hw').ne'
  have hs2 : s ^ 2 = (w : ℝ) := Real.sq_sqrt hw'.le
  let D : SL2R := diag w hw
  have d00 : ent D 0 0 = s := rfl
  have d01 : ent D 0 1 = 0 := rfl
  have d10 : ent D 1 0 = 0 := rfl
  have d11 : ent D 1 1 = s⁻¹ := rfl
  obtain ⟨ia, ib, ic, id'⟩ := lsEnt_inv D
  change IsScalingMatrix q (u.mat * D) ∧ ent ((u.mat * D)⁻¹ * u.mat) 1 0 = 0
  constructor
  · intro g
    by_cases hg : ent g 1 0 = 0
    case neg => simp [hg]
    let G := D * g * D⁻¹
    have he : u.mat * D * g * (u.mat * D)⁻¹ = u.mat * G * u.mat⁻¹ := by
      unfold G
      group
    -- Conjugation preserves the two diagonal signs and multiplies the shear by w.
    have entries : ent G 1 0 = 0 ∧ ent G 0 1 = (w : ℝ) * ent g 0 1 ∧
        ent G 0 0 = ent g 0 0 ∧ ent G 1 1 = ent g 1 1 := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;>
        simp only [G, lsEnt_mul, ia, ib, ic, id', d00, d01, d10, d11, hg,
          neg_zero, mul_zero, zero_mul, add_zero, zero_add]
      · rw [mul_right_comm, ← sq, hs2]
      · rw [mul_right_comm, mul_inv_cancel₀ hs, one_mul]
      · rw [mul_right_comm, inv_mul_cancel₀ hs, one_mul]
    obtain ⟨h10, h01, h00, h11⟩ := entries
    rw [he, hc G h10, h01, h00, h11]
    constructor
    · rintro ⟨_, j, hj, hjd, hsign⟩
      obtain ⟨k, rfl⟩ := (hd j).mp hjd
      rw [Int.cast_mul] at hj
      exact ⟨k, hg, mul_left_cancel₀ hw'.ne' hj, hsign⟩
    · rintro ⟨k, _, hk, hsign⟩
      exact ⟨hg, w * k, by rw [hk, Int.cast_mul], (hd _).mpr (dvd_mul_right w k), hsign⟩
  · rw [show (u.mat * D)⁻¹ * u.mat = D⁻¹ by group, ic, d10, neg_zero]

#print axioms width_formula
#print axioms scale_diag
end GoldbachBelowTwo.Hydra051.Projective59
