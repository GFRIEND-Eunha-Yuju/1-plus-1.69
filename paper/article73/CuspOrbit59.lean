import Projective59
import BMAssemble38
/-! The signed unipotent test is equivalent to an actual Gamma_0(q) orbit equality. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3500000
noncomputable section
open scoped Matrix
open GoldbachBelowTwo.V7Port.Spectral GoldbachBelowTwo.Zhu Review208 Review189
open Review200.PrintedRaw
namespace GoldbachBelowTwo.Hydra051.Projective59
open OrbitRead59
variable {q : ℕ}

def frame (i : IndexB q) : Lift :=
  ⟨(lift_det i).choose, (lift_det i).choose_spec.choose, i.1.val, lower i, by
    rw [mul_comm _ (i.1.val:ℤ)]
    exact (lift_det i).choose_spec.choose_spec.1⟩

lemma own (i : IndexB q) : Hit (frame i).c (frame i).d i := by
  exact ⟨0,by simp [frame,mul_comm]⟩

lemma integral (u : Lift) : InGamma0 1 u.mat :=
  inGamma0_intSL 1 u.a u.b u.c u.d u.det (by simp)

lemma entry (u v : Lift) (g : SL2R) (e j : ℤ) (hg : ent g 1 0 = 0)
    (h0 : ent g 0 0 = e) (h1 : ent g 1 1 = e) (hj : ent g 0 1 = j) :
    ent (u.mat * g * v.mat⁻¹) 1 0 =
      ((u.c * e * v.d - (u.c*j+u.d*e)*v.c : ℤ) : ℝ) := by
  simp only [lsEnt_mul,(lsEnt_inv v.mat).1,(lsEnt_inv v.mat).2.2.1,hg,h0,h1,hj,
    show ent u.mat 1 0 = (u.c:ℝ) from rfl,show ent u.mat 1 1 = (u.d:ℝ) from rfl,
    show ent v.mat 1 0 = (v.c:ℝ) from rfl,show ent v.mat 1 1 = (v.d:ℝ) from rfl]
  push_cast
  ring

lemma hit_same (u : Lift) (i : IndexB q) :
    Hit u.c u.d i ↔ SameCusp q u.mat (frame i).mat := by
  let v := frame i
  constructor
  · rintro ⟨j,hj⟩
    let g := Review205.shift (j:ℝ)
    have hg : ent g 1 0 = 0 := rfl
    have h1 : InGamma0 1 g := by
      simpa using ((isScalingMatrix_one 1 g).mpr ⟨j,hg,rfl,Or.inl ⟨rfl,rfl⟩⟩).2
    obtain ⟨M,hM,_⟩ := inGamma0_mul (inGamma0_mul (integral u) h1) (inGamma0_inv (integral v))
    have he := (hM 1 0).symm.trans (entry u v g 1 j hg (by rw [Int.cast_one];rfl) (by rw [Int.cast_one];rfl) rfl)
    have hm := Int.cast_injective (α:=ℝ) he
    simp only [mul_one] at hm
    refine ⟨u.mat * g * v.mat⁻¹,⟨M,hM,by rw [hm];exact hj⟩,?_⟩
    change ent (u.mat⁻¹ * (u.mat * g * v.mat⁻¹) * v.mat) 1 0 = 0
    rwa [show u.mat⁻¹ * (u.mat * g * v.mat⁻¹) * v.mat = g by group]
  · rintro ⟨γ,⟨M,hM,hq⟩,hg⟩
    let g := u.mat⁻¹ * γ * v.mat
    have h1 : InGamma0 1 γ := ⟨M,hM,by simp⟩
    have hi : InGamma0 1 g := inGamma0_mul (inGamma0_mul (inGamma0_inv (integral u)) h1) (integral v)
    obtain ⟨j,_,hj,hs⟩ := (isScalingMatrix_one 1 g).mp ⟨hg,by simpa using hi⟩
    have he : (M 1 0:ℝ) = ent (u.mat * g * v.mat⁻¹) 1 0 := by
      rw [← hM,show u.mat * g * v.mat⁻¹ = γ by unfold g; group]
    rcases hs with ⟨h0,h1⟩ | ⟨h0,h1⟩
    · have hm := Int.cast_injective (α:=ℝ) (he.trans (entry u v g 1 j hg (by simpa using h0) (by simpa using h1) hj))
      simp only [mul_one] at hm
      rw [hm] at hq
      exact ⟨j,hq⟩
    · have hm := Int.cast_injective (α:=ℝ) (he.trans (entry u v g (-1) j hg (by simpa using h0) (by simpa using h1) hj))
      refine ⟨-j,?_⟩
      change (q:ℤ) ∣ u.c*v.d-(u.c*(-j)+u.d)*v.c
      rw [show u.c*v.d-(u.c*(-j)+u.d)*v.c = -(M 1 0) by rw [hm]; ring]
      exact dvd_neg.mpr hq

lemma triangle {a b : SL2R} (ha : ent a 1 0 = 0) (hb : ent b 1 0 = 0) : ent (a*b) 1 0 = 0 := by
  rw [lsEnt_mul,ha,hb]; ring
lemma reverse {a : SL2R} (ha : ent a 1 0 = 0) : ent a⁻¹ 1 0 = 0 := by
  rw [(lsEnt_inv _).2.2.1,ha,neg_zero]

lemma transport {a b x y : SL2R} (ha : ent (x⁻¹*a) 1 0 = 0) (hb : ent (y⁻¹*b) 1 0 = 0)
    (h : SameCusp q a b) : SameCusp q x y := by
  obtain ⟨γ,hγ,h⟩ := h
  refine ⟨γ,hγ,?_⟩
  rw [show x⁻¹*γ*y = (x⁻¹*a)*(a⁻¹*γ*b)*(y⁻¹*b)⁻¹ by group]
  exact triangle (triangle ha h) (reverse hb)

theorem hit_orbit (u : Lift) (i : IndexB q) {σ τ : SL2R}
    (hs : IsScalingMatrix q σ) (ht : IsScalingMatrix q τ)
    (hu : ent (σ⁻¹*u.mat) 1 0 = 0) (hv : ent (τ⁻¹*(frame i).mat) 1 0 = 0) :
    Hit u.c u.d i ↔ Review205.orbit q σ = Review205.orbit q τ := by
  rw [hit_same,← same_iff_orbit hs ht]
  exact ⟨transport hu hv,transport (by simpa using reverse hu) (by simpa using reverse hv)⟩

#print axioms hit_same
#print axioms hit_orbit
end GoldbachBelowTwo.Hydra051.Projective59
