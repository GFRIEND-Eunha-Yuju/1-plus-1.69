import SeedMeasure60
import Character60
/-! A full original-level decomposition of the height series into lattice sums.
The finite decomposition is independent of the test frequency and of z. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4200000
noncomputable section
open scoped Classical UpperHalfPlane Matrix
open Review208 Review189 Review200.PrintedRaw DirichletCharacter
open GoldbachBelowTwo.V7Port.Spectral GoldbachBelowTwo.Zhu
namespace GoldbachBelowTwo.Hydra051.SeedMeasure60
open Projective59 OrbitRead59 PairGcd60 ScalePair60 Packet60
variable {q : ℕ} [NeZero q] (i : IndexB q)

abbrev Pos := {n : ℕ // 0 < n}
def e : Primitive × Pos ≃ Nonzero := (Equiv.prodComm _ _).trans PairGcd60.equiv

def coeff (r : Res q) (χ : CharQ q) : ℂ := Character60.b (P i) r χ

lemma coeff_scale (r : Res q) (n : ZMod q) (χ : CharQ q) :
    coeff i (n • r) χ = coeff i r χ * χ n := by
  by_cases h : IsUnit n
  · obtain ⟨a,rfl⟩ := h
    exact Character60.b_smul (P i) r a χ
  · rw [MulChar.map_nonunit χ h,mul_zero]
    unfold coeff Character60.b
    apply mul_eq_zero_of_right
    refine Finset.sum_eq_zero (fun a _ ↦ ?_)
    have he : P i (a • n • r) = 0 := by
      unfold P
      rw [PairTest60.P_unit_smul_smul_eq_false _ _ a h r,ite_false]
    rw [he,zero_mul]

lemma reduce_mul (n : ℕ) (v : ℤ × ℤ) :
    reduce q ((n:ℤ)*v.1,(n:ℤ)*v.2) = (n:ZMod q) • reduce q v := by
  simp only [reduce,Int.cast_mul,Int.cast_natCast,Prod.smul_mk,smul_eq_mul]

def Z (r : Res q) (z : ℍ) (s : HalfPlane) : ℂ :=
  Native60.fiber (fun u : Nonzero ↦ reduce q u.val) (fun u ↦ f z s.1 u.val) r

lemma terms (z : ℍ) (s : HalfPlane) (χ : CharQ q) (v : Primitive) (n : Pos) :
    coeff i (reduce q (e (v,n)).val) χ * f z s.1 (e (v,n)).val =
      coeff i (reduce q v.val) χ * f z s.1 v.val * (χ (n.val : ZMod q) / (n.val:ℂ)^(2*s.1)) := by
  change coeff i (reduce q ((n.val:ℤ)*v.val.1,(n.val:ℤ)*v.val.2)) χ *
    f z s.1 ((n.val:ℤ)*v.val.1,(n.val:ℤ)*v.val.2) = _
  rw [reduce_mul,coeff_scale,f_mul z s.1 v.val n.property]
  ring

theorem height_eq_packet (z : ℍ) (s : HalfPlane) :
    rhs (height i.1) (coeff i) Z z s = Review205.heightSeries (seed i).val z s := by
  rw [← measure i z s]
  unfold rhs
  congr 1
  exact Native60.assemble (fun u : Nonzero ↦ reduce q u.val)
    (fun v : Primitive ↦ reduce q v.val) e (coeff i) (P i)
    (f := fun u ↦ f z s.1 u.val) (f₀ := fun v ↦ f z s.1 v.val)
    (fun χ n ↦ χ (n.val : ZMod q) / (n.val : ℂ) ^ (2*s.1)) s
    (NormSum60.summable_nonzero z s.2)
    ((NormSum60.summable_norm_cpow z s.2).comp_injective Subtype.val_injective)
    (fun χ ↦ hasSum_LFunction_pos χ s.2) (terms i z s) (Character60.sum_b (P i))

theorem extension (hZ : ∀ r : Res q, ∃ U : Series, (∀ z, Differentiable ℂ (U z)) ∧
    (∀ k : ℕ, Continuous (fun p : ℝ × ℂ ↦ U ((1:SL2R) • horizontal k p.1) p.2)) ∧
    ∀ z (s : HalfPlane), U z s.1 = s.1*(s.1-1)*Z r z s) :
    ∃ (N : Series) (d : ℂ → ℂ), Differentiable ℂ d ∧ (∀ z, Differentiable ℂ (N z)) ∧
      (∀ k : ℕ, Continuous (fun p : ℝ × ℂ ↦ N ((1:SL2R) • horizontal k p.1) p.2)) ∧
      ∀ (z : ℍ) (s : HalfPlane), N z s.1 / d s.1 = Review205.heightSeries (seed i).val z s := by
  choose U hu hc he using hZ
  have hp : 0 < height i.1 := by exact_mod_cast (width_formula i).1
  exact Packet60.extension (coeff i) i (by exact_mod_cast hp.ne') hu hc he (height_eq_packet i)

#print axioms height_eq_packet
#print axioms extension
end GoldbachBelowTwo.Hydra051.SeedMeasure60
