import Forum11
import H13
import H18
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 125000
noncomputable section
open scoped Classical ComplexConjugate ContDiff UpperHalfPlane MatrixGroups
open MeasureTheory Filter Topology Set
open GoldbachBelowTwo.V7Port.Spectral Review207.Budget.Fold.Journal
open Review207.Budget.Fold.Journal.Book Audit236 Z216.Fold.Print.T17
namespace GoldbachBelowTwo.Hydra051.Independent
open FoldPairs FoldPairs.EKBlock Review208 Review189 Review161
open Z216.Fold.Print (holo)
open Z216.Fold.Modes.Edge051 Review200.PrintedRaw Geo208.BookSieve
open GoldbachBelowTwo.Zhu
open GoldbachBelowTwo.Hydra051.Cut59 Shift56 Column51 Single49 Axis53 PairRead60 Gauge62 RealCut68
open FoldPairs.ReadLine FoldPairs.RaySum EKUnique

open Projective59 SeriesBridge LongBar66 T17Bridge74

open GoldbachBelowTwo.Hydra051
namespace R12
open R9 R10 R11
open R7 R7.Published
open R6 R6.Sources R6.Page Article4 Article5 FullTest

namespace I06
variable {q : ℕ} {f g : ℍ → ℂ}

private abbrev Γ (q : ℕ) := ↥(CongruenceSubgroup.Gamma0 q)
private abbrev liftG (γ : Γ q) : SL2R := (γ.val : SL2R)

private theorem liftG_mem (γ : Γ q) : InGamma0 q (liftG γ) := by
  refine ⟨γ.val.val, fun _ _ => rfl, ?_⟩
  have h := γ.property
  rw [CongruenceSubgroup.Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd] at h
  exact h

private theorem liftG_inj : Function.Injective (@liftG q) := by
  intro a b h
  apply Subtype.ext
  ext i j
  have e : ((a.val i j : ℤ) : ℝ) = ((b.val i j : ℤ) : ℝ) :=
    congrArg (fun m : SL2R => ent m i j) h
  exact_mod_cast e

private theorem liftG_exists {u : SL2R} (hu : InGamma0 q u) :
    ∃ γ : Γ q, liftG γ = u := by
  obtain ⟨M, hM, hd⟩ := hu
  have det : ent u 0 0 * ent u 1 1 - ent u 0 1 * ent u 1 0 = 1 := by
    simpa only [Matrix.det_fin_two, ent] using u.property
  rw [hM, hM, hM, hM] at det
  let δ : SL(2, ℤ) := ⟨M, by rw [Matrix.det_fin_two]; exact_mod_cast det⟩
  have hδ : δ ∈ CongruenceSubgroup.Gamma0 q := by
    rw [CongruenceSubgroup.Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact hd
  refine ⟨⟨δ,hδ⟩, ?_⟩
  ext i j
  exact (hM i j).symm

theorem fricke_smul_twice (hq : 0 < q) (z : ℍ) :
    fricke q hq • (fricke q hq • z) = z := by
  rw [← FrickePoint43.inv_action hq z, smul_inv_smul]

private theorem perm_exists (hq : 0 < q) :
    ∃ e : Equiv.Perm (Γ q), ∀ γ : Γ q, ∀ z : ℍ,
      (e γ).val • z = fricke q hq • (γ.val • (fricke q hq • z)) := by
  let W := fricke q hq
  choose p hp using fun γ : Γ q =>
    liftG_exists (Reverse64.sandwich hq (liftG_mem γ))
  have bij : Function.Bijective p := by
    constructor
    · intro a b h
      have h' := (hp a).symm.trans ((congrArg liftG h).trans (hp b))
      exact liftG_inj (mul_left_cancel (mul_right_cancel h'))
    · intro b
      have hb : InGamma0 q (W⁻¹ * liftG b * W⁻¹) := by
        simpa only [W, mul_inv_rev, inv_inv, mul_assoc] using
          inGamma0_inv (Reverse64.sandwich hq (inGamma0_inv (liftG_mem b)))
      obtain ⟨a, ha⟩ := liftG_exists hb
      refine ⟨a, liftG_inj ?_⟩
      rw [hp, ha]
      simp only [W, ← mul_assoc, mul_inv_cancel, one_mul, inv_mul_cancel_right]
  refine ⟨Equiv.ofBijective p bij, fun γ z => ?_⟩
  change (p γ).val • z = _
  rw [← StripMatrix57.cast_smul, ← StripMatrix57.cast_smul γ.val]
  change liftG (p γ) • z = _
  rw [hp, mul_smul, mul_smul]

theorem invar_fricke (hq : 0 < q) (hf : R6.Invar q f) :
    R6.Invar q (fun z => f (fricke q hq • z)) := by
  obtain ⟨e, he⟩ := perm_exists hq
  intro γ hγ z
  have h := hf _ (e ⟨γ,hγ⟩).property (fricke q hq • z)
  rw [he, fricke_smul_twice] at h
  exact h


private def domain (q : ℕ) : Set ℍ :=
  ⋃ r ∈ repsAt q, (fun z : ℍ => r • z) '' ModularGroup.fd

private theorem domain_meas (q : ℕ) : MeasurableSet (domain q) := by
  refine (repsAt q).measurableSet_biUnion fun r _ => ?_
  exact (measurableEmbedding_const_smul (r : GL (Fin 2) ℝ)).measurableSet_image'
    ModularGroup.isClosed_fd.measurableSet

private def shiftW (hq : 0 < q) (γ : Γ q) (z : ℍ) : ℍ :=
  fricke q hq • (γ.val • z)

private theorem emb (hq : 0 < q) (γ : Γ q) : MeasurableEmbedding (shiftW hq γ) :=
  (measurableEmbedding_const_smul (fricke q hq : GL (Fin 2) ℝ)).comp
    (measurableEmbedding_const_smul (γ.val : GL (Fin 2) ℝ))

private theorem mp (hq : 0 < q) (γ : Γ q) :
    MeasurePreserving (shiftW hq γ) volume volume :=
  (measurePreserving_smul (fricke q hq : GL (Fin 2) ℝ) (volume : Measure ℍ)).comp
    (C1.measurePreserving_SL γ.val)

private def cut (hq : 0 < q) (γ : Γ q) : Measure ℍ :=
  (areaAt q).restrict (shiftW hq γ ⁻¹' domain q)

private def moved (hq : 0 < q) (γ : Γ q) : Measure ℍ :=
  Measure.map (shiftW hq γ) (cut hq γ)

private theorem moved_eq (hq : 0 < q) (γ : Γ q) :
    moved hq γ = ((areaAt q).map (shiftW hq γ)).restrict (domain q) :=
  (Measure.restrict_map (emb hq γ).measurable (domain_meas q)).symm

private theorem moved_sum (hq : 0 < q) :
    Measure.sum (moved hq) = areaAt q + areaAt q := by
  let W : ℍ → ℍ := fun z => fricke q hq • z
  have hW : MeasurePreserving W volume volume :=
    measurePreserving_smul (fricke q hq : GL (Fin 2) ℝ) (volume : Measure ℍ)
  have e := congrArg (Measure.map W) (C7.gamma0_tiling hq C1.sum_map_restrict_fd)
  rw [Measure.map_sum hW.measurable.aemeasurable, Measure.map_add _ _ hW.measurable,
    hW.map_eq] at e
  have tile : Measure.sum (fun γ : Γ q => (areaAt q).map (shiftW hq γ)) =
      volume + volume := by
    refine Eq.trans ?_ e
    apply congrArg Measure.sum
    funext γ
    exact (Measure.map_map hW.measurable (C1.measurePreserving_SL γ.val).measurable).symm
  have h := congrArg (fun m : Measure ℍ => m.restrict (domain q)) tile
  rw [Measure.restrict_sum _ (domain_meas q), Measure.restrict_add] at h
  refine Eq.trans ?_ h
  exact congrArg Measure.sum (funext (moved_eq hq))

private theorem cut_sum (hq : 0 < q) :
    Measure.sum (cut hq) = areaAt q + areaAt q := by
  obtain ⟨e, he⟩ := perm_exists hq
  let p := (Equiv.inv (Γ q)).trans e
  have inv (γ : Γ q) (z : ℍ) : shiftW hq γ (shiftW hq (p γ) z) = z := by
    change fricke q hq • (γ.val • (fricke q hq • ((e γ⁻¹).val • z))) = z
    rw [he, fricke_smul_twice]
    change fricke q hq • (γ.val • (γ.val⁻¹ • (fricke q hq • z))) = z
    rw [smul_inv_smul, fricke_smul_twice]
  refine Eq.trans ?_ ((Measure.sum_comp_equiv p (moved hq)).trans (moved_sum hq))
  apply congrArg Measure.sum
  funext γ
  have h := Measure.restrict_map (μ := volume) (mp hq (p γ)).measurable
    ((emb hq γ).measurable (domain_meas q))
  have pre : shiftW hq (p γ) ⁻¹' (shiftW hq γ ⁻¹' domain q) = domain q := by
    ext z
    change shiftW hq γ (shiftW hq (p γ) z) ∈ domain q ↔ _
    rw [inv]
  rw [pre, (mp hq (p γ)).map_eq] at h
  rw [Function.comp_apply, moved_eq]
  change (volume.restrict (domain q)).restrict (shiftW hq γ ⁻¹' domain q) =
    ((volume.restrict (domain q)).map (shiftW hq (p γ))).restrict (domain q)
  rw [← h, Measure.restrict_restrict ((emb hq γ).measurable (domain_meas q)),
    Measure.restrict_restrict (domain_meas q), inter_comm]

private theorem pull_shift (hq : 0 < q) (hf : R6.Invar q f) (γ : Γ q) (z : ℍ) :
    f (fricke q hq • shiftW hq γ z) = f z := by
  rw [shiftW, fricke_smul_twice, hf _ γ.property]

/-- The pullback is integrable with no global measurability hypothesis.
The two copies of the area count both signs in the matrix subgroup. -/
theorem integrable_fricke (hq : 0 < q) (hf : R6.Invar q f) (hi : Integrable f (areaAt q)) :
    Integrable (fun z => f (fricke q hq • z)) (areaAt q) := by
  have inj : Function.Injective (fun a : SL(2, ℤ) => fun i j : Fin 2 => a i j) := by
    intro a b hab
    ext i j
    exact congrFun (congrFun hab i) j
  let : Countable SL(2, ℤ) := inj.countable
  have h : Integrable f (Measure.sum (cut hq)) := by
    rw [cut_sum]
    exact hi.add_measure hi
  have h' : Integrable (fun z => f (fricke q hq • z)) (Measure.sum (moved hq)) := by
    apply integrable_sum_measure
    · intro γ
      rw [moved, (emb hq γ).integrable_map_iff]
      simpa only [Function.comp_def, pull_shift hq hf] using
        (h.mono_measure (Measure.le_sum (cut hq) γ))
    · have e : (fun γ : Γ q => ∫ z, ‖f (fricke q hq • z)‖ ∂moved hq γ) =
          (fun γ : Γ q => ∫ z, ‖f z‖ ∂cut hq γ) := by
        funext γ
        rw [moved, (emb hq γ).integral_map]
        simp only [pull_shift hq hf]
      rw [e]
      exact h.summable_integral
  rw [moved_sum] at h'
  exact (integrable_add_measure.mp h').1

theorem integrable_fricke_iff (hq : 0 < q) (hf : R6.Invar q f) :
    Integrable (fun z => f (fricke q hq • z)) (areaAt q) ↔ Integrable f (areaAt q) := by
  refine ⟨fun h => ?_, integrable_fricke hq hf⟩
  simpa only [fricke_smul_twice] using integrable_fricke hq (invar_fricke hq hf) h

/-- Change variables separately on the pieces of the fundamental domain. -/
theorem integral_fricke (hq : 0 < q) (hf : R6.Invar q f) (hi : Integrable f (areaAt q)) :
    (∫ z, f (fricke q hq • z) ∂areaAt q) = ∫ z, f z ∂areaAt q := by
  have hi' := integrable_fricke hq hf hi
  apply mul_left_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0)
  have hm := hi'.add_measure hi'
  have hc := hi.add_measure hi
  rw [← moved_sum hq] at hm
  rw [← cut_sum hq] at hc
  rw [two_mul, two_mul, ← integral_add_measure hi' hi', ← integral_add_measure hi hi]
  conv_lhs => rw [← moved_sum hq, integral_sum_measure hm]
  conv_rhs => rw [← cut_sum hq, integral_sum_measure hc]
  refine tsum_congr fun γ => ?_
  rw [moved, (emb hq γ).integral_map]
  simp only [pull_shift hq hf]

theorem invar_mul_conj (hf : R6.Invar q f) (hg : R6.Invar q g) :
    R6.Invar q (fun z => f z * conj (g z)) := by
  intro γ hγ z
  simp only [hf _ hγ, hg _ hγ]

/-- The first slot here is linear, as in the area pairing. -/
theorem pairing_fricke (hq : 0 < q) (hf : R6.Invar q f) (hg : R6.Invar q g)
    (h2f : MemLp f 2 (areaAt q)) (h2g : MemLp g 2 (areaAt q)) :
    (∫ z, f (fricke q hq • z) * conj (g (fricke q hq • z)) ∂areaAt q) =
      ∫ z, f z * conj (g z) ∂areaAt q :=
  integral_fricke hq (invar_mul_conj hf hg) (h2f.integrable_mul h2g.star)

theorem memLp_fricke (hq : 0 < q) (hf : R6.Invar q f) (h2f : MemLp f 2 (areaAt q)) :
    MemLp (fun z => f (fricke q hq • z)) 2 (areaAt q) := by
  let : IsFiniteMeasure (areaAt q) := R6.area_finite hq
  have hm := (integrable_fricke hq hf (h2f.integrable (by norm_num))).aestronglyMeasurable
  apply (memLp_two_iff_integrable_sq_norm hm).mpr
  have h := integrable_fricke hq (invar_mul_conj hf hf) (h2f.integrable_mul h2f.star)
  simpa only [norm_mul, Complex.norm_conj, pow_two] using h.norm

/-- Mathlib's complex inner product is conjugate-linear in the first slot. -/
theorem inner_fricke (hq : 0 < q) (hf : R6.Invar q f) (hg : R6.Invar q g)
    (h2f : MemLp f 2 (areaAt q)) (h2g : MemLp g 2 (areaAt q)) :
    inner ℂ ((memLp_fricke hq hf h2f).toLp _) ((memLp_fricke hq hg h2g).toLp _) =
      inner ℂ (h2f.toLp f) (h2g.toLp g) := by
  rw [R6.inner_area, R6.inner_area]
  exact pairing_fricke hq hg hf h2g h2f

/-- The involution may be moved to the opposite side of the area pairing. -/
theorem pairing_fricke_left (hq : 0 < q) (hf : R6.Invar q f) (hg : R6.Invar q g)
    (h2f : MemLp f 2 (areaAt q)) (h2g : MemLp g 2 (areaAt q)) :
    (∫ z, f (fricke q hq • z) * conj (g z) ∂areaAt q) =
      ∫ z, f z * conj (g (fricke q hq • z)) ∂areaAt q := by
  simpa only [fricke_smul_twice] using
    pairing_fricke hq hf (invar_fricke hq hg) h2f (memLp_fricke hq hg h2g)

theorem inner_fricke_left (hq : 0 < q) (hf : R6.Invar q f) (hg : R6.Invar q g)
    (h2f : MemLp f 2 (areaAt q)) (h2g : MemLp g 2 (areaAt q)) :
    inner ℂ ((memLp_fricke hq hf h2f).toLp _) (h2g.toLp g) =
      inner ℂ (h2f.toLp f) ((memLp_fricke hq hg h2g).toLp _) := by
  rw [R6.inner_area, R6.inner_area]
  exact (pairing_fricke_left hq hg hf h2g h2f).symm

#print axioms pairing_fricke_left
#print axioms inner_fricke_left
#print axioms fricke_smul_twice
#print axioms invar_fricke
#print axioms integrable_fricke
#print axioms integrable_fricke_iff
#print axioms integral_fricke
#print axioms invar_mul_conj
#print axioms pairing_fricke
#print axioms memLp_fricke
#print axioms inner_fricke
end I06
end R12
end GoldbachBelowTwo.Hydra051.Independent
