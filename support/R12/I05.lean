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

namespace I05
open WitnessMove Paper39 P39 B2 C18

variable {q : ℕ} [NeZero q] {a : ℝ} {g : ℍ → ℂ}

/-- Convert the representative chart means to the integral period of each SL₂(ℤ) frame.
The shift of the frame is absorbed in the base point of the scaled mean. -/
theorem maass (hg : Spatial.Eigen q a g) : IsMaassCuspForm q (spec a) g := by
  refine ⟨hg.eig.sm, hg.inv, ?_, hg.bound, ?_⟩
  · intro z hz
    rw [spec_sq]
    exact hg.eig.eig z hz
  intro γ y hy
  obtain ⟨i, b, he⟩ := C15.translated_frame hg.inv γ
  let w := OrbitRead59.height i.1
  have hw : 0 < (w : ℤ) := (width_formula i).1
  have hp : 0 < (w : ℝ) := by exact_mod_cast hw
  have hd : w ∣ q := Int.natCast_dvd_natCast.mp
    (((width_formula i).2 q).mp (dvd_mul_left _ _))
  obtain ⟨m, hm⟩ := hd
  have pos : 0 < m := Nat.pos_of_ne_zero (by
    intro e
    simp [e] at hm
    exact (NeZero.ne q) hm)
  let F := fun x : ℝ ↦ g (γ • hpt x y hy)
  have hc : Continuous F := by
    apply (C14.continuous_of_smooth hg.eig.sm).comp
    apply Continuous.const_smul
    apply UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr
    change Continuous (fun x : ℝ ↦ (x : ℂ) + y * Complex.I)
    fun_prop
  have changevar (u : ℝ) :
      F (w * u + -(b : ℝ)) = g (chart i • hpt u (y / w) (div_pos hy hp)) := by
    have e := C15.diag_unscale w hw (w * u) y hy (div_pos hy hp)
    rw [mul_div_cancel_left₀ _ hp.ne'] at e
    unfold F
    rw [he, neg_add_cancel_right, Projective59.chart, mul_smul, e]
  have per : Function.Periodic F w := by
    intro x
    obtain ⟨u, rfl⟩ : ∃ u : ℝ, x = w * u + -(b : ℝ) :=
      ⟨(x + b) / w, by rw [mul_div_cancel₀ _ hp.ne', add_neg_cancel_right]⟩
    rw [show w * u + -(b : ℝ) + w = w * (u + 1) + -(b : ℝ) by ring,
      changevar, changevar]
    have hs : Review205.shift 1 • hpt u (y / w) (div_pos hy hp) =
        hpt (u + 1) (y / w) (div_pos hy hp) := Review208.line_shift (div_pos hy hp) u 1
    rw [← hs]
    exact R7.shifted _ (chart_ok i).1 hg.inv _
  have hz := (B12.scaled_mean_iff hc per hp pos (-(b : ℝ))).mpr (by
    simp only [changevar]
    exact hg.mean i _ _)
  rw [show (m : ℝ) * w = q by rw [hm, Nat.cast_mul, mul_comm]] at hz
  exact hz

/-- Gamma-zero translates cover the whole plane with multiplicity two. -/
theorem eq_of_area_ae {u v : ℍ → ℂ} (cu : Continuous u) (cv : Continuous v)
    (iu : R6.Invar q u) (iv : R6.Invar q v) (h : u =ᵐ[areaAt q] v) : u = v := by
  let : (volume : Measure ℍ).IsOpenPosMeasure := C20.volumeOpen
  have hall : ∀ᵐ z ∂(volume + volume : Measure ℍ), u z = v z := by
    rw [← C7.gamma0_tiling (NeZero.pos q) C1.sum_map_restrict_fd,
      Measure.ae_sum_iff' (isClosed_eq cu cv).measurableSet]
    intro γ
    have hm : Measurable (fun z : ℍ ↦ γ.val • z) :=
      (measurableEmbedding_const_smul (γ.val : GL (Fin 2) ℝ)).measurable
    apply (ae_map_iff hm.aemeasurable (isClosed_eq cu cv).measurableSet).mpr
    filter_upwards [h] with z hz
    rw [iu _ γ.property, iv _ γ.property, hz]
  exact Measure.eq_of_ae_eq (ae_add_measure_iff.mp hall).1 cu cv

/-- A continuous invariant L² representative of zero energy vanishes everywhere. -/
theorem eq_zero_of_integral (hc : Continuous g) (hi : R6.Invar q g)
    (hL : MemLp g 2 (areaAt q)) (hz : (∫ w, g w * conj (g w) ∂areaAt q) = 0) :
    g = 0 := by
  have hl : hL.toLp g = 0 :=
    (inner_self_eq_zero (𝕜 := ℂ)).mp ((inner_area hL hL).trans hz)
  apply eq_of_area_ae hc continuous_zero hi (fun _ _ _ ↦ rfl)
  refine hL.coeFn_toLp.symm.trans ?_
  rw [hl]
  exact Lp.coeFn_zero ℂ 2 (areaAt q)

variable (C : Spatial.CuspBasis q)

/-- Matrix entry in the convention linear in g. -/
def coeff (g : ℍ → ℂ) (i : ℕ) : ℂ :=
  ∫ z, g z * conj (C.form i z) ∂areaAt q

/-- Exact reconstruction of a test function with finitely supported coefficients.
Parseval is applied to the residual, which is still a test function. -/
theorem finite_sum (hg : R7.TestCusp q g) (hL : MemLp g 2 (areaAt q))
    (J : Finset ℕ) (off : ∀ i ∉ J, coeff C g i = 0) (z : ℍ) :
    g z = ∑ i ∈ J, coeff C g i * C.form i z := by
  let E := Lp ℂ 2 (areaAt q)
  let T : E → Prop := fun x ↦ ∃ (f : ℍ → ℂ) (h : MemLp f 2 (areaAt q)),
    TestCusp q f ∧ h.toLp f = x
  let V := fun i ↦ (G04.basis_memLp C i).toLp (C.form i)
  have init : T (hL.toLp g) := ⟨g, hL, hg, rfl⟩
  have step : ∀ x, T x → ∀ (i : ℕ) (b : ℂ), T (x - b • V i) := by
    rintro _ ⟨f, h, hf, rfl⟩ i b
    have hv := G04.basis_memLp C i
    exact ⟨f - b • C.form i, h.sub (hv.const_smul b),
      hf.sub (good_of_cusp (maass (C.eig i))) b, by
        rw [MemLp.toLp_sub h (hv.const_smul b), MemLp.toLp_const_smul b hv]⟩
  have tot : ∀ x, T x → (∀ i, inner ℂ (V i) x = 0) → x = 0 := by
    rintro _ ⟨w, hw, ht, rfl⟩ he
    have hz := R7.total_of_orthogonal (Spatial.complete C.parseval) w ht hw
      (fun i ↦ by simpa only [V, inner_area] using he i)
    have zero := eq_zero_of_integral (C14.continuous_of_smooth ht.smooth) ht.inv hw hz
    subst w
    exact MemLp.toLp_zero hw
  have gr : ∀ i j, inner ℂ (V i) (V j) = if i = j then 1 else 0 :=
    orthonormal_iff_ite.mp (G04.basis_orthonormal C)
  have hcoef (i : ℕ) : inner ℂ (V i) (hL.toLp g) = coeff C g i :=
    inner_area (G04.basis_memLp C i) hL
  have recEq := R7.finite_reconstruction init step tot gr J
    (fun i hi ↦ (hcoef i).trans (off i hi))
  simp only [hcoef] at recEq
  let P := fun w : ℍ ↦ ∑ i ∈ J, coeff C g i * C.form i w
  have cp : Continuous P := continuous_finsetSum J fun i _ ↦
    continuous_const.mul (C14.continuous_of_smooth (C.eig i).eig.sm)
  have ip : R6.Invar q P := by
    intro γ hγ w
    exact Finset.sum_congr rfl fun i _ ↦ congrArg (coeff C g i * ·) ((C.eig i).inv γ hγ w)
  have ae : g =ᵐ[areaAt q] P := by
    have sm (i : ℕ) : ∀ᵐ w ∂areaAt q, (coeff C g i • V i) w = coeff C g i * C.form i w := by
      filter_upwards [Lp.coeFn_smul (coeff C g i) (V i),
        (G04.basis_memLp C i).coeFn_toLp] with w h₁ h₂
      rw [h₁, Pi.smul_apply, smul_eq_mul, show V i w = C.form i w from h₂]
    refine hL.coeFn_toLp.symm.trans ?_
    rw [recEq]
    refine (Lp.coeFn_fun_finsetSum J (fun i ↦ coeff C g i • V i)).trans ?_
    filter_upwards [ae_all_iff.mpr sm] with w hw
    exact Finset.sum_congr rfl fun i _ ↦ hw i
  exact congrFun (eq_of_area_ae (C14.continuous_of_smooth hg.smooth) cp hg.inv ip ae) z

/-- Restrict to the whole eigenspace, preserving multiplicity and the empty block. -/
theorem expansion_of_orthogonal (hg : Spatial.Eigen q a g)
    (hoff : ∀ j, C.ev j ≠ a → (∫ w, g w * conj (C.form j w) ∂areaAt q) = 0) (z : ℍ) :
    g z = ∑' i : H17.Block C a, coeff C g i * C.form i z := by
  let S := C.ev ⁻¹' {a}
  have hs : S.Finite := H17.finite_block C a
  let : Fintype (H17.Block C a) := hs.fintype
  have hm := maass hg
  have off : ∀ i ∉ hs.toFinset, coeff C g i = 0 := by
    intro i hi
    exact hoff i (fun e ↦ hi (hs.mem_toFinset.mpr e))
  rw [tsum_fintype]
  exact (finite_sum C (good_of_cusp hm) (B12.square_integrable (NeZero.pos q) hm)
    hs.toFinset off z).trans (Finset.sum_subtype (p := fun i ↦ i ∈ S)
      hs.toFinset (fun _ ↦ hs.mem_toFinset) (fun i ↦ coeff C g i * C.form i z))

/-- Green symmetry supplies the off-block vanishing for any real eigenvalue. -/
theorem expansion (hg : Spatial.Eigen q a g) (z : ℍ) :
    g z = ∑' i : H17.Block C a, coeff C g i * C.form i z :=
  expansion_of_orthogonal C hg
    (fun j hj ↦ R6.cross_area (NeZero.pos q) hj (maass hg) (maass (C.eig j))) z

/-- A coefficient vector on the finite block, with a single choice for all z. -/
theorem exists_expansion (hg : Spatial.Eigen q a g) :
    ∃ c : H17.Block C a → ℂ, ∀ z, g z = ∑' i : H17.Block C a, c i * C.form i z :=
  ⟨fun i ↦ coeff C g i, expansion C hg⟩

#print axioms maass
#print axioms eq_zero_of_integral
#print axioms exists_expansion
#print axioms eq_of_area_ae
#print axioms finite_sum
#print axioms expansion_of_orthogonal
#print axioms expansion
end I05
end R12
end GoldbachBelowTwo.Hydra051.Independent
