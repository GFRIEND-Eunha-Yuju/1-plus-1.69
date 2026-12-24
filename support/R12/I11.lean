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

namespace I11
open WitnessMove Paper39 P39 B2 C18

variable {q : ℕ} [NeZero q] {a : ℝ} {g : ℍ → ℂ}

/-- Integral-frame cuspidality implies a vanishing unit mean in every
normalized representative, independently of the spectral parameter. -/
theorem mean {κ : ℂ} (hg : IsMaassCuspForm q κ g) (i : IndexB q)
    (y : ℝ) (hy : 0 < y) :
    (∫ x in (0 : ℝ)..1, g (chart i • hpt x y hy)) = 0 :=
  (R7.good_of_cusp hg).norm_zero (chart i) (chart_ok i).1 y hy

/-- The converse only uses the parameter identity and the normalized means. -/
theorem eigen_of_maass (hg : IsMaassCuspForm q (spec a) g) : Spatial.Eigen q a g := by
  refine ⟨⟨hg.smooth, ?_⟩, hg.invariant, hg.bounded, mean hg⟩
  intro z hz
  simpa only [spec_sq] using hg.eigen z hz

theorem maass_iff_eigen (ha : 0 < a) :
    IsMaassCuspForm q (spec a) g ↔ Spatial.Eigen q a g :=
  ⟨eigen_of_maass, fun h ↦ (Spatial.row ha h).maass (NeZero.pos q) ha⟩

/-- The same spectral parameter works for every normalized scaling matrix,
including translates of the chosen arithmetic representatives. -/
theorem fourier (ha : 0 < a) (hg : IsMaassCuspForm q (spec a) g)
    (σ : SL2R) (hs : IsScalingMatrix q σ) :
    ∃ r : ℤ → ℂ, B9.Fourier (spec a) r (fun z : ℍ ↦ g (σ • z)) := by
  let G := fun z : ℍ ↦ g (σ • z)
  have sm : SmoothEigen a (G ∘ UpperHalfPlane.ofComplex) := by
    simpa [G, Function.comp_def] using F09.move (eigen_of_maass hg).eig σ
  obtain ⟨M, hM⟩ := hg.bounded
  refine Spatial.fourier ⟨sm, ?_, ⟨M, fun x y hy ↦ hM _⟩, ?_⟩ ha
  · intro x y hy
    have ht : Review205.shift 1 • hpt x y hy = hpt (x + 1) y hy :=
      Review208.line_shift hy x 1
    rw [F18.atXY_hpt _ _ _ hy, F18.atXY_hpt _ _ _ hy, ← ht]
    exact R7.shifted σ hs hg.invariant _
  · intro y hy
    simp only [fun x ↦ F18.atXY_hpt (fun z ↦ g (σ • z)) x y hy]
    exact (R7.good_of_cusp hg).norm_zero σ hs y hy

/-- Every basis vector has positive eigenvalue, so the existing Fourier
row construction supplies the Maass predicate for the Green identity. -/
theorem basis_maass (C : Spatial.CuspBasis q) (i : ℕ) :
    IsMaassCuspForm q (spec (C.ev i)) (C.form i) :=
  (maass_iff_eigen (C.positive i)).mpr (C.eig i)

-- The pointwise reconstruction below adapts R12.I05's finite-sum proof.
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
      hf.sub (good_of_cusp (basis_maass C i)) b, by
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

/-- Pointwise reconstruction on the entire eigenvalue block. The coefficients
are the same at all points. An empty block gives the zero function. -/
theorem expansion (hg : IsMaassCuspForm q (spec a) g) (z : ℍ) :
    g z = ∑' i : H17.Block C a, coeff C g i * C.form i z := by
  let S := C.ev ⁻¹' {a}
  have hs : S.Finite := H17.finite_block C a
  let : Fintype (H17.Block C a) := hs.fintype
  have off : ∀ i ∉ hs.toFinset, coeff C g i = 0 := by
    intro i hi
    have hne : C.ev i ≠ a := fun e ↦ hi (hs.mem_toFinset.mpr e)
    exact R6.cross_area (NeZero.pos q) hne hg (basis_maass C i)
  rw [tsum_fintype]
  exact (finite_sum C (good_of_cusp hg) (B12.square_integrable (NeZero.pos q) hg)
    hs.toFinset off z).trans (Finset.sum_subtype (p := fun i ↦ i ∈ S)
      hs.toFinset (fun _ ↦ hs.mem_toFinset) (fun i ↦ coeff C g i * C.form i z))

theorem exists_expansion (hg : IsMaassCuspForm q (spec a) g) :
    ∃ c : H17.Block C a → ℂ, ∀ z, g z = ∑' i : H17.Block C a, c i * C.form i z :=
  ⟨fun i ↦ coeff C g i, expansion C hg⟩

#print axioms mean
#print axioms eigen_of_maass
#print axioms maass_iff_eigen
#print axioms fourier
#print axioms basis_maass
#print axioms eq_of_area_ae
#print axioms eq_zero_of_integral
#print axioms finite_sum
#print axioms expansion
#print axioms exists_expansion
end I11
end R12
end GoldbachBelowTwo.Hydra051.Independent
