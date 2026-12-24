import One6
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
namespace R7
open R6 R6.Sources R6.Page Article4 Article5 FullTest


namespace D18
#print laplacian
#print Invar
#print IsMaassCuspForm
#print hpt
#print spec
#check spec_sq
#check C3.second_apply
#check CongruenceSubgroup.Gamma0_mem
#check UpperHalfPlane.coe_specialLinearGroup_apply
#check Complex.continuous_im
#check Complex.equivRealProdCLM
#check Complex.equivRealProdCLM_symm_apply
#check Complex.ofRealCLM
#check UpperHalfPlane.ofComplex_apply_of_im_pos

def U := {z : ℂ | 0 < z.im}

theorem openU : IsOpen U := isOpen_lt continuous_const Complex.continuous_im

theorem second_line {F : ℂ → ℂ} (h : ContDiffOn ℝ ∞ F U)
    (g : ℝ → ℂ) (v : ℂ) (hg : ∀ s, HasDerivAt g v s) (t : ℝ) (ht : g t ∈ U) :
    deriv (deriv (F ∘ g)) t = iteratedFDeriv ℝ 2 F (g t) ![v,v] := by
  have h2 : ContDiffAt ℝ 2 F (g t) :=
    (h.contDiffAt (openU.mem_nhds ht)).of_le (by simp)
  have hd : ContDiffAt ℝ 1 (fderiv ℝ F) (g t) := h2.fderiv_right (by norm_num)
  have he : deriv (F ∘ g) =ᶠ[𝓝 t] (fun s ↦ fderiv ℝ F (g s) v) := by
    filter_upwards [(hg t).continuousAt.preimage_mem_nhds (openU.mem_nhds ht)] with s hs
    exact (((h.contDiffAt (openU.mem_nhds (show g s ∈ U from hs))).differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivAt s (hg s)).deriv
  rw [he.deriv_eq, C3.second_apply h2]
  have h1 : ContDiffAt ℝ 1 (fun z ↦ fderiv ℝ F z v) (g t) :=
    hd.clm_apply contDiffAt_const
  exact ((h1.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt t (hg t)).deriv

def xy (x y : ℝ) : ℂ := (x : ℂ) + (y : ℂ) * Complex.I

def coord (F : ℂ → ℂ) (x y : ℝ) : ℂ :=
  -((y : ℂ) ^ 2) * (deriv (deriv (fun s ↦ F (xy s y))) x +
    deriv (deriv (fun s ↦ F (xy x s))) y)

theorem lap_xy {F : ℂ → ℂ} (h : ContDiffOn ℝ ∞ F U) (x y : ℝ) (hy : 0 < y) :
    laplacian F (xy x y) = coord F x y := by
  have hz : xy x y ∈ U := by simpa [U,xy] using hy
  have hr (s : ℝ) : HasDerivAt (fun r : ℝ ↦ (r : ℂ)) 1 s := by
    simpa using (hasDerivAt_id' s).ofReal_comp
  have dx (s : ℝ) : HasDerivAt (fun r ↦ xy r y) 1 s :=
    (hr s).add_const ((y : ℂ) * Complex.I)
  have dy (s : ℝ) : HasDerivAt (xy x) Complex.I s := by
    simpa only [one_mul] using! ((hr s).mul_const Complex.I).const_add (x : ℂ)
  unfold coord laplacian
  rw [← second_line h _ _ dx x hz, ← second_line h _ _ dy y hz]
  simp [xy,Function.comp_def]

def V := {p : ℝ × ℝ | 0 < p.2}

theorem smooth_xy (F : ℂ → ℂ) :
    ContDiffOn ℝ ∞ F U ↔ ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ F (xy p.1 p.2)) V := by
  let e := Complex.equivRealProdCLM
  have eq : (fun p : ℝ × ℝ ↦ F (xy p.1 p.2)) = F ∘ e.symm := by
    funext p
    simp only [e, Function.comp_apply, Complex.equivRealProdCLM_symm_apply, xy]
  rw [eq]
  constructor
  · intro h
    apply h.comp e.symm.contDiff.contDiffOn
    intro p hp
    simpa [U,e,Complex.equivRealProdCLM_symm_apply] using (show 0 < p.2 from hp)
  · intro h
    have m : MapsTo e U V := fun _ hz ↦ hz
    simpa only [Function.comp_def, ContinuousLinearEquiv.symm_apply_apply] using
      h.comp e.contDiff.contDiffOn m

theorem eigen_xy {F : ℂ → ℂ} (h : ContDiffOn ℝ ∞ F U) (mu : ℂ) :
    (∀ z : ℂ, 0 < z.im → laplacian F z = mu * F z) ↔
    ∀ x y : ℝ, 0 < y → coord F x y = mu * F (xy x y) := by
  constructor
  · intro e x y hy
    rw [← lap_xy h x y hy]
    exact e _ (by simpa [xy] using hy)
  · intro e z hz
    have hxy : xy z.re z.im = z := Complex.re_add_im z
    have he := e z.re z.im hz
    rw [← lap_xy h _ _ hz,hxy] at he
    exact he

theorem inv_iff (q : ℕ) (f : ℍ → ℂ) :
    Invar q f ↔ ∀ γ : SL(2, ℤ), (γ 1 0 : ZMod q) = 0 →
      ∀ z : ℍ, f (γ • z) = f z := by
  simp only [Invar, CongruenceSubgroup.Gamma0_mem]

theorem test_iff (q : ℕ) (a : ℝ) (f : ℍ → ℂ) :
    IsMaassCuspForm q (spec a) f ↔
    let F := f ∘ UpperHalfPlane.ofComplex
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ F (xy p.1 p.2)) V ∧
    (∀ γ : SL(2, ℤ), (γ 1 0 : ZMod q) = 0 → ∀ z : ℍ, f (γ • z) = f z) ∧
    (∀ x y : ℝ, 0 < y → coord F x y = (a : ℂ) * F (xy x y)) ∧
    (∃ B : ℝ, ∀ z : ℍ, ‖f z‖ ≤ B) ∧
    (∀ (γ : SL(2, ℤ)) (y : ℝ) (hy : 0 < y),
      (∫ x : ℝ in 0..(q : ℝ), f (γ • hpt x y hy)) = 0) := by
  dsimp only
  rw [← smooth_xy, ← inv_iff]
  constructor
  · intro h
    refine ⟨h.smooth,h.invariant,(eigen_xy h.smooth a).mp ?_,h.bounded,h.cuspidal⟩
    simpa only [spec_sq] using h.eigen
  · rintro ⟨hs,hi,he,hb,hc⟩
    refine ⟨hs,hi,?_,hb,hc⟩
    simpa only [spec_sq] using (eigen_xy hs a).mpr he

#print axioms lap_xy
#print axioms smooth_xy
#print axioms eigen_xy
#print axioms test_iff
#print axioms FourierRow.maass

theorem row_iff (q : ℕ) (a : ℝ) (f : ℍ → ℂ) :
    FourierRow q a f ↔
    let F := f ∘ UpperHalfPlane.ofComplex
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ F (xy p.1 p.2)) V ∧
    (∀ γ : SL(2, ℤ), (γ 1 0 : ZMod q) = 0 → ∀ z : ℍ, f (γ • z) = f z) ∧
    (∀ x y : ℝ, 0 < y → coord F x y = (a : ℂ) * F (xy x y)) ∧
    (∀ i : IndexB q, ∃ (t : ℂ) (r : ℤ → ℂ), 1/4 + t ^ 2 = (a : ℂ) ∧
      B9.Fourier t r (fun z ↦ f (chart i • z))) := by
  dsimp only
  rw [← smooth_xy, ← inv_iff]
  constructor
  · intro h
    exact ⟨h.smooth,h.inv,(eigen_xy h.smooth a).mp h.eigen,h.expansion⟩
  · rintro ⟨hs,hi,he,hf⟩
    exact ⟨hs,hi,(eigen_xy hs a).mpr he,hf⟩

#print Review207.Scalar216.theta
#print W0
#print IndexB
#print Projective59.chart
#print axioms row_iff
#print axioms spec_sq
#print axioms B9.branches
end D18
end R7
end GoldbachBelowTwo.Hydra051.Independent

open Lean in
run_cmd do
  let env ← getEnv
  for n in [``laplacian, ``IsMaassCuspForm, ``hpt, ``spec, ``W0] do
    if let some i := env.getModuleIdxFor? n then
      IO.println s!"SOURCE {n} {env.header.moduleNames[i.toNat]!}"
