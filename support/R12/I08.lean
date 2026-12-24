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

namespace I08
open CongruenceSubgroup
variable {q : ℕ} {κ : ℂ} {f : ℍ → ℂ}

/-- Integral triangular reduction without a prime-level restriction. -/
theorem normal_form (hq : 0 < q) (M : MaaAux57.Mat) (hM : M.det = (q : ℤ)) :
    ∃ (δ : SL(2,ℤ)) (a : ℕ) (b d : ℤ), 0 < a ∧ (a : ℤ) * d = q ∧
      M = δ.val * !![(a : ℤ), b; 0, d] := by
  let x := M 0 0
  let y := M 1 0
  have he : x * M 1 1 - M 0 1 * y = (q : ℤ) := by
    simpa only [Matrix.det_fin_two] using hM
  have hp : 0 < x.gcd y := by
    apply Int.gcd_pos_iff.mpr
    by_contra! h
    rw [h.1,h.2] at he
    simp at he
    omega
  let g := (x.gcd y : ℤ)
  have hg : g ≠ 0 := Int.natCast_ne_zero.mpr hp.ne'
  obtain ⟨u, hu⟩ := Int.gcd_dvd_left x y
  obtain ⟨v, hv⟩ := Int.gcd_dvd_right x y
  let r := x.gcdA y
  let s := x.gcdB y
  have bez : g = x*r + y*s := Int.gcd_eq_gcd_ab x y
  have one : u*r + v*s = 1 := by
    apply mul_left_cancel₀ hg
    rw [mul_add, ← mul_assoc, ← mul_assoc, mul_one]
    exact (by rw [← hu, ← hv]; exact bez.symm)
  have hd : (!![u,-s; v,r] : MaaAux57.Mat).det = 1 := by
    simp [Matrix.det_fin_two, mul_comm s v, one]
  refine ⟨⟨_,hd⟩, x.gcd y, r*M 0 1 + s*M 1 1, u*M 1 1 - v*M 0 1, hp, ?_, ?_⟩
  · rw [mul_sub, ← mul_assoc, ← mul_assoc, ← hu, ← hv, mul_comm y]
    exact he
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    · exact hu.trans (mul_comm _ _)
    · linear_combination -(M 0 1) * one
    · exact hv.trans (mul_comm _ _)
    · linear_combination -(M 1 1) * one


/- The fractional-linear composition calculation of MaaAux57, lines 402–420. -/
private def frac (N : MaaAux57.Mat) (z : ℂ) : ℂ :=
  ((N 0 0:ℂ)*z + N 0 1) / ((N 1 0:ℂ)*z + N 1 1)

private theorem frac_comp (A B : MaaAux57.Mat) (z : ℍ) (hb : B.det ≠ 0) :
    frac (A * B) (z:ℂ) = frac A (frac B (z:ℂ)) := by
  have hn : (B 1 0:ℂ)*(z:ℂ) + B 1 1 ≠ 0 := by
    intro he
    have hi : (B 1 0:ℝ)*z.im = 0 := by simpa [Complex.mul_im] using congrArg Complex.im he
    have hc : B 1 0 = 0 := by exact_mod_cast (mul_eq_zero.mp hi).resolve_right z.im_pos.ne'
    have hd : B 1 1 = 0 := by simpa [hc] using he
    exact hb (by simp [Matrix.det_fin_two,hc,hd])
  unfold frac
  rw [mul_div_assoc',mul_div_assoc',div_add' _ _ _ hn,div_add' _ _ _ hn,
    div_div_div_cancel_right₀ hn]
  congr 1 <;> simp only [Matrix.mul_apply, Fin.sum_univ_two,Int.cast_add,Int.cast_mul] <;> ring

private theorem frac_sl (γ : SL(2,ℤ)) (z : ℍ) : ((γ • z : ℍ) : ℂ) = frac γ.val (z:ℂ) := by
  rw [UpperHalfPlane.coe_specialLinearGroup_apply (R := ℤ)]
  simp [frac]

private def W (q : ℕ) : MaaAux57.Mat := !![0, -1; (q : ℤ), 0]

private theorem det_W (q : ℕ) : (W q).det = q := by simp [W, Matrix.det_fin_two]

private theorem frac_fricke (hq : 0 < q) (z : ℍ) :
    ((fricke q hq • z : ℍ) : ℂ) = frac (W q) z := by
  rw [UpperHalfPlane.specialLinearGroup_apply]
  have hs : (Real.sqrt q : ℂ) ≠ 0 := by exact_mod_cast (show Real.sqrt q ≠ 0 by positivity)
  have hn : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have hz : (z : ℂ) ≠ 0 := by
    intro h
    exact z.im_pos.ne' (by simpa using congrArg Complex.im h)
  simp [frac, fricke, W]
  field_simp
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity), Complex.ofReal_natCast]

private theorem frac_chart {a : ℕ} {b d : ℤ} (ha : 0 < a) (hd : 0 < d)
    (x y : ℝ) (hy : 0 < y) :
    frac !![(a : ℤ), b; 0, d] (hpt x y hy) =
      (hpt ((a:ℝ)/d*x+(b:ℝ)/d) ((a:ℝ)/d*y) (by positivity) : ℂ) := by
  simp [frac, hpt]
  ring

/-- In every integral chart, the Fricke pullback has slope a²/q for some a > 0. -/
theorem fricke_chart (hq : 0 < q) (γ : SL(2,ℤ)) (y : ℝ) (hy : 0 < y) :
    ∃ (δ : SL(2,ℤ)) (v : ℝ) (hv : 0 < v) (c b : ℝ) (m : ℕ),
      c ≠ 0 ∧ c * q = (m : ℝ) ∧
        ∀ x, fricke q hq • (γ • hpt x y hy) = δ • hpt (c*x+b) v hv := by
  have det : (W q * γ.val).det = q := by rw [Matrix.det_mul, det_W, γ.property, mul_one]
  obtain ⟨δ, a, b, d, ha, had, he⟩ := normal_form hq _ det
  have hd : 0 < d := by
    have h : 0 < (a : ℤ) * d := by rw [had]; exact_mod_cast hq
    exact pos_of_mul_pos_right h (by positivity)
  refine ⟨δ, (a:ℝ)/d*y, by positivity, (a:ℝ)/d, (b:ℝ)/d, a^2, by positivity, ?_, ?_⟩
  · have e : (a:ℝ) * d = q := by exact_mod_cast had
    rw [← e, Nat.cast_pow]
    field_simp
  · intro x
    apply UpperHalfPlane.ext
    have ht : (!![(a : ℤ), b; 0, d] : MaaAux57.Mat).det ≠ 0 := by
      simp [Matrix.det_fin_two, ha.ne', hd.ne']
    rw [frac_fricke hq, frac_sl γ, ← frac_comp _ γ.val _ (by rw [γ.property]; exact one_ne_zero),
      he, frac_comp _ _ _ ht, frac_chart ha hd, frac_sl δ]

/-- The integral representative also gives the required periodicity on the transformed side. -/
private theorem pullback_inv (hq : 0 < q) (hf : IsMaassCuspForm q κ f)
    (γ : SL(2,ℤ)) (hγ : γ ∈ Gamma0 q) (z : ℍ) :
    f (fricke q hq • (γ • z)) = f (fricke q hq • z) := by
  obtain ⟨c,hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (Gamma0_mem.mp hγ)
  have hd : (!![γ.val 1 1, -c; -(q : ℤ) * γ.val 0 1, γ.val 0 0] : MaaAux57.Mat).det = 1 := by
    have h := γ.property
    rw [Matrix.det_fin_two, hc] at h
    rw [Matrix.det_fin_two]
    change γ.val 1 1 * γ.val 0 0 - (-c) * (-(q : ℤ) * γ.val 0 1) = 1
    linear_combination h
  let δ : SL(2,ℤ) := ⟨_,hd⟩
  have hδ : δ ∈ Gamma0 q := by
    apply Gamma0_mem.mpr
    simp [δ]
  have e : W q * γ.val = δ.val * W q := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [W, δ, Matrix.mul_apply, Fin.sum_univ_two, hc, mul_comm]
  have act : fricke q hq • (γ • z) = δ • (fricke q hq • z) := by
    apply UpperHalfPlane.ext
    rw [frac_fricke hq, frac_sl γ, ← frac_comp _ γ.val z (by rw [γ.property]; exact one_ne_zero),
      e, frac_comp _ _ z (by rw [det_W]; exact_mod_cast hq.ne'), frac_sl δ, frac_fricke hq]
  rw [act, hf.invariant _ hδ]

/-- All integral charts have zero mean over one full level period. -/
theorem fricke_cuspidal (hq : 0 < q) (hf : IsMaassCuspForm q κ f)
    (γ : SL(2,ℤ)) (y : ℝ) (hy : 0 < y) :
    ∫ x in (0:ℝ)..(q:ℝ), f (fricke q hq • (γ • hpt x y hy)) = 0 := by
  obtain ⟨δ,v,hv,c,b,m,hc,hm,he⟩ := fricke_chart hq γ y hy
  let U := fun t ↦ f (δ • hpt t v hv)
  have hu : Continuous U := (nice hf).cont.comp ((act_cont δ).comp
    (show Continuous (fun t ↦ hpt t v hv) by unfold hpt; fun_prop))
  have h0 := MaaAux57.strip_zero hu (MaaAux57.chart_period hf.invariant δ v hv)
    (hf.cuspidal δ v hv) hc b m hm
  have hp := MaaAux57.chart_period (f := fun z ↦ f (fricke q hq • z))
    (pullback_inv hq hf) γ y hy
  change Function.Periodic (fun x ↦ f (fricke q hq • (γ • hpt x y hy))) (q : ℝ) at hp
  simp_rw [he] at hp ⊢
  have hcont : Continuous (fun x : ℝ ↦ U (c*x+b)) :=
    hu.comp (by fun_prop : Continuous (fun x : ℝ ↦ c*x+b))
  have e := hp.intervalIntegral_add_zsmul_eq (q:ℤ) 0 (fun a d ↦ hcont.intervalIntegrable a d)
  simp only [zero_add, zsmul_eq_mul, Int.cast_natCast] at e
  have hn : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  exact (mul_eq_zero.mp (e.symm.trans h0)).resolve_left hn

/-- Fricke preserves the full Maaß cusp-form structure for arbitrary positive level. -/
theorem fricke_maass (hq : 0 < q) (hf : IsMaassCuspForm q κ f) :
    IsMaassCuspForm q κ (fun z ↦ f (fricke q hq • z)) := by
  let σ := fricke q hq
  have eq : (fun z : ℍ ↦ f (σ • z)) ∘ UpperHalfPlane.ofComplex =
      (f ∘ UpperHalfPlane.ofComplex) ∘ F09.mob σ := by
    funext z
    simp only [Function.comp_apply, F09.mob, UpperHalfPlane.ofComplex_apply]
  have im (z : ℂ) : 0 < (F09.mob σ z).im := (σ • UpperHalfPlane.ofComplex z).im_pos
  have sm (z : ℂ) : ContDiffAt ℝ ∞ (f ∘ UpperHalfPlane.ofComplex) (F09.mob σ z) :=
    hf.smooth.contDiffAt (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds (im z))
  change IsMaassCuspForm q κ (fun z ↦ f (σ • z))
  refine ⟨?_, pullback_inv hq hf, ?_, ?_, fricke_cuspidal hq hf⟩
  · rw [eq]
    intro z hz
    exact ((sm z).comp z
      ((F09.mob_analytic σ hz).contDiffAt.restrict_scalars ℝ)).contDiffWithinAt
  · intro z hz
    rw [eq, F09.laplacian_mob σ hz ((sm z).of_le (by simp))]
    exact hf.eigen _ (im z)
  · obtain ⟨B,hB⟩ := hf.bounded
    exact ⟨B, fun z ↦ hB (σ • z)⟩

#print axioms normal_form
#print axioms fricke_chart
#print axioms fricke_cuspidal
#print axioms fricke_maass
end I08
end R12
end GoldbachBelowTwo.Hydra051.Independent
