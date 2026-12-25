import ThetaSeries60
import ThetaCont60
import ThetaFast60
import ThetaDual60
import ThetaMinor60
import ThetaSplit60
import ThetaLocal60
/-! The actual residue lattice gives a weight-one pair for the abstract Mellin theorem.
The two tails are controlled separately, uniformly on compact horizontal sets. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3200000
noncomputable section
open scoped Classical UpperHalfPlane
open Filter Asymptotics Review208 GoldbachBelowTwo.V7Port.Spectral Set MeasureTheory
namespace GoldbachBelowTwo.Hydra051.ThetaBase60
open SeedMeasure60 JointHeat60
variable {q : ℕ} [NeZero q]

omit [NeZero q] in
theorem family (r : Res q) {X : Type} [TopologicalSpace X] [CompactSpace X]
    (z : X → ℍ) (hz : Continuous z) :
    ContinuousOn (fun p : X × ℝ ↦ (theta r (z p.1) p.2:ℂ)) (univ ×ˢ Ioi 0) ∧
    ContinuousOn (fun p : X × ℝ ↦ (dual r (z p.1) p.2:ℂ)) (univ ×ˢ Ioi 0) ∧
    UniformRapid (fun x t ↦ (theta r (z x) t:ℂ) - (const0 r:ℂ)) := by
  obtain ⟨μ, hp, hs, hl⟩ := minor r z hz
  have h := cont r z hz μ hp hs hl
  exact ⟨Complex.continuous_ofReal.comp_continuousOn h,
    Complex.continuous_ofReal.comp_continuousOn (dual_cont r z h), rapid r z μ hp hs hl⟩

private lemma local_int {F : Unit × ℝ → ℂ} (h : ContinuousOn F (univ ×ˢ Ioi 0)) :
    LocallyIntegrableOn (fun t : ℝ ↦ F ((),t)) (Ioi 0) :=
  (h.comp (continuous_const.prodMk continuous_id).continuousOn
    (show MapsTo (fun t : ℝ ↦ ((),t)) (Ioi 0) (univ ×ˢ Ioi 0) from fun _ ht ↦
      ⟨mem_univ _,ht⟩)).locallyIntegrableOn measurableSet_Ioi

def pair (r : Res q) (z : ℍ) : WeakFEPair ℂ where
  f t := theta r z t
  g t := dual r z t
  k := 1
  ε := 1
  f₀ := const0 r
  g₀ := res q
  hf_int := local_int (family r (fun _ : Unit ↦ z) continuous_const).1
  hg_int := local_int (family r (fun _ : Unit ↦ z) continuous_const).2.1
  hk := one_pos
  hε := one_ne_zero
  h_feq t ht := by
    rw [dual_eq r z (show 0 < t from ht), Complex.real_smul, one_smul, one_mul, smul_eq_mul]
  hf_top := rapid_point (family r (fun _ : Unit ↦ z) continuous_const).2.2 ()
  hg_top := rapid_point (rapid_dual r (fun _ : Unit ↦ z) z.im z.im_pos (fun _ ↦ rfl)) ()

theorem lambda_cont (r : Res q) {X : Type} [TopologicalSpace X] [CompactSpace X]
    (z : X → ℍ) (hz : Continuous z) (y : ℝ) (hy : 0 < y) (he : ∀ x, (z x).im = y) :
    Continuous (fun p : X × ℂ ↦ (pair r (z p.1)).Λ₀ p.2) := by
  obtain ⟨hf,hg,h⟩ := family r z hz
  have h₁ := continuous_integral_Ioi_one (hf.sub continuousOn_const) h
  have h₂ := continuous_integral_Ioi_one (hg.sub continuousOn_const) (rapid_dual r z y hy he)
  have hh : Continuous (fun p : X × ℂ ↦ (p.1, 1-p.2)) :=
    continuous_fst.prodMk (continuous_const.sub continuous_snd)
  refine (h₁.add (h₂.comp hh)).congr fun p ↦ ?_
  exact (ThetaSplit60.Λ₀_split (pair r (z p.1)) rfl rfl p.2).symm

/-- Regularized shifted Epstein series for each actual residue, including r = (0,0). -/
theorem epstein (r : Res q) :
    ∃ U : Review208.Series, (∀ z, Differentiable ℂ (U z)) ∧
      (∀ k : ℕ, Continuous (fun p : ℝ × ℂ ↦ U ((1:SL2R) • horizontal k p.1) p.2)) ∧
      ∀ z (s : HalfPlane), U z s.1 = s.1*(s.1-1)*Z r z s := by
  refine ⟨fun z ↦ ThetaMellin60.U (pair r z), fun z ↦ ThetaMellin60.entire_U _, ?_, ?_⟩
  · intro k
    apply local_joint (fun x ↦ ThetaMellin60.U (pair r (line k x)))
    intro K hK
    let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
    have h := lambda_cont r (fun x : K ↦ line k x.val)
      ((line_cont k).comp continuous_subtype_val) (line k 0).im (line k 0).im_pos (fun x ↦ line_im k _)
    exact ThetaMellin60.continuous_U (fun x : K ↦ pair r (line k x.val)) h continuous_const
      (show Continuous (fun _ : K ↦ (1:ℂ) * (res q:ℂ)) from continuous_const)
  · intro z s
    exact ThetaMellin60.eval (pair r z) rfl s.2 (mellin_Z r z s)

#print axioms lambda_cont
#print axioms epstein
end GoldbachBelowTwo.Hydra051.ThetaBase60
