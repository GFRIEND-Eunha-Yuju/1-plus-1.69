import ActualCosets
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2200000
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

open Projective59 SeriesBridge

variable {q : ℕ} [NeZero q]

open Packet60 OrbitRead59 SeedMeasure60

/-- The numerator chosen in Regular60 agrees everywhere with the explicit
Mellin packet. Cancel the denominator only on the open half-plane of convergence. -/
theorem regular_N_eq_theta (i : IndexB q) :
    Regular60.N i = Packet60.num (height i.1) (SeedMeasure60.coeff i)
      (fun r z => ThetaMellin60.U (ThetaBase60.pair r z)) := by
  let U : Res q → Review208.Series := fun r z => ThetaMellin60.U (ThetaBase60.pair r z)
  have hp : 0 < height i.1 := by exact_mod_cast (width_formula i).1
  have hp' : (height i.1 : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have hu : ∀ r z, Differentiable ℂ (U r z) := fun r z =>
    ThetaMellin60.entire_U (ThetaBase60.pair r z)
  have he : ∀ r z (s : HalfPlane), U r z s.1 = s.1 * (s.1 - 1) * SeedMeasure60.Z r z s :=
    fun r z s => ThetaMellin60.eval (ThetaBase60.pair r z) rfl s.2 (ThetaBase60.mellin_Z r z s)
  funext z
  have hn : Differentiable ℂ (Regular60.N i z) := (Regular60.numerator i).choose_spec.1 z
  have hm := Packet60.entire_num (SeedMeasure60.coeff i) hp' hu z
  refine AnalyticOnNhd.eq_of_eventuallyEq (𝕜 := ℂ) (z₀ := (2 : ℂ))
    (fun s _ => hn.analyticAt s) (fun s _ => hm.analyticAt s) ?_
  have hnear : ∀ᶠ s : ℂ in 𝓝 (2 : ℂ), 1 < s.re :=
    Complex.continuous_re.continuousAt.eventually (lt_mem_nhds (by norm_num : 1 < (2 : ℂ).re))
  filter_upwards [hnear] with s hs
  apply (div_left_inj₀ (Packet60.D_ne q hs)).mp
  let u : HalfPlane := ⟨s, hs⟩
  exact ((Regular60.numerator i).choose_spec.2.2 z u).trans
    ((Packet60.eval (H := (height i.1 : ℂ)) (SeedMeasure60.coeff i) he z u).trans
      (height_eq_packet i z u)).symm

/-- On a fixed positive horizontal line, the modified Mellin integral
varies continuously in both the real coordinate and the complex parameter. -/
theorem theta_U_continuous_upperLine (r : Res q) (Y : ℝ) (hy : 0 < Y) :
    Continuous (fun p : ℝ × ℂ =>
      ThetaMellin60.U (ThetaBase60.pair r (Review208.upperLine Y hy p.1)) p.2) := by
  have hz : Continuous (Review208.upperLine Y hy) := by
    apply UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr
    exact Complex.continuous_ofReal.add continuous_const
  have him (x : ℝ) : (Review208.upperLine Y hy x).im = Y := by
    rw [← UpperHalfPlane.coe_im]
    simp [Review208.upperLine]
  apply ThetaBase60.local_joint
    (fun x => ThetaMellin60.U (ThetaBase60.pair r (Review208.upperLine Y hy x)))
  intro K hK
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let z : K → ℍ := fun x => Review208.upperLine Y hy x.val
  have h := ThetaBase60.lambda_cont r z (hz.comp continuous_subtype_val) Y hy (fun x => him x.val)
  exact ThetaMellin60.continuous_U (fun x : K => ThetaBase60.pair r (z x)) h continuous_const
    (show Continuous (fun _ : K => (1 : ℂ) * (ThetaBase60.res q : ℂ)) from continuous_const)

/-- Joint continuity on each real positive height, for every complex s,
including zeros of the common denominator. -/
theorem regular_N_continuous_upperLine (i : IndexB q) (Y : ℝ) (hy : 0 < Y) :
    Continuous (fun p : ℝ × ℂ => Regular60.N i (Review208.upperLine Y hy p.1) p.2) := by
  rw [regular_N_eq_theta i]
  have hp : 0 < height i.1 := by exact_mod_cast (width_formula i).1
  have hp' : (height i.1 : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  unfold Packet60.num
  refine ((Packet60.entire_pref hp').continuous.comp continuous_snd).mul ?_
  refine continuous_finsetSum _ (fun r _ => continuous_finsetSum _ (fun χ _ => ?_))
  exact (continuous_const.mul (theta_U_continuous_upperLine r Y hy)).mul
    ((Packet60.entire_adj χ).continuous.comp continuous_snd)

#print axioms regular_N_eq_theta
#print axioms theta_U_continuous_upperLine
#print axioms regular_N_continuous_upperLine

end GoldbachBelowTwo.Hydra051.Independent
