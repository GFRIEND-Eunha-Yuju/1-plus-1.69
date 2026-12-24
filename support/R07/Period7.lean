import Choice7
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

variable {q : ℕ} [NeZero q] {f : ℍ → ℂ}

theorem shifted (σ : SL2R) (hσ : IsScalingMatrix q σ) (hf : Invar q f)
    (z : ℍ) : f (σ • (Review205.shift 1 • z)) = f (σ • z) := by
  have hg : InGamma0 q (σ * Review205.shift 1 * σ⁻¹) :=
    ((hσ _).mpr ⟨1, rfl,by rw [Int.cast_one]; rfl,.inl ⟨rfl,rfl⟩⟩).2
  simpa only [mul_smul,inv_smul_smul] using C15.invariant_real hf hg (σ • z)

theorem frame_integral (i : IndexB q) :
    ∃ γ : SL(2,ℤ), (γ : SL2R) = (frame i).mat := by
  obtain ⟨M, hM, _⟩ := Projective59.integral (frame i)
  let g := (frame i).mat
  have det : ent g 0 0 * ent g 1 1 - ent g 0 1 * ent g 1 0 = 1 := by
    simpa only [Matrix.det_fin_two,ent] using g.property
  unfold g at det
  rw [hM,hM,hM,hM] at det
  let δ : SL(2, ℤ) := ⟨M, by rw [Matrix.det_fin_two]; exact_mod_cast det⟩
  refine ⟨δ,?_⟩
  ext a b
  exact (hM a b).symm

/-- Reduce the q-period condition at an integral chart to the primitive
interval at its normalized representative. The base point is arbitrary. -/
theorem TestCusp.primitive (hf : TestCusp q f) (i : IndexB q) (y : ℝ) (hy : 0 < y) (b : ℝ) :
    (∫ t in (0:ℝ)..1, f (chart i • hpt (t + b) y hy)) = 0 := by
  let w := OrbitRead59.height i.1
  have hw : 0 < (w:ℤ) := (width_formula i).1
  have hp : 0 < (w:ℝ) := by exact_mod_cast hw
  have hd : w ∣ q := Int.natCast_dvd_natCast.mp
    (((width_formula i).2 q).mp (dvd_mul_left _ _))
  obtain ⟨m,hm⟩ := hd
  have pos : 0 < m := Nat.pos_of_ne_zero (by intro e; simp [e] at hm;exact (NeZero.ne q) hm)
  obtain ⟨γ,hγ⟩ := frame_integral i
  let F := fun x : ℝ => f (γ • hpt x (w*y) (mul_pos hp hy))
  have c : Continuous F := by
    apply (C14.continuous_of_smooth hf.smooth).comp
    apply Continuous.const_smul
    apply UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr
    change Continuous (fun x : ℝ => (x:ℂ) + ((w:ℝ)*y:ℝ) * Complex.I)
    fun_prop
  have changevar (u : ℝ) : F (w*u) = f (chart i • hpt u y hy) := by
    have e := C15.diag_unscale w hw (w*u) (w*y) (mul_pos hp hy) (div_pos (mul_pos hp hy) hp)
    simp only [mul_div_cancel_left₀ _ hp.ne'] at e
    unfold F
    rw [Projective59.chart, mul_smul,e,← hγ,StripMatrix57.cast_smul]
  have period : Function.Periodic F w := by
    intro x
    obtain ⟨u,rfl⟩ : ∃ u : ℝ, x = w*u := ⟨x/w,(mul_div_cancel₀ _ hp.ne').symm⟩
    have hs : Review205.shift 1 • hpt u y hy = hpt (u+1) y hy := Review208.line_shift hy u 1
    rw [← mul_add_one, changevar, changevar, ← hs]
    exact shifted _ (chart_ok i).1 hf.inv _
  have zero : (∫ x in (0:ℝ)..((m:ℝ)*w), F x) = 0 := by
    rw [show (m:ℝ)*w = q by rw [hm,Nat.cast_mul,mul_comm]]
    exact hf.zero γ _ _
  have e := (B12.scaled_mean_iff c period hp pos (w*b)).mp zero
  simpa only [← mul_add,changevar] using e

/-- Every normalized cusp has zero constant term at each positive height.
No eigenfunction or Fourier expansion assumption is present here. -/
theorem TestCusp.norm_zero (hf : TestCusp q f) (σ : SL2R) (hs : IsScalingMatrix q σ)
    (y : ℝ) (hy : 0 < y) : (∫ x in (0:ℝ)..1, f (σ • hpt x y hy)) = 0 := by
  let s : Review205.Seeds q := ⟨Review205.orbit q σ, σ, hs, rfl⟩
  obtain ⟨i,hi⟩ := (seed_bijective q).2 s
  have e : Review205.orbit q (chart i) = Review205.orbit q σ := congrArg Subtype.val hi
  obtain ⟨t,act⟩ := move (NeZero.pos q) hf.inv e
  have hs' (x : ℝ) : Review205.shift t • hpt x y hy = hpt (x+t) y hy := Review208.line_shift hy x t
  simp only [act,hs']
  exact hf.primitive i y hy t

#print axioms TestCusp.norm_zero
end R7
end GoldbachBelowTwo.Hydra051.Independent
