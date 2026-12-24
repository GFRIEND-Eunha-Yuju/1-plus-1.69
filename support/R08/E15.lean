import Direct7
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
namespace R8
open R7 R7.Published
open R6 R6.Sources R6.Page Article4 Article5 FullTest

namespace E15

variable {q m : ℕ} [NeZero q]

/-- Both signs of the measured coefficient agree away from zero with the raw column
after reindexing. Only the sum is invariant under the sign change. -/
private theorem density_eq [Fintype (Review205.Seeds q)] (e : Fin m ≃ IndexB q)
    (b : Bool) {n : ℕ} (hn : 0 < n) {t : ℝ} (ht : t ≠ 0) :
    (∑ i, (n:ℝ) * ‖infinityW q t (e i) (Review101.idx b n)‖^2 / Real.cosh (Real.pi*t)) =
      squareCol (rawF q (Review101.idx b n)) t := by
  rw [← signed_norm (fun t i ↦ infinityW q t (e i)) b n t]
  unfold squareCol
  refine Fintype.sum_equiv (e.trans (seedEquiv q)) _ _ fun i ↦ ?_
  have he : rawF q (Review101.idx b n) t (seedEquiv q (e i)) =
      printed (fun t j ↦ infinityW q t (e j)) (Review101.idx b n) t i :=
    Regular60.read (e i) 1 ht (Z216.Fold.Print.T17.idx_ne b hn)
  exact congrArg (fun z : ℂ ↦ ‖z‖ ^ 2) he.symm

/-- Reflection permutes the incoming cusps. No parity assumption on a single row. -/
private theorem raw_square_sign [Fintype (Review205.Seeds q)] (b : Bool) (n : ℕ) (t : ℝ) :
    squareCol (rawF q (Review101.idx b n)) t = squareCol (rawF q n) t := by
  cases b
  · rfl
  · unfold squareCol
    rw [← Equiv.sum_comp (seedEquiv q), ← Equiv.sum_comp (seedEquiv q)
      (fun i => ‖rawF q n t i‖ ^ 2)]
    refine Eq.trans ?_ (Equiv.sum_comp (NegHeight61.mirror q)
      (fun i => ‖rawF q n t (seedEquiv q i)‖ ^ 2))
    exact Finset.sum_congr rfl fun i _ =>
      congrArg (fun z : ℂ => ‖z‖ ^ 2) (NegHeight61.observe_mirror i n t)

/-- Keep the time loss from E07 at most a square root on the window.
The extra factor of two is independent of the level and the enumeration. -/
private theorem quarter_window {A : ℝ} (hA : 0 < A) (q n d : ℕ) (hq : 0 < q) (hd : 0 < d)
    {V t : ℝ} (hV : 1 ≤ V) (ht : |t| ≤ V) :
    A * ((q:ℝ) * (n:ℝ)^2 * (1+|t|))^(1/4:ℝ) * Nat.gcd n d / d ≤
      2 * A * Real.sqrt ((q:ℝ)*n*V) := by
  have hq1 : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hq2 : (q:ℝ)^(1/4:ℝ) ≤ Real.sqrt q := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hq1 (by norm_num)
  have hn : ((n:ℝ)^2)^(1/4:ℝ) = Real.sqrt n := by
    rw [← Real.rpow_natCast_mul (Nat.cast_nonneg n), Real.sqrt_eq_rpow]
    norm_num
  have ht2 : (1+|t|)^(1/4:ℝ) ≤ 2 * Real.sqrt V := by
    have h1 : 1 ≤ 1+|t| := le_add_of_nonneg_right (abs_nonneg t)
    calc
      _ ≤ (1+|t|)^(1/2:ℝ) := Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
      _ = Real.sqrt (1+|t|) := (Real.sqrt_eq_rpow _).symm
      _ ≤ _ := by
        refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
        rw [mul_pow, Real.sq_sqrt (zero_le_one.trans hV)]
        linarith
  calc
    _ ≤ A * ((q:ℝ) * (n:ℝ)^2 * (1+|t|))^(1/4:ℝ) := by
      apply (div_le_iff₀ (Nat.cast_pos.mpr hd)).mpr
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.gcd_le_right n hd) (by positivity)
    _ = A * (q:ℝ)^(1/4:ℝ) * Real.sqrt n * (1+|t|)^(1/4:ℝ) := by
      rw [Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (Nat.cast_nonneg q) (sq_nonneg _), hn]
      ring
    _ ≤ A * Real.sqrt q * Real.sqrt n * (2 * Real.sqrt V) := by gcongr
    _ = _ := by
      rw [Real.sqrt_mul (by positivity : 0 ≤ (q:ℝ)*n), Real.sqrt_mul (Nat.cast_nonneg q)]
      ring

/-- The GRH bound on the positive raw column, with the original closed real window. -/
private theorem raw_window [Fintype (Review205.Seeds q)] {A : ℝ} (hA : 0 < A)
    {n : ℕ} (hn : 0 < n) (h : BMAt A (1/4) q n) {V : ℝ} (hV : 1 ≤ V) :
    IntegrableOn (squareCol (rawF q n)) (Icc (-V) V) ∧
      (∫ t in Icc (-V) V, squareCol (rawF q n) t) ≤ 4 * A * Real.sqrt ((q:ℝ)*n*V) * V := by
  have hq := NeZero.pos q
  obtain ⟨hm,hb⟩ := BMAt.transport hq hn h (Equiv.refl (Review205.Seeds q))
  have hmeas : AEStronglyMeasurable (squareCol (rawF q n)) volume :=
    Finset.aestronglyMeasurable_fun_sum (f := fun i t ↦ ‖rawF q n t i‖ ^ 2)
      Finset.univ fun i _ ↦ (hm i).norm.pow 2
  let K := 2 * A * Real.sqrt ((q:ℝ)*n*V)
  have hw : ∀ᵐ t ∂volume.restrict (Icc (-V) V), squareCol (rawF q n) t ≤ K := by
    filter_upwards [ae_restrict_of_ae hb, ae_restrict_mem measurableSet_Icc] with t ht hm'
    exact ht.trans (quarter_window hA q n _ hq (Scalar208.root_pos hq) hV (abs_le.mpr hm'))
  have hc : IntegrableOn (fun _ : ℝ ↦ K) (Icc (-V) V) :=
    integrableOn_const isCompact_Icc.measure_ne_top
  have hi : IntegrableOn (squareCol (rawF q n)) (Icc (-V) V) := by
    refine Integrable.mono' hc hmeas.restrict ?_
    filter_upwards [hw] with t ht
    have hp : 0 ≤ squareCol (rawF q n) t := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
    rwa [Real.norm_of_nonneg hp]
  refine ⟨hi, (integral_mono_ae hi hc hw).trans_eq ?_⟩
  rw [setIntegral_const, Real.volume_real_Icc, max_eq_left (by linarith : 0 ≤ V - -V),
    smul_eq_mul]
  unfold K
  ring

/-- The Continuous26 field of Common23, for every enumeration of the incoming cusps. -/
theorem continuous26 (g : R7.GRH) (e : Fin m ≃ IndexB q) :
    Continuous26 q (fun t j ↦ infinityW q t (e j)) := by
  let _ : Fintype (Review205.Seeds q) := Fintype.ofEquiv _ (seedEquiv q)
  obtain ⟨A,hA,h⟩ := Axis53.recover (Cut59.raw60 g) (1/4) (by norm_num)
  refine ⟨4 * A, by positivity, ?_⟩
  intro b n hn V hV
  obtain ⟨hi,hu⟩ := raw_window hA hn (h q (NeZero.pos q) n hn) hV
  let a := fun t : ℝ ↦
    ∑ j, (n:ℝ) * ‖infinityW q t (e j) (Review101.idx b n)‖^2 / Real.cosh (Real.pi*t)
  have he : a =ᵐ[volume.restrict (Icc (-V) V)] squareCol (rawF q n) := by
    apply ae_restrict_of_ae
    filter_upwards [Measure.ae_ne (volume : Measure ℝ) 0] with t ht
    exact (density_eq e b hn ht).trans (raw_square_sign b n t)
  exact ⟨Integrable.congr hi he.symm, (integral_congr_ae he).trans_le hu⟩

#check @continuous26
#print axioms continuous26
end E15
end R8
end GoldbachBelowTwo.Hydra051.Independent
