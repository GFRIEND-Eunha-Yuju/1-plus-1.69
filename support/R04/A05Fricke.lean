import ActualCosets
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 380000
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

/-- The normalizer for the translated chart, transported to arithmetic cusp labels.
There is no reflection, since frequencies keep their signs. -/
def frickePerm (q : ℕ) [NeZero q] : Equiv.Perm (IndexB q) :=
  ((seedEquiv q).trans (chartMap (right_chart (NeZero.pos q)))).trans (seedEquiv q).symm

theorem seed_frickePerm (i : IndexB q) :
    seed (frickePerm q i) = chartMap (right_chart (NeZero.pos q)) (seed i) :=
  (seedEquiv q).apply_symm_apply (chartMap (right_chart (NeZero.pos q)) (seed i))

/-- The integral shift on the left of the Fricke matrix acts trivially.
This works everywhere on the axis, even at the central parameter. -/
theorem regular_fricke (i : IndexB q) (z : ℍ) (t : ℝ) :
    Regular60.E i (fricke q (NeZero.pos q) • z) (spectral t) =
      Regular60.E (frickePerm q i) z (spectral t) := by
  have hγ : InGamma0 q (Review205.shift 1) :=
    (Geo208.BookSieve.chart_periods (NeZero.pos q) 1).1.mpr ⟨1, by simp⟩
  let a := right_chart (NeZero.pos q)
  let U := sigmaOne q * Review205.shift (-1 / (q : ℝ))
  have e : U = Review205.shift 1 * fricke q (NeZero.pos q) :=
    (charts (NeZero.pos q)).2.2.2
  have pull : Review205.wave critical (seed i) t (U • z) =
      Review205.wave critical (chartMap a (seed i)) t z :=
    Review205.wave_pull (q := q) (U := U) (Review205.standard_chart a).2.2.1 critical (seed i) t z
  rw [e, mul_smul, Review205.wave_invariant hγ, ← seed_frickePerm] at pull
  exact (Regular60.wave i t _).symm.trans (pull.trans (Regular60.wave _ t z))

/-- The original cusp is the row label. Only the source of the coefficients changes. -/
def frickeRows (c : Unscaled q) : Unscaled q := fun t i ↦ c t (frickePerm q i)

def InfinityRows (c : Unscaled q) : Prop :=
  ∀ᵐ t : ℝ, ∀ i, Fourier t (fun z ↦ Regular60.E i z (spectral t)) (c t i)

theorem fricke_spatial_iff (c : Unscaled q) :
    SpatialRows c (frickeRows c) ↔ InfinityRows c := by
  constructor
  · intro h
    filter_upwards [h] with t ht i
    exact (ht i).1
  · intro h
    filter_upwards [h] with t ht i
    refine ⟨ht i, ?_⟩
    simp only [regular_fricke]
    exact ht (frickePerm q i)

theorem fricke_incoming_iff (c : Unscaled q) :
    (∃ E, IncomingSeries E ∧ IncomingExpansions E c (frickeRows c)) ↔ InfinityRows c :=
  (spatial_iff c _).trans (fricke_spatial_iff c)

#print axioms regular_fricke
#print axioms fricke_spatial_iff
#print axioms fricke_incoming_iff
/-- The permutation matches the unreflected branch of the signed readout. -/
theorem frickePerm_turn (q : ℕ) [NeZero q] :
    frickePerm q = Scalar208.turn (seedEquiv q) (NeZero.pos q) false := by
  apply Equiv.ext
  intro i
  rfl

/-- Measurements at the test height are related even without a Fourier expansion. -/
theorem measuredW_fricke (i : IndexB q) (d : ℤ) (t : ℝ) :
    measuredW (Regular60.E i) (fricke q (NeZero.pos q)) d t =
      measuredW (Regular60.E (frickePerm q i)) 1 d t := by
  simp only [measuredW, signedIntegral, one_smul, regular_fricke]

/-- Infinity data defined by actual signed integrals. The value at frequency zero
is unused, since the two constant waves are separate witnesses in Fourier. -/
def infinityW (q : ℕ) [NeZero q] : Unscaled q :=
  fun t i n ↦ measuredW (Regular60.E i) 1 n t

theorem fourier_congr_coeff {w : ℍ → ℂ} {t : ℝ} {c d : ℤ → ℂ}
    (hc : Fourier t w c) (e : ∀ n, n ≠ 0 → c n = d n) : Fourier t w d := by
  obtain ⟨A, p, r, hs, hW, h0⟩ := hc
  exact ⟨A, p, r, hs, fun y hy n hn ↦ by rw [hW y hy n hn, e n hn], h0⟩

/-- Read either signed coefficient directly at the test height, including t = 0. -/
theorem fourier_infinityW {t : ℝ} {i : IndexB q} {c : ℤ → ℂ}
    (h : Fourier t (fun z ↦ Regular60.E i z (spectral t)) c) {n : ℤ} (hn : n ≠ 0) :
    c n = infinityW q t i n := by
  obtain ⟨A, p, r, hs, hW, _⟩ := h
  have e := (Split31.reads_at hs t n).2.trans (hW _ (Nat.cast_pos.mpr (testHeight_pos t)) n hn)
  apply measuredW_unique (E := Regular60.E i) (σ := 1) (r := t) hn
  rw [Review208.moment, ← intervalIntegral.integral_of_le zero_le_one] at e
  simpa only [signedIntegral, pt] using e.symm

#print axioms frickePerm_turn
#print axioms measuredW_fricke
#print axioms fourier_infinityW
end GoldbachBelowTwo.Hydra051.Independent
