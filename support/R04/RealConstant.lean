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

namespace RealConstant

/-- Determinant of the powers at heights 2 and 1, in this order. -/
def det (s : ℂ) : ℂ := (2 : ℂ) ^ s - (2 : ℂ) ^ (1 - s)

private theorem pow_entire (a : ℂ) (ha : a ≠ 0) :
    Differentiable ℂ (fun s : ℂ ↦ a ^ s) ∧
    Differentiable ℂ (fun s : ℂ ↦ a ^ (1 - s)) :=
  ⟨differentiable_id.const_cpow (.inl ha),
    ((differentiable_const (1 : ℂ)).sub differentiable_id).const_cpow (.inl ha)⟩

theorem det_entire : Differentiable ℂ det := by
  obtain ⟨h, h'⟩ := pow_entire 2 (by norm_num)
  exact h.sub h'

/-- This exceptional set is independent of the numerator, chart and height. -/
theorem countable_bad : {t : ℝ | det (spectral t) = 0}.Countable := by
  have h : AnalyticOnNhd ℂ det univ := fun z _ ↦ det_entire.analyticAt z
  have h0 : det 0 ≠ 0 := by norm_num [det]
  have hne : {z : ℂ | det z = 0}ᶜ ∈ codiscrete ℂ :=
    (h.eqOn_zero_or_eventually_ne_zero_of_preconnected isPreconnected_univ).resolve_left
      (fun he ↦ h0 (he (mem_univ 0)))
  have hc : {z : ℂ | det z = 0}.Countable :=
    (HereditarilyLindelofSpace.isLindelof _).countable_of_isDiscrete
      (compl_mem_codiscrete_iff.mp hne).2
  exact hc.preimage spectral_inj

theorem ae_det : ∀ᵐ t : ℝ, det (spectral t) ≠ 0 := by
  rw [ae_iff]
  simpa only [ne_eq, not_not] using countable_bad.measure_zero volume

variable (N : ∀ k : ℝ, 0 < k → ℂ → ℂ)

/-- Cramer numerators use only two evaluations. -/
def left (s : ℂ) : ℂ := N 2 (by norm_num) s - N 1 one_pos s * (2 : ℂ) ^ (1 - s)

def right (s : ℂ) : ℂ := N 1 one_pos s * (2 : ℂ) ^ s - N 2 (by norm_num) s

variable (hN : ∀ (k : ℝ) (hk : 0 < k), Differentiable ℂ (N k hk))
  (hH : ∀ s : ℂ, 1 < s.re → ∃ p r : ℂ, ∀ (k : ℝ) (hk : 0 < k),
    N k hk s = dc s (1 - s) p r k)

include hN hH in
/-- Continue the cleared identity separately for each height. The original two
coefficients on the open half-plane need no regularity and no global choice. -/
theorem cleared (k : ℝ) (hk : 0 < k) (s : ℂ) :
    det s * N k hk s = dc s (1 - s) (left N s) (right N s) k := by
  have h1 := hN 1 one_pos
  have h2 := hN 2 (by norm_num)
  obtain ⟨hX, hY⟩ := pow_entire 2 (by norm_num)
  obtain ⟨hu, hv⟩ := pow_entire k (Complex.ofReal_ne_zero.mpr hk.ne')
  have hl : Differentiable ℂ (left N) := h2.sub (h1.mul hY)
  have hr : Differentiable ℂ (right N) := (h1.mul hX).sub h2
  have hf : AnalyticOnNhd ℂ (fun z ↦ det z * N k hk z) univ :=
    fun z _ ↦ (det_entire.mul (hN k hk)).analyticAt z
  have hg : AnalyticOnNhd ℂ (fun z ↦ dc z (1 - z) (left N z) (right N z) k) univ :=
    fun z _ ↦ ((hl.mul hu).add (hr.mul hv)).analyticAt z
  refine congrFun (hf.eq_of_eventuallyEq hg (z₀ := (2 : ℂ)) ?_) s
  have hp : ∀ᶠ z : ℂ in 𝓝 (2 : ℂ), 1 < z.re :=
    (Complex.continuous_re.tendsto 2).eventually (lt_mem_nhds (by norm_num))
  filter_upwards [hp] with z hz
  obtain ⟨p, r, hpr⟩ := hH z hz
  simp only [det, left, right, hpr, dc, Complex.ofReal_one, Complex.one_cpow,
    Complex.ofReal_ofNat]
  ring

include hN hH in
/-- Pointwise recovery on a fixed good set, valid for all positive real heights. -/
theorem at_good (s : ℂ) (hs : det s ≠ 0) (k : ℝ) (hk : 0 < k) :
    N k hk s = dc s (1 - s) (left N s / det s) (right N s / det s) k := by
  apply mul_left_cancel₀ hs
  rw [cleared N hN hH k hk s]
  unfold dc
  field_simp

include hN hH in
/-- The exact constant-mode conclusion in the normalization of `Independent.Fourier`. -/
theorem ae_dc :
    ∀ᵐ t : ℝ, ∃ p r : ℂ, ∀ (k : ℝ) (hk : 0 < k),
      N k hk (spectral t) = dc (1/2 + (t : ℂ)*Complex.I) (1/2 - (t : ℂ)*Complex.I) p r k := by
  filter_upwards [ae_det] with t ht
  refine ⟨left N (spectral t) / det (spectral t), right N (spectral t) / det (spectral t), ?_⟩
  intro k hk
  rw [at_good N hN hH _ ht k hk, show 1 - spectral t = 1/2 - (t : ℂ)*Complex.I by
    unfold spectral
    ring]
  rfl

include hN in
/-- An identity on the half-plane for a quotient also suffices. The denominator
must be nonzero there. On the real axis only pointwise scalar division is used. -/
theorem good_quotient (d : ℂ → ℂ) (hd : ∀ s : ℂ, 1 < s.re → d s ≠ 0)
    (hQ : ∀ s : HalfPlane, ∃ p r : ℂ, ∀ (k : ℝ) (hk : 0 < k),
      N k hk s.1 / d s.1 = dc s.1 (1 - s.1) p r k)
    (t : ℝ) (ht : det (spectral t) ≠ 0) :
    ∃ p r : ℂ, ∀ (k : ℝ) (hk : 0 < k),
      N k hk (spectral t) / d (spectral t) =
        dc (1/2 + (t : ℂ)*Complex.I) (1/2 - (t : ℂ)*Complex.I) p r k := by
  have h : ∀ s : ℂ, 1 < s.re → ∃ p r : ℂ, ∀ (k : ℝ) (hk : 0 < k),
      N k hk s = dc s (1 - s) p r k := by
    intro s hs
    obtain ⟨p, r, hpr⟩ := hQ ⟨s, hs⟩
    refine ⟨p * d s, r * d s, fun k hk ↦ ?_⟩
    rw [(div_eq_iff (hd s hs)).mp (hpr k hk)]
    unfold dc
    ring
  refine ⟨left N (spectral t) / det (spectral t) / d (spectral t),
    right N (spectral t) / det (spectral t) / d (spectral t), fun k hk ↦ ?_⟩
  rw [at_good N hN h _ ht k hk, show 1 - spectral t = 1/2 - (t : ℂ)*Complex.I by
    unfold spectral
    ring]
  simp only [dc, spectral, div_eq_mul_inv]
  ring

variable {q : ℕ} [NeZero q]

/-- Pass a common scalar through the project's Fourier moment, including mode 0. -/
theorem moment_div (n : ℤ) (f : ℝ → ℂ) (d : ℂ) :
    Review208.moment n (fun x ↦ f x / d) = Review208.moment n f / d := by
  rw [Review208.moment, Review208.moment, ← integral_div]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  ring

/-- The entire function required here is the zero mode of the numerator,
not the pointwise numerator evaluated at a single point of the upper half-plane. -/
def numeratorMode (i : IndexB q) (σ : SL2R) (k : ℝ) (hk : 0 < k) (s : ℂ) : ℂ :=
  Review208.moment 0 (fun x ↦ Regular60.N i (σ • upperLine k hk x) s)

/-- A single full-measure set works simultaneously for every level, cusp and chart.
Only the analytic input about the integrated numerator and the half-plane zero
mode of the actual height series remain as premises. -/
theorem ae_regular :
    ∀ᵐ t : ℝ, ∀ (q : ℕ) [NeZero q] (i : IndexB q) (σ : SL2R),
    (∀ (k : ℝ) (hk : 0 < k), Differentiable ℂ (numeratorMode i σ k hk)) →
    (∀ s : HalfPlane, ∃ p r : ℂ, ∀ (k : ℝ) (hk : 0 < k),
      Review208.moment 0
        (fun x ↦ Review205.heightSeries (seed i).val (σ • upperLine k hk x) s) =
        dc s.1 (1 - s.1) p r k) →
    ∃ p r : ℂ, ∀ (k : ℝ) (hk : 0 < k),
      Review208.moment 0 (fun x ↦ Regular60.E i (σ • upperLine k hk x) (spectral t)) =
        dc (1/2 + (t : ℂ)*Complex.I) (1/2 - (t : ℂ)*Complex.I) p r k := by
  filter_upwards [ae_det] with t ht
  intro b hb i σ hnum hhalf
  have hQ : ∀ s : HalfPlane, ∃ p r : ℂ, ∀ (k : ℝ) (hk : 0 < k),
      numeratorMode i σ k hk s.1 / Packet60.D b s.1 = dc s.1 (1 - s.1) p r k := by
    intro s
    obtain ⟨p, r, hpr⟩ := hhalf s
    refine ⟨p, r, fun k hk ↦ ?_⟩
    rw [numeratorMode, ← moment_div, ← hpr k hk]
    exact congrArg (Review208.moment 0)
      (funext fun x ↦ (Regular60.numerator i).choose_spec.2.2 (σ • upperLine k hk x) s)
  obtain ⟨p, r, hpr⟩ := good_quotient (numeratorMode i σ) hnum (Packet60.D b)
    (fun _ hs ↦ Packet60.D_ne b hs) hQ t ht
  refine ⟨p, r, fun k hk ↦ ?_⟩
  rw [← hpr k hk, numeratorMode, ← moment_div]
  rfl

#print axioms countable_bad
#print axioms cleared
#print axioms at_good
#print axioms ae_dc
#print axioms good_quotient
#print axioms moment_div
#print axioms ae_regular

end RealConstant
end GoldbachBelowTwo.Hydra051.Independent

