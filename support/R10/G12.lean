import Same9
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
namespace R10
open R9
open R7 R7.Published
open R6 R6.Sources R6.Page Article4 Article5 FullTest

namespace G12

/- Topacogullari, Acta Arith. 181 (2017), p.151, after Theorem 2.3.
   false = same sign, true = opposite signs.  The raw quotient has no
   prescribed value at 0. Keep the extension in every discrete summand. -/
variable {f : ℝ → ℂ} {t : ℝ} {z : ℂ}

/-- The two integrals on the printed page, with weight zero. -/
def jRaw (f : ℝ → ℂ) (z : ℂ) : ℂ :=
  2 * Real.pi * Complex.I / Complex.sinh (Real.pi * z) *
    ∫ x in Ioi (0 : ℝ), (besselJ (2 * Complex.I * z) x -
      besselJ (-(2 * Complex.I * z)) x) * f x / (x : ℂ)

def kRaw (f : ℝ → ℂ) (z : ℂ) : ℂ :=
  8 * Complex.cosh (Real.pi * z) *
    ∫ x in Ioi (0 : ℝ), besselK (2 * Complex.I * z) x * f x / (x : ℂ)

def jZero (f : ℝ → ℂ) : ℂ :=
  -4 * deriv (fun w : ℂ ↦ ∫ x in Ioi (0 : ℝ),
    (besselJ w x - besselJ (-w) x) * f x / (x : ℂ)) 0

theorem j_eq (f : ℝ → ℂ) (hz : z ≠ 0) : kernel151 false f z = jRaw f z := by
  simp only [kernel151, Bool.false_eq_true, ↓reduceIte, hz, jRaw]

theorem k_eq (f : ℝ → ℂ) (z : ℂ) : kernel151 true f z = kRaw f z := rfl

/-- The real denominators, including the one in the spectral weight. -/
theorem denominators (ht : t ≠ 0) :
    (Real.sinh (Real.pi * t) : ℂ) ≠ 0 ∧ (Real.cosh (Real.pi * t) : ℂ) ≠ 0 := by
  exact ⟨Complex.ofReal_ne_zero.mpr (Real.sinh_eq_zero.not.mpr
    (mul_ne_zero Real.pi_ne_zero ht)), Complex.ofReal_ne_zero.mpr (Real.cosh_pos _).ne'⟩

/-- Direct equalities for every nonzero real parameter. No spectral estimate. -/
theorem real_kernels (f : ℝ → ℂ) (ht : t ≠ 0) :
    kernel151 false f t =
      2 * Real.pi * Complex.I / (Real.sinh (Real.pi * t) : ℂ) *
        (∫ x in Ioi (0 : ℝ), (besselJ (2 * Complex.I * t) x -
          besselJ (-(2 * Complex.I * t)) x) * f x / (x : ℂ)) ∧
    kernel151 true f t =
      8 * (Real.cosh (Real.pi * t) : ℂ) *
        (∫ x in Ioi (0 : ℝ), besselK (2 * Complex.I * t) x * f x / (x : ℂ)) := by
  rw [j_eq f (Complex.ofReal_ne_zero.mpr ht), k_eq, Complex.ofReal_sinh,
    Complex.ofReal_cosh, Complex.ofReal_mul]
  exact ⟨rfl, rfl⟩

/-- Keep the original powers of i, -1 and π visible when setting κ = 0. -/
theorem printed_pos (f : ℝ → ℂ) (ht : 0 < t) :
    kernel151 false f t =
      2 * Real.pi * Complex.I * t ^ (0 : ℕ) / (Real.sinh (Real.pi * t) : ℂ) *
        (∫ x in Ioi (0 : ℝ), (besselJ (2 * Complex.I * t) x -
          (-1 : ℂ) ^ (0 : ℕ) * besselJ (-(2 * Complex.I * t)) x) * f x / (x : ℂ)) ∧
    kernel151 true f t =
      8 * Complex.I ^ (0 : ℕ) * (Real.cosh (Real.pi * t) : ℂ) /
        Real.pi ^ (0 : ℕ) *
        (∫ x in Ioi (0 : ℝ), besselK (2 * Complex.I * t) x * f x / (x : ℂ)) := by
  simpa only [pow_zero, Complex.ofReal_one, mul_one, one_mul, div_one] using
    real_kernels f ht.ne'

theorem inner_integrable (hf : FoldPairs.test f) (z : ℂ) :
    IntegrableOn (fun x : ℝ ↦ (besselJ (2 * Complex.I * z) x -
      besselJ (-(2 * Complex.I * z)) x) * f x / (x : ℂ)) (Ioi 0) ∧
    IntegrableOn (fun x : ℝ ↦ besselK (2 * Complex.I * z) x * f x / (x : ℂ)) (Ioi 0) :=
  ⟨B15.integrable_J_sub hf _, B16.transform_true_integrable hf z⟩

theorem at_zero (f : ℝ → ℂ) :
    kernel151 false f 0 = jZero f ∧ jRaw f 0 = 0 ∧
    kernel151 true f 0 = 8 * ∫ x in Ioi (0 : ℝ), besselK 0 x * f x / (x : ℂ) := by
  simp [kernel151, jZero, jRaw]

theorem zero_limit (hf : FoldPairs.test f) :
    Tendsto (fun s : ℝ ↦ jRaw f s) (𝓝[≠] (0 : ℝ)) (𝓝 (jZero f)) := by
  have hc := (FullTest.cont_zero hf).tendsto.comp
    (Complex.continuous_ofReal.continuousAt (x := (0 : ℝ))).tendsto
  rw [← (at_zero f).1]
  refine (hc.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact j_eq f (Complex.ofReal_ne_zero.mpr hs)

#print besselJ
#print besselK
#print axioms denominators
#print axioms real_kernels
#print axioms printed_pos
#print axioms inner_integrable
#print axioms at_zero
#print axioms zero_limit

variable {q : ℕ} [NeZero q]
attribute [local instance] Incident.fin

/-- There is no puncture to discard in the discrete sum. -/
theorem M_J (S : Bare q) (h n : ℕ) (f : ℝ → ℂ) :
    R9.Paper.M S false h n f =
      ∑' i, conj (S.F.rhoW i 1 h) * S.F.rhoW i (fricke q (NeZero.pos q)) n *
        ((Real.sqrt ((h : ℝ) * n) : ℂ) / Complex.cosh (Real.pi * S.t i)) *
        (if S.t i = 0 then jZero f else jRaw f (S.t i)) := by
  unfold R9.Paper.M
  apply tsum_congr
  intro i
  rfl

theorem wt_zero (S : Bare q) (h n i : ℕ) (f : ℝ → ℂ) (hi : S.t i = 0) :
    Sources.wt S false h n f i =
      conj (S.F.rhoW i 1 h) * S.F.rhoW i (fricke q (NeZero.pos q)) n *
      (Real.sqrt ((h : ℝ) * n) : ℂ) * jZero f := by
  simp only [Sources.wt, hi, Review101.idx, Bool.false_eq_true, ↓reduceIte,
    mul_zero, Complex.cosh_zero, div_one, (at_zero f).1]

theorem wt_K (S : Bare q) (h n i : ℕ) (f : ℝ → ℂ) :
    Sources.wt S true h n f i =
      8 * (Real.sqrt ((h : ℝ) * n) : ℂ) * conj (S.F.rhoW i 1 h) *
        S.F.rhoW i (fricke q (NeZero.pos q)) (-(n : ℤ)) *
        ∫ x in Ioi (0 : ℝ), besselK (2 * Complex.I * S.t i) x * f x / (x : ℂ) := by
  have hc : Complex.cosh (Real.pi * S.t i) ≠ 0 := by
    rw [Sources.cosh_param]
    exact EKLimit.cosh_ne (EKBlock.strip_spec_pos (S.rows.positive i))
  rw [Sources.wt, k_eq, kRaw, show Review101.idx true n = -(n : ℤ) from rfl]
  field_simp

theorem M_K (S : Bare q) (h n : ℕ) (f : ℝ → ℂ) :
    R9.Paper.M S true h n f =
      ∑' i, 8 * (Real.sqrt ((h : ℝ) * n) : ℂ) * conj (S.F.rhoW i 1 h) *
        S.F.rhoW i (fricke q (NeZero.pos q)) (-(n : ℤ)) *
        ∫ x in Ioi (0 : ℝ), besselK (2 * Complex.I * S.t i) x * f x / (x : ℂ) := by
  unfold R9.Paper.M
  exact tsum_congr (fun i ↦ wt_K S h n i f)

/-- The density after including 1/(4π). At the singleton 0 use this J
expression only as an a.e. representative of the continuous term. -/
def densityJ (D : Incident q) (h n : ℕ) (f : ℝ → ℂ) (j : D.ι) (t : ℝ) : ℂ :=
  Complex.I / (2 * (Real.sinh (Real.pi * t) : ℂ) * (Real.cosh (Real.pi * t) : ℂ)) *
    (Real.sqrt ((h : ℝ) * n) : ℂ) * conj (D.X t j h) * D.Y t j n *
    ∫ x in Ioi (0 : ℝ), (besselJ (2 * Complex.I * t) x -
      besselJ (-(2 * Complex.I * t)) x) * f x / (x : ℂ)

def densityK (D : Incident q) (h n : ℕ) (f : ℝ → ℂ) (j : D.ι) (t : ℝ) : ℂ :=
  (2 / Real.pi : ℂ) * (Real.sqrt ((h : ℝ) * n) : ℂ) *
    conj (D.X t j h) * D.Y t j (-(n : ℤ)) *
    ∫ x in Ioi (0 : ℝ), besselK (2 * Complex.I * t) x * f x / (x : ℂ)

theorem wave_J (D : Incident q) (h n : ℕ) (f : ℝ → ℂ) (j : D.ι) (ht : t ≠ 0) :
    (1 / (4 * Real.pi) : ℂ) * Page.wave D false h n f j t =
      densityJ D h n f j t := by
  obtain ⟨hs, hc⟩ := denominators ht
  have hp : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [Page.wave, (real_kernels f ht).1, densityJ, show Review101.idx false n = (n : ℤ) from rfl]
  field_simp
  ring

theorem wave_K (D : Incident q) (h n : ℕ) (f : ℝ → ℂ) (j : D.ι) (t : ℝ) :
    (1 / (4 * Real.pi) : ℂ) * Page.wave D true h n f j t =
      densityK D h n f j t := by
  have hc := Complex.ofReal_ne_zero.mpr (Real.cosh_pos (Real.pi * t)).ne'
  have hp : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [Page.wave, k_eq, kRaw, densityK, show Review101.idx true n = -(n : ℤ) from rfl,
    ← Complex.ofReal_mul, ← Complex.ofReal_cosh]
  field_simp
  ring

theorem continuous_J (D : Incident q) (h n : ℕ) (f : ℝ → ℂ) :
    Page.continuous D false h n f = ∑ j, ∫ t : ℝ, densityJ D h n f j t := by
  unfold Page.continuous
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [Measure.ae_ne (volume : Measure ℝ) 0] with t ht using wave_J D h n f j ht

theorem continuous_K (D : Incident q) (h n : ℕ) (f : ℝ → ℂ) :
    Page.continuous D true h n f = ∑ j, ∫ t : ℝ, densityK D h n f j t := by
  unfold Page.continuous
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall (wave_K D h n f j))


/-- The discrete removable point is exactly the eigenvalue 1/4. -/
theorem zero_iff_quarter (S : Bare q) (i : ℕ) : S.t i = 0 ↔ S.F.ev i = 1 / 4 := by
  have e := S.eig i
  constructor
  · intro h
    apply Complex.ofReal_injective
    rw [← e, h]
    norm_num
  · intro h
    rw [h, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat] at e
    exact sq_eq_zero_iff.mp (add_left_cancel (e.trans (add_zero _).symm))

/-- The unextended J quotient agrees at zero precisely in this case. -/
theorem raw_zero_iff (f : ℝ → ℂ) :
    kernel151 false f 0 = jRaw f 0 ↔
      deriv (fun w : ℂ ↦ ∫ x in Ioi (0 : ℝ),
        (besselJ w x - besselJ (-w) x) * f x / (x : ℂ)) 0 = 0 := by
  rw [(at_zero f).1, (at_zero f).2.1, jZero, mul_eq_zero]
  norm_num

theorem wave_zero (D : Incident q) (h n : ℕ) (f : ℝ → ℂ) (j : D.ι) :
    Page.wave D false h n f j 0 =
      conj (D.X 0 j h) * D.Y 0 j n * (Real.sqrt ((h : ℝ) * n) : ℂ) * jZero f := by
  simp only [Page.wave, Review101.idx, Bool.false_eq_true, ↓reduceIte,
    mul_zero, Real.cosh_zero, Complex.ofReal_one, div_one, Complex.ofReal_zero, (at_zero f).1]

#print axioms j_eq
#print axioms k_eq
#print axioms M_J
#print axioms wt_zero
#print axioms wt_K
#print axioms M_K
#print axioms wave_J
#print axioms wave_K
#print axioms continuous_J
#print axioms continuous_K
#print axioms zero_iff_quarter
#print axioms raw_zero_iff
#print axioms wave_zero

end G12
end R10
end GoldbachBelowTwo.Hydra051.Independent
