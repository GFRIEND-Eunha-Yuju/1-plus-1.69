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

namespace E12

/- T17, Theorem 2.3, second equality, κ = 0, σa = σb = I.
   Keep an independent spectral parameter for the discrete rows. -/
variable {m : ℕ}

def maass (T : Maa) (τ : ℕ → ℂ) (h n : ℕ) (f : ℝ → ℂ) (i : ℕ) : ℂ :=
  conj (T.rhoW i 1 h) * T.rhoW i 1 (-(n : ℤ)) *
    ((Real.sqrt ((h:ℝ)*n) : ℂ) / Complex.cosh (Real.pi * τ i)) *
      kernel151 true f (τ i)

def density (c : Coeff m) (h n : ℕ) (t : ℝ) : ℂ :=
  ∑ j, conj (c t j h) * c t j (-(n : ℤ)) *
    ((Real.sqrt ((h:ℝ)*n) : ℂ) / (Real.cosh (Real.pi*t) : ℂ))

def incoming (c : Coeff m) (h n : ℕ) (f : ℝ → ℂ) (j : Fin m) (t : ℝ) : ℂ :=
  conj (c t j h) * c t j (-(n : ℤ)) *
    ((Real.sqrt ((h:ℝ)*n) : ℂ) / (Real.cosh (Real.pi*t) : ℂ)) *
      kernel151 true f t

def eis (c : Coeff m) (h n : ℕ) (f : ℝ → ℂ) : ℂ :=
  ∑ j, (1 / (4 * Real.pi) : ℂ) * ∫ t : ℝ, incoming c h n f j t

def columns (c : Coeff m) (h n : ℕ) : ℝ → ℂ :=
  FoldPairs.product (printed c h) (printed c (Review101.idx true n))

theorem negative_kernel (f : ℝ → ℂ) (z : ℂ) :
    negK f z = kernel151 true f z ∧
    kernel151 true f z = 8 * Complex.cosh (Real.pi * z) *
      ∫ x in Ioi (0:ℝ), besselK (2 * Complex.I * z) x * f x / (x:ℂ) :=
  ⟨rfl,rfl⟩

theorem real_kernel (f : ℝ → ℂ) (t : ℝ) :
    kernel151 true f t = Scalar208.kernel true f t := negK_real f t

theorem maass_eq (T : Maa) (τ : ℕ → ℂ)
    (eig : ∀ i, 1/4 + τ i ^ 2 = (T.ev i : ℂ)) (h n : ℕ) (f : ℝ → ℂ) :
    maass T τ h n f = fun i => negK f (spec (T.ev i)) *
      (EKBlock.pair T h 1 (Review101.idx true n) i * EKBlock.factor h n (T.ev i)) := by
  funext i
  have hs : τ i ^ 2 = spec (T.ev i) ^ 2 :=
    add_left_cancel ((eig i).trans (spec_sq (T.ev i)).symm)
  unfold maass
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with ht|ht
  · rw [ht, mul_comm _ (kernel151 _ _ _)]
    rfl
  · rw [ht, FullTest.kernel_even, mul_neg, Complex.cosh_neg, mul_comm _ (kernel151 _ _ _)]
    rfl

theorem columns_eq (c : Coeff m) (h n : ℕ) : columns c h n = density c h n := by
  funext t
  unfold columns FoldPairs.product density
  refine Finset.sum_congr rfl fun j _ => ?_
  exact T17Bridge74.factor true h n t (c t j h) (c t j (-(n : ℤ)))

theorem integrand_eq (c : Coeff m) (h n : ℕ) (f : ℝ → ℂ) :
    (fun t => columns c h n t * Scalar208.kernel true f t) =
      fun t => ∑ j, incoming c h n f j t := by
  funext t
  rw [columns_eq, density, Finset.sum_mul, ← real_kernel]
  rfl

theorem continuous_eq (c : Coeff m) (h n : ℕ) (f : ℝ → ℂ)
    (hi : ∀ j, Integrable (incoming c h n f j)) :
    Integrable (fun t => columns c h n t * Scalar208.kernel true f t) ∧
    axisVal (columns c h n) true f = eis c h n f := by
  unfold axisVal eis
  rw [integrand_eq, ← Finset.mul_sum, ← integral_finsetSum Finset.univ
    (f := incoming c h n f) (fun j _ => hi j)]
  exact ⟨integrable_finsetSum (f := incoming c h n f) Finset.univ (fun j _ => hi j), rfl⟩

theorem geometry_eq (q h n : ℕ) (f : ℝ → ℂ) :
    kloostermanSide q 1 1 h (Review101.idx true n) f =
      ∑' γ : modulusSet q 1 1, kloostermanSum q 1 1 h (-(n:ℤ)) γ / (γ.val:ℂ) *
        f (4 * Real.pi * Real.sqrt ((h:ℝ)*n) / γ.val) := by
  unfold kloostermanSide
  refine tsum_congr fun γ => ?_
  rw [Complex.ofReal_div, Complex.ofReal_one, Z216.Fold.Print.T17.idx_abs]
  simp only [Review101.idx, ↓reduceIte]
  ring

#print axioms negative_kernel
#print axioms real_kernel
#print axioms maass_eq
#print axioms columns_eq
#print axioms integrand_eq
#print axioms continuous_eq
#print axioms geometry_eq

/-- The numerical equality at fixed data, in the exact direction of T17 p.151.
No convergence condition on the discrete series is used to identify its terms. -/
theorem value_iff (q h n : ℕ) (T : Maa) (τ : ℕ → ℂ)
    (eig : ∀ i, 1/4 + τ i ^ 2 = (T.ev i : ℂ)) (c : Coeff m) (f : ℝ → ℂ)
    (hi : ∀ j, Integrable (incoming c h n f j)) (d : ℂ) :
    (HasSum (fun i => negK f (spec (T.ev i)) *
      (EKBlock.pair T h 1 (Review101.idx true n) i * EKBlock.factor h n (T.ev i))) d ∧
      Integrable (fun t => columns c h n t * Scalar208.kernel true f t) ∧
      d + axisVal (columns c h n) true f =
        kloostermanSide q 1 1 h (Review101.idx true n) f) ↔
    (HasSum (maass T τ h n f) d ∧
      kloostermanSide q 1 1 h (-(n:ℤ)) f = d + eis c h n f) := by
  obtain ⟨hi',hv⟩ := continuous_eq c h n f hi
  rw [maass_eq T τ eig, hv, and_iff_right hi']
  exact and_congr Iff.rfl eq_comm

/-- Prefix form of T17 with its actual analytic side conditions displayed.
All full-axis integrals are taken separately over the incident cusps. -/
def standard (q h : ℕ) (T : Maa) (τ : ℕ → ℂ) (c : Coeff m) : Prop :=
  ∀ n : ℕ, 0 < n → Measurable (density c h n) ∧
    ∀ f : ℝ → ℂ, FoldPairs.test f →
      (∀ j, Integrable (incoming c h n f j)) ∧ Summable (maass T τ h n f) ∧
      ∃ d : ℂ, Tendsto (Ordered23.maassPrefix (maass T τ h n f)) atTop (𝓝 d) ∧
        kloostermanSide q 1 1 h (-(n:ℤ)) f = d + eis c h n f

/-- No hidden interchange of a sum and an integral. The original AxisMinus
asks only for aggregate integrability, so retain the per-cusp condition here. -/
theorem axis_iff (q h : ℕ) (T : Maa) (τ : ℕ → ℂ)
    (eig : ∀ i, 1/4 + τ i ^ 2 = (T.ev i : ℂ)) (c : Coeff m) :
    standard q h T τ c ↔
    AxisMinus T q h (columns c h) ∧
      ∀ n : ℕ, 0 < n → ∀ f, FoldPairs.test f → ∀ j, Integrable (incoming c h n f j) := by
  constructor
  · intro s
    refine ⟨?_,fun n hn f hf => ((s n hn).2 f hf).1⟩
    intro n hn
    refine ⟨(columns_eq c h n).symm ▸ (s n hn).1,?_⟩
    intro f hf
    obtain ⟨hi,ha,d,hd,he⟩ := (s n hn).2 f hf
    have e := tendsto_nhds_unique (Ordered23.maassPrefix_limit ha) hd
    exact ⟨d,(value_iff q h n T τ eig c f hi d).mpr ⟨e ▸ ha.hasSum,he⟩⟩
  · rintro ⟨a,rows⟩ n hn
    refine ⟨(columns_eq c h n) ▸ (a n hn).1,?_⟩
    intro f hf
    obtain ⟨d,p⟩ := (a n hn).2 f hf
    have hi := rows n hn f hf
    obtain ⟨hs,he⟩ := (value_iff q h n T τ eig c f hi d).mp p
    exact ⟨hi,hs.summable,d,hs.tsum_eq ▸ Ordered23.maassPrefix_limit hs.summable,he⟩

#print axioms value_iff
#print axioms axis_iff

/-- The coefficient after cancelling cosh on the open spectral cross.
In the sqrt(y) K convention the same constant is 2. -/
def kIntegral (f : ℝ → ℂ) (z : ℂ) : ℂ :=
  ∫ x in Ioi (0:ℝ), besselK (2 * Complex.I * z) x * f x / (x:ℂ)

theorem cancel_cosh (h n : ℕ) (f : ℝ → ℂ) (z x y : ℂ)
    (hz : Complex.cosh (Real.pi*z) ≠ 0) :
    conj x * y * ((Real.sqrt ((h:ℝ)*n):ℂ) / Complex.cosh (Real.pi*z)) *
      kernel151 true f z =
    8 * (Real.sqrt ((h:ℝ)*n):ℂ) * conj x * y * kIntegral f z := by
  rw [(negative_kernel f z).2]
  unfold kIntegral
  field_simp

theorem discrete_constant (T : Maa) (H : HolData) (h n : ℕ) (f : ℝ → ℂ)
    (i : ℕ) (hp : 0 < T.ev i) :
    maass T (fun k => spec (T.ev k)) h n f i =
      2 * conj ((table T H).rho i 1 h) * (table T H).rho i 1 (-(n:ℤ)) *
        kIntegral f (spec (T.ev i)) := by
  unfold maass
  rw [cancel_cosh _ _ _ _ _ _ (EKLimit.cosh_ne (EKBlock.strip_spec_pos hp))]
  simp only [table, Int.natAbs_neg, Int.natAbs_natCast, map_mul, map_ofNat,
    Complex.conj_ofReal, Real.sqrt_mul (Nat.cast_nonneg h), Complex.ofReal_mul]
  ring

theorem incoming_constant (c : Coeff m) (h n : ℕ) (f : ℝ → ℂ) (j : Fin m) (t : ℝ) :
    (1 / (4 * Real.pi) : ℂ) * incoming c h n f j t =
      (2 / Real.pi : ℂ) * (Real.sqrt ((h:ℝ)*n):ℂ) *
        conj (c t j h) * c t j (-(n:ℤ)) * kIntegral f t := by
  have hz := Complex.ofReal_ne_zero.mpr (Real.cosh_pos (Real.pi*t)).ne'
  unfold incoming
  rw [Complex.ofReal_cosh, Complex.ofReal_mul] at hz ⊢
  rw [cancel_cosh _ _ _ _ _ _ hz]
  ring

#print axioms cancel_cosh
#print axioms discrete_constant
#print axioms incoming_constant

/-- Full statement with no extra analytic premise. Keep the finite incoming
sum inside the integral, exactly as permitted by AxisMinus. -/
theorem axis_full_iff (q h : ℕ) (T : Maa) (c : Coeff m) :
    AxisMinus T q h (fun n => FoldPairs.product (printed c h)
      (printed c (Review101.idx true n))) ↔
    ∀ n : ℕ, 0 < n → Measurable (density c h n) ∧
      ∀ f : ℝ → ℂ, FoldPairs.test f → ∃ d : ℂ,
        HasSum (maass T (fun i => spec (T.ev i)) h n f) d ∧
        Integrable (fun t => ∑ j, incoming c h n f j t) ∧
        (∑' γ : modulusSet q 1 1, kloostermanSum q 1 1 h (-(n:ℤ)) γ / (γ.val:ℂ) *
          f (4 * Real.pi * Real.sqrt ((h:ℝ)*n) / γ.val)) =
        d + (1 / (4 * Real.pi) : ℂ) * ∫ t : ℝ, ∑ j, incoming c h n f j t := by
  change AxisMinus T q h (columns c h) ↔ _
  unfold AxisMinus
  refine forall_congr' fun n => imp_congr_right fun _ => and_congr ?_ ?_
  · rw [columns_eq]
  refine forall_congr' fun f => imp_congr_right fun _ => exists_congr fun d => ?_
  unfold axisVal
  rw [maass_eq T _ (fun i => spec_sq (T.ev i)), integrand_eq, geometry_eq]
  exact and_congr Iff.rfl (and_congr Iff.rfl eq_comm)

/-- Rewriting only the scalar equality, without asking for a series limit. -/
theorem numeric_iff (q h n : ℕ) (c : Coeff m) (f : ℝ → ℂ) (d : ℂ)
    (hi : ∀ j, Integrable (incoming c h n f j)) :
    d + axisVal (columns c h n) true f = kloostermanSide q 1 1 h (Review101.idx true n) f ↔
    (∑' γ : modulusSet q 1 1, kloostermanSum q 1 1 h (-(n:ℤ)) γ / (γ.val:ℂ) *
      f (4 * Real.pi * Real.sqrt ((h:ℝ)*n) / γ.val)) = d + eis c h n f := by
  rw [(continuous_eq c h n f hi).2, geometry_eq]
  exact eq_comm

theorem moduli (q : ℕ) (γ : ℝ) :
    γ ∈ modulusSet q 1 1 ↔ ∃ r : ℕ, 0 < r ∧ q ∣ r ∧ γ = (r:ℝ) :=
  mem_modulusSet_one

theorem phase (q h n : ℕ) (γ : ℝ) :
    kloostermanSum q 1 1 h (-(n:ℤ)) γ =
      ∑ᶠ p ∈ doubleCosetReps q 1 1 γ, eAdd (((h:ℝ)*p.1 - (n:ℝ)*p.2)/γ) := by
  simp only [kloostermanSum, Int.cast_neg, Int.cast_natCast, neg_mul, sub_eq_add_neg]

#print axioms axis_full_iff
#print axioms numeric_iff
#print axioms moduli
#print axioms phase

end E12
end R8
end GoldbachBelowTwo.Hydra051.Independent
