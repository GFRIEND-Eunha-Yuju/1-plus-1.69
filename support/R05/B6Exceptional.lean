import Page151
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
namespace GoldbachBelowTwo.Hydra051.Independent.B6
open FoldPairs FoldPairs.EKBlock Review208 Review189 Review161
open Z216.Fold.Print (holo)
open Z216.Fold.Modes.Edge051 Review200.PrintedRaw Geo208.BookSieve
open GoldbachBelowTwo.Zhu
open GoldbachBelowTwo.Hydra051.Cut59 Shift56 Column51 Single49 Axis53 PairRead60 Gauge62 RealCut68
open FoldPairs.ReadLine FoldPairs.RaySum EKUnique

open Projective59 SeriesBridge LongBar66 T17Bridge74

/-- Kim–Sarnak, with the real eigenvalue named explicitly. Only the exceptional
range is needed. No enumeration, choice of roots, existence or Hecke data. -/
def ExceptionalGap : Prop :=
  ∀ q : ℕ, 1 ≤ q → ∀ (κ : ℂ) (f : ℍ → ℂ), IsMaassCuspForm q κ f → f ≠ 0 →
    ∀ a : ℝ, 0 < a → a < 1/4 → (a : ℂ) = 1/4 + κ^2 → 975/4096 ≤ a

/-- The Laplacian has eigenvalue 1/4 + κ² in the project's normalization. -/
def BareKS : Prop :=
  ∀ q : ℕ, 1 ≤ q → ∀ (κ : ℂ) (f : ℍ → ℂ), IsMaassCuspForm q κ f → f ≠ 0 →
    975/4096 ≤ Review207.lapValue κ

theorem ks_constant : (1:ℝ)/4 - (7/64)^2 = 975/4096 := by norm_num

theorem ks_sqrt_iff (a : ℝ) : Real.sqrt (1/4 - a) ≤ 7/64 ↔ 975/4096 ≤ a := by
  rw [Real.sqrt_le_left (by norm_num : (0:ℝ) ≤ 7/64), ← ks_constant]
  constructor <;> intro h <;> linarith only [h]

theorem gap_of_forms (k : BareKS) : ExceptionalGap := by
  intro q hq κ f hf hn a _ _ he
  have h := k q hq κ f hf hn
  rwa [Review207.lapValue, ← he, Complex.ofReal_re] at h

/-- The selected sieve already provides the required nonempty family at 1.
Here 1 denotes the identity scaling matrix for each q, including level one. -/
theorem basis_of_selected (s : P39.Selected39) (q : ℕ) (hq : 1 ≤ q) :
    ∃ B : Book, B.BasisAt q := by
  obtain ⟨B, _, b, _⟩ :=
    P39.chart_basis s hq (w := q) (σ := 1) (Or.inl ⟨rfl, rfl⟩)
  exact ⟨B, b.basis⟩

/-- Build the signed root on any exceptional real eigenvalue. -/
theorem signed_root {a : ℝ} (hlt : a < 1/4) (h : 975/4096 ≤ a) :
    spec a ^ 2 = (a : ℂ) - 1/4 ∧
      ∃ u : ℝ, Complex.I * spec a = (u : ℂ) ∧ 0 ≤ u ∧ u ≤ 7/64 := by
  refine ⟨?_, Real.sqrt (1/4-a), ?_, Real.sqrt_nonneg _, (ks_sqrt_iff a).mpr h⟩
  · linear_combination spec_sq a
  · rw [spec, ite_eq_left hlt, Review207.Scalar216.theta, ← mul_assoc, mul_neg,
      Complex.I_mul_I, neg_neg, one_mul]

theorem exceptional17_of_gap (s : P39.Selected39) (k : ExceptionalGap) :
    Exceptional17 := by
  intro q hq
  obtain ⟨B, hb⟩ := basis_of_selected s q hq
  refine ⟨B, fun j => spec (B.ev j), hb, ?_⟩
  intro j hj hlt
  exact signed_root hlt
    (k q hq _ _ (hb.cusp j) (hb.nz j) _ hj hlt (spec_sq _).symm)

theorem exceptional17_of_KS (s : P39.Selected39) (k : BareKS) : Exceptional17 :=
  exceptional17_of_gap s (gap_of_forms k)

/-- A parameter-free statement on real positive eigenvalues. These five
conditions on f are precisely the fields of IsMaassCuspForm, with the eigenvalue
written directly in the differential equation. No spectral coordinates occur. -/
def LaplacianKS : Prop :=
  ∀ q : ℕ, 1 ≤ q → ∀ (a : ℝ), 0 < a → ∀ (f : ℍ → ℂ), f ≠ 0 →
    ContDiffOn ℝ ∞ (f ∘ UpperHalfPlane.ofComplex) {z : ℂ | 0 < z.im} →
    (∀ γ ∈ CongruenceSubgroup.Gamma0 q, ∀ z : ℍ, f (γ • z) = f z) →
    (∀ z : ℂ, 0 < z.im → laplacian (f ∘ UpperHalfPlane.ofComplex) z =
      (a : ℂ) * (f ∘ UpperHalfPlane.ofComplex) z) →
    (∃ B : ℝ, ∀ z : ℍ, ‖f z‖ ≤ B) →
    (∀ (γ : SL(2, ℤ)) (y : ℝ) (hy : 0 < y),
      (∫ x : ℝ in (0 : ℝ)..(q : ℝ), f (γ • hpt x y hy)) = 0) →
    975/4096 ≤ a

/-- In the reverse direction the complementary interval needs only arithmetic.
The change to spec a preserves the eigen-equation, without any choice of basis. -/
theorem laplacian_iff_gap : LaplacianKS ↔ ExceptionalGap := by
  constructor
  · intro k q hq κ f hf hn a ha _ he
    apply k q hq a ha f hn hf.smooth hf.invariant _ hf.bounded hf.cuspidal
    intro z hz
    rw [he]
    exact hf.eigen z hz
  · intro k q hq a ha f hn sm inv eig bd cusp
    rcases lt_or_ge a (1/4) with h | h
    · have hf : IsMaassCuspForm q (spec a) f := by
        refine ⟨sm, inv, ?_, bd, cusp⟩
        intro z hz
        rw [spec_sq]
        exact eig z hz
      exact k q hq _ _ hf hn a ha h (spec_sq a).symm
    · exact le_trans (by norm_num) h

theorem exceptional17_of_laplacian (s : P39.Selected39) (k : LaplacianKS) :
    Exceptional17 :=
  exceptional17_of_gap s (laplacian_iff_gap.mp k)

/-- Independent check on strength. This direction is never used to construct
Exceptional17 in any of the forward implications. -/
theorem gap_of_exceptional17 (e : Exceptional17) : ExceptionalGap := by
  intro q hq κ f hf hn a ha hlt he
  obtain ⟨B, _, hb, _⟩ := e q hq
  obtain ⟨j, hj⟩ := in_book hb hf hn ha he
  have hbnd := parameterBound_of_topa15 e q hq B hb j (hj.symm ▸ hlt)
  rw [hj] at hbnd
  exact (ks_sqrt_iff a).mp hbnd

theorem exceptional17_iff_laplacian (s : P39.Selected39) : Exceptional17 ↔ LaplacianKS :=
  ⟨fun e => laplacian_iff_gap.mpr (gap_of_exceptional17 e), exceptional17_of_laplacian s⟩

/-- From the published sup over levels of the first spectral gap.
Nonemptiness and attainment of the infimum come from the selected sieve. -/
theorem gap_iff_p26 (s : P39.Selected39) :
    ExceptionalGap ↔ Review207.Scalar216.P26 firstValue := by
  have least (q : ℕ) (hq : 1 ≤ q) :
      IsLeast (Review207.Scalar216.CuspValues q) (firstValue q) := by
    obtain ⟨_, hb⟩ := basis_of_selected s q hq
    exact firstValue_least hb
  rw [Review207.Paper.p26_nn (first := firstValue) (fun q hq => (least q hq).1.1.le)]
  constructor
  · intro k q hq
    obtain ⟨ha, κ, f, hf, hn, he⟩ := (least q hq).1
    rcases lt_or_ge (firstValue q) (1/4) with h | h
    · exact k q hq κ f hf hn _ ha h he
    · exact le_trans (by norm_num) h
  · intro k q hq κ f hf hn a ha _ he
    exact (k q hq).trans ((least q hq).2 ⟨ha, κ, f, hf, hn, he⟩)

theorem exceptional17_of_p26 (s : P39.Selected39)
    (p : Review207.Scalar216.P26 firstValue) : Exceptional17 :=
  exceptional17_of_gap s ((gap_iff_p26 s).mpr p)

end GoldbachBelowTwo.Hydra051.Independent.B6
