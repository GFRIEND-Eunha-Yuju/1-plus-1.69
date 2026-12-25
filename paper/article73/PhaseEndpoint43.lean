import PhaseAtom42

/-! Transfer of an unphased infinity-cusp endpoint estimate. The source is the
positive-frequency `Paper12.lhs` on a fixed table, not a new `SeriesDI` assertion
at infinity. The numerical estimate itself is not deduced from the chart. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 300000
set_option maxRecDepth 6000
noncomputable section
open scoped UpperHalfPlane MatrixGroups Classical
open GoldbachBelowTwo.V7Port.Spectral
open Review207.Budget.Fold.Journal Review207.Budget.Fold.Journal.Book
open Review207.Scalar216 (endpoint rate14)
open Audit236 Geo208.BookSieve.Grid212
open Audit255.Paper12 (lhs)
namespace GoldbachBelowTwo.Hydra051.PhaseEndpoint43
open Joint41 Bridge40

variable {q : ℕ} {F : Maa} {K : HolData} {N R : ℝ}

/-- Unphased DI-normalized coefficients at infinity, with the original multiplicities. -/
abbrev energy (base : (table F K).BasisAt q) (a : Vector12 N) : ℝ :=
  lhs ((table F K).fullList base.discrete) (fun i ↦ (table F K).rho i 1) (endpoint q N) a

theorem energy_eq (base : (table F K).BasisAt q) (a : Vector12 N) :
    energy base a = ∑ i ∈ ((table F K).fullList base.discrete).E,
      (endpoint q N)^(2 * Real.sqrt (1/4 - (table F K).ev i)) *
      ‖∑ n : ↥(band12 N), a n * (table F K).rho i 1 n.val‖^2 := rfl

def phase (q n : ℕ) : ℂ := eAdd ((n : ℝ) / q)

theorem phase_norm (q : ℕ) (a : Vector12 N) : ‖phase12 (phase q) a‖ = ‖a‖ :=
  Bridge40.phase12_norm (u := phase q) (fun _ _ ↦ e_unit _) a

/-- One right book for all widths, all scalar budgets and all test vectors.
The reverse implication uses surjectivity of the same diagonal isometry. -/
theorem right_iff (chart : Chart q F K) (base : (table F K).BasisAt q) :
    ∃ (B : Book) (hb : B.BasisAt q), AtM B q (sigmaCusp q 1) ∧ B.ev = (table F K).ev ∧
      ∀ N : ℝ, 1/2 ≤ N → ∀ R : ℝ,
        (∀ b : Vector12 N, energy base b ≤ R * ‖b‖^2) ↔
        (∀ a : Vector12 N, Cut34.one q B hb a ≤ R * ‖a‖^2) := by
  obtain ⟨B, hb, g, he, h⟩ := PhaseAtom42.one_all chart base
  refine ⟨B, hb, g, he, ?_⟩
  intro M hn C
  have eq (a : Vector12 M) : Cut34.one q B hb a = energy base (phase12 (phase q) a) := by
    simpa only [energy_eq, phase12_apply, phase] using h M hn a
  constructor
  · intro H a
    rw [eq a]
    simpa only [phase_norm] using H (phase12 (phase q) a)
  · intro H b
    have hu : ∀ n ∈ band12 M, ‖phase q n‖ = 1 := fun _ _ ↦ e_unit _
    obtain ⟨a, ha⟩ := (phase12Equiv hu).surjective b
    change phase12 (phase q) a = b at ha
    rw [← ha, phase_norm, ← eq a]
    exact H a

/-- Local call site: the scalar `R` may be supplied by a separate scale argument. -/
theorem right_at (chart : Chart q F K) (base : (table F K).BasisAt q) (hn : 1/2 ≤ N)
    (price : ∀ b : Vector12 N, energy base b ≤ R * ‖b‖^2) :
    ∃ (B : Book) (hb : B.BasisAt q), ∀ a : Vector12 N, Cut34.one q B hb a ≤ R * ‖a‖^2 := by
  obtain ⟨B, hb, _, _, h⟩ := right_iff chart base
  exact ⟨B, hb, (h N hn R).mp price⟩

/-- Uniform transfer with the same budget function and one right table before `N`. -/
theorem right_all (chart : Chart q F K) (base : (table F K).BasisAt q) {budget : ℝ → ℝ}
    (price : ∀ N : ℝ, 1/2 ≤ N → ∀ b : Vector12 N, energy base b ≤ budget N * ‖b‖^2) :
    ∃ (B : Book) (hb : B.BasisAt q), ∀ N : ℝ, 1/2 ≤ N → ∀ a : Vector12 N,
      Cut34.one q B hb a ≤ budget N * ‖a‖^2 := by
  obtain ⟨B, hb, _, _, h⟩ := right_iff chart base
  exact ⟨B, hb, fun M hn ↦ (h M hn (budget M)).mp (price M hn)⟩

/-- A uniform numerical input at infinity, quantified before the band and vector.
`Expansion F 1` certifies the source table; only the right expansion is used for transfer. -/
def InfinityEndpoint : Prop := ∀ ε : ℝ, 0 < ε → ∃ J : ℝ, 0 < J ∧
  ∀ q : ℕ, 1 ≤ q → ∃ (F : Maa) (K : HolData) (base : (table F K).BasisAt q),
    Expansion F 1 ∧ Chart q F K ∧
    ∀ N : ℝ, 1/2 ≤ N → ∀ b : Vector12 N, energy base b ≤ rate14 J ε q N * ‖b‖^2

/-- The endpoint constant `J` is unchanged. -/
theorem oneCut_of_infinity (source : InfinityEndpoint) : Cut34.OneCut := by
  intro ε hε
  obtain ⟨J, hJ, levels⟩ := source ε hε
  refine ⟨J, hJ, ?_⟩
  intro z hz
  obtain ⟨A, H, base, _, chart, price⟩ := levels z hz
  obtain ⟨B, hb, h⟩ := right_all chart base (budget := rate14 J ε z) price
  intro M hn a
  exact ⟨B, hb, h M hn a⟩

#print axioms right_iff
#print axioms right_at
#print axioms right_all
#print axioms oneCut_of_infinity
end GoldbachBelowTwo.Hydra051.PhaseEndpoint43
