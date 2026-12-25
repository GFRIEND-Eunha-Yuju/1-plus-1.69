import EndJournal38
/-! Printed sieve inputs with local witnesses. No comparison between an arbitrary
Lean expansion and the printed spectral family is requested. In the exceptional
case even the height may depend on the vector, up to one fixed factor R. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 120000
noncomputable section
open scoped UpperHalfPlane MatrixGroups Classical ContDiff ComplexConjugate
open Finset Filter Topology MeasureTheory GoldbachBelowTwo.V7Port.Spectral
open Review207.Budget.Fold.Journal Review207.Budget.Fold.Journal.Book
open Z216.Fold.Print.T17 Z216.Fold.Modes.Edge051 Review200.PrintedRaw Geo208.BookSieve
open Audit236 Geo208.BookSieve.Grid212 BesselPort214.Ord.T17Paper
open Review207.Scalar216 (endpoint theta below_half)
open Audit255.Paper12 (lhs)
namespace GoldbachBelowTwo.Hydra051.Bridge39
open Paper39 WitnessMove Transfer37

/-- There is no test below T = 1 and no universal quantification over bases. -/
theorem regular_local
    (P9 : ∀ d : ℝ, 0 < d → ∃ C : ℝ, 0 < C ∧ ∀ q : ℕ, 1 ≤ q →
      ∀ σ : SL2R, σ = 1 ∨ σ = sigmaCusp q 1 →
      ∀ T : ℝ, 1 ≤ T → ∀ N : ℝ, 1/2 ≤ N → ∀ a : Vector12 N,
      ∃ (F : Maa) (K : HolData) (hb : (table F K).BasisAt q),
      Expansion F σ ∧ Petersson (areaAt q) q K ∧
      let D := table F K
      let R := C * (T^2 + (q:ℝ)⁻¹*N^(1+d)) * ‖a‖^2
      finiteForm (hc17 D T) (holWeight D) (holColumn F K σ) a ≤ R ∧
      finiteForm (mc17 hb.discrete T) (mW D) (fun i n => D.rho i σ n) a ≤ R) : Local39 := by
  intro d hd
  obtain ⟨C,hc,h⟩ := P9 d hd
  refine ⟨C,?_⟩
  intro z hz σ hs T ht M hm a
  obtain ⟨F,K,hb,he,hk,ho,ma⟩ := h z hz σ hs T ht M hm (restrict12 M a)
  have g : AtM (table F K) z σ := ⟨hb,fun i => he.read (hb.pos i) K⟩
  rw [restrictForm _ _ _ hm,restrict12_norm hm,l2sq,inv_mul_eq_div] at ma ho
  simp only [abs_of_pos hc]
  exact ⟨⟨_,g,ma⟩,⟨F,K,hk,ho⟩⟩

/-- Scaling uses only positivity of the eigenvalues. The exponent is bounded
row by row; `topTheta` and comparison of maximal exceptional parameters vanish. -/
theorem one_mass {q : ℕ} {N R X : ℝ} {D : Family} {r : ℕ → ℤ → ℂ}
    (hp : ∀ i, 0 < D.ev i) (hR : 1 ≤ R) (hX : endpoint q N ≤ R * X) (a : Vector12 N) :
    lhs D r (endpoint q N) a ≤ R * lhs D r X a := by
  have he : 0 < endpoint q N := one_pos.trans_le (le_max_left _ _)
  have hr : 0 < R := one_pos.trans_le hR
  have hx : 0 < X := pos_of_mul_pos_right (he.trans_le hX) hr.le
  unfold lhs
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  let t := 2 * Real.sqrt (1/4 - D.ev i)
  have ht : t ≤ 1 := by
    change 2 * theta (D.ev i) ≤ 1
    linarith [below_half (hp i)]
  have hrt : R^t ≤ R := by
    simpa using Real.rpow_le_rpow_of_exponent_le hR ht
  calc
    (endpoint q N)^t ≤ (R*X)^t := Real.rpow_le_rpow he.le hX (by unfold t; positivity)
    _ = R^t * X^t := Real.mul_rpow hr.le hx.le
    _ ≤ R * X^t := mul_le_mul_of_nonneg_right hrt (by positivity)

theorem exceptional_local
    (P12 : ∀ ε : ℝ, 0 < ε → ∃ C R : ℝ, 0 < C ∧ 1 ≤ R ∧
      ∀ q : ℕ, 1 ≤ q → ∀ N : ℝ, 1/2 ≤ N → ∀ a : Vector12 N,
        ∃ (X : ℝ) (D : Family) (r : ℕ → ℤ → ℂ), endpoint q N ≤ R * X ∧
          PeterssonONB q D ∧ SeriesDI q D r ∧
          lhs D r X a ≤ C * ((q:ℝ)*N)^ε * (1+N/q) * ‖a‖^2)
    (basis : ∀ q : ℕ, 1 ≤ q → ∃ B : Book, B.BasisAt q) : Cut34.OneCut := by
  intro e he
  obtain ⟨C,R,hc,hR,H⟩ := P12 e he
  have hr : 0 < R := one_pos.trans_le hR
  refine ⟨R*C, mul_pos hr hc, ?_⟩
  intro q hq N hn a
  obtain ⟨B,hb⟩ := basis q hq
  obtain ⟨X,D,r,hx,ho,hs,hh⟩ := H q hq N hn a
  refine ⟨B,hb,?_⟩
  rw [← Cut34.mass hq hb ho hs hn a]
  have hd := hb.canonical.onb_full ho
  exact (one_mass (r := r) hd.pos hR hx a).trans
    ((mul_le_mul_of_nonneg_left hh hr.le).trans_eq (by ring))

#print axioms regular_local
#print axioms one_mass
#print axioms exceptional_local
end GoldbachBelowTwo.Hydra051.Bridge39
