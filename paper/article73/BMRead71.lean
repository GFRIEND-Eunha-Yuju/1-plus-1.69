import Article70
/-! Convert an uncalibrated signed K expansion to the actual measured row.
Only the chosen test height is used for cancellation; the DC mode is not divided. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 5200000
set_option maxRecDepth 150000
noncomputable section
open scoped UpperHalfPlane MatrixGroups Classical ContDiff ComplexConjugate
open Filter Topology MeasureTheory GoldbachBelowTwo.V7Port.Spectral GoldbachBelowTwo.Zhu
open Review207.Budget.Fold.Journal Review189 Review208 Review200.PrintedRaw Review161 Audit236
namespace GoldbachBelowTwo.Hydra051.BMRead71
open Projective59 FoldPairs FoldPairs.RaySum FoldPairs.EKBlock MixedBlock60 PhaseRows61

/-- The input coefficients are arbitrary. Standard signed spectral parameter,
not a calibrated table, no readings, derivatives, growth or normalization. -/
def Published (E : Series) (u : ℝ) : Prop :=
  ∃ (a b : ℂ) (r : ℤ → ℂ), ∀ y : ℝ, ∀ hy : 0 < y,
    Symmetric (fun x => E (Review200.PrintedRaw.line y hy x) (spectral u))
      (dc (1/2 + Complex.I*u) (1/2 - Complex.I*u) a b y)
      (Review200.PrintedRaw.term (fun d _ => r d) u y)

theorem read {E : Series} {u : ℝ} {r : ℤ → ℂ}
    (h : AtT E (fun d _ => r d) u) {d : ℤ} (hd : d ≠ 0) :
    r d = measuredW E 1 d u := by
  apply measuredW_unique hd
  have hh := (h.read (testHeight u) (testHeight_pos u) d hd).2
  simpa only [signedIntegral,one_smul,intervalIntegral.integral_of_le zero_le_one,Review208.moment]
    using hh.symm

theorem align {E : Series} {u : ℝ} {r : ℤ → ℂ}
    (h : AtT E (fun d _ => r d) u) (y : ℝ) :
    Review200.PrintedRaw.term (fun d _ => r d) u y =
    mode150 (1/4+u^2) (measuredW E 1 · u) y := by
  funext d
  by_cases hd : d = 0
  · simp [hd,Review200.PrintedRaw.term,mode150]
  have hsp : spec (1/4+u^2) = (↑|u| : ℂ) := by
    rw [Spatial70.principal (by linarith [sq_nonneg u]),add_sub_cancel_left,Real.sqrt_sq_eq_abs]
  rw [Review200.PrintedRaw.term,mode150,ite_eq_right hd,ite_eq_right hd,read h hd,hsp]
  change _ * wk u _ = _ * wk |u| _
  rcases le_total 0 u with hp|hn
  · rw [abs_of_nonneg hp]
  · simp only [abs_of_nonpos hn,wk,Complex.ofReal_neg,mul_neg,besselK,neg_mul,Complex.cosh_neg]

theorem restore {E : Series} {u : ℝ} (h : Published E u) :
    ∃ a b : ℂ, Sym150 (1/4+u^2) (measuredW E 1 · u)
      (fun z => E z (spectral u) - dc (rayAlpha (1/4+u^2)) (rayBeta (1/4+u^2)) a b z.im) := by
  obtain ⟨p,s,r,hs⟩ := h
  have hm : AtT E (fun d _ => r d) u := fun y hy => ⟨_,hs y hy⟩
  have hsp : spec (1/4+u^2) = (↑|u| : ℂ) := by
    rw [Spatial70.principal (by linarith [sq_nonneg u]),add_sub_cancel_left,Real.sqrt_sq_eq_abs]
  have aux : ∃ a b : ℂ, ∀ y : ℝ,
      dc (rayAlpha (1/4+u^2)) (rayBeta (1/4+u^2)) a b y =
      dc (1/2 + Complex.I*u) (1/2 - Complex.I*u) p s y := by
    rcases le_total 0 u with hp|hn
    · exact ⟨p,s,fun y => by rw [rayAlpha, rayBeta, hsp, abs_of_nonneg hp]⟩
    · refine ⟨s,p,fun y => ?_⟩
      simp only [rayAlpha,rayBeta,hsp,abs_of_nonpos hn,Complex.ofReal_neg,mul_neg,
        sub_neg_eq_add,← sub_eq_add_neg,dc]
      exact add_comm _ _
  obtain ⟨a,b,hab⟩ := aux
  refine ⟨a,b,fun y hy x => ?_⟩
  have hi : (Review200.PrintedRaw.line y hy x).im = y := by
    change ((x:ℂ) + (y:ℂ)*Complex.I).im = y
    simp
  dsimp only
  rw [hi, hab, ← align hm y]
  simpa only [poly, zero_add,add_sub_cancel_left] using
    (hs y hy x).sub_const (dc (1/2 + Complex.I*u) (1/2 - Complex.I*u) p s y)

theorem both {q : ℕ} [NeZero q] {t : ℝ} (i : IndexB q × Bool)
    (h : Published (Regular60.E (turnI q i.1)) (branch i t)) :
    Cut59.StandardExpansion70 q t i := by
  have hb : (branch i t)^2 = t^2 := by unfold branch; split <;> simp
  have a := restore h
  rw [hb] at a
  exact a

#print axioms read
#print axioms align
#print axioms restore
#print axioms both
end GoldbachBelowTwo.Hydra051.BMRead71
