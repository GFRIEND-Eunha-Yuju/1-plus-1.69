import PYRoot62
/-! Recover full-axis integrability in the PY62 representation, without a
measurable choice of frames or an independent convergence hypothesis on W. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 6500000
set_option maxRecDepth 150000
noncomputable section
open scoped Classical ContDiff ComplexConjugate
open MeasureTheory Filter Topology DirichletCharacter
open GoldbachBelowTwo.V7Port.Spectral GoldbachBelowTwo.Zhu
open Z216.Fold.Print.T17 BesselPort214.Ord.T17Paper
open Review189 Review208 Review200.PrintedRaw Review161
namespace GoldbachBelowTwo.Hydra051.Gauge62
open Transfer37 PairRead60

/-- At almost every nonzero parameter the frame cancels, leaving a finite
sum of integrable columns with the full-axis scalar `1 / (4 * π)`. -/
theorem integrable_of_rep
    (T24 : ∃ C G L H : ℝ,
      ∀ X Y : ℝ, 0 < X → 0 < Y → C*Y < X → ∀ g, Test24 X Y g →
      ∀ t : ℝ, 0 < t → Est24 G L H X Y t (tildeJ g t) ∧ Est24 G L H X Y t (checkK g t))
    (grh : ∀ (n : ℕ) [NeZero n] (χ : DirichletCharacter ℂ n) (z : ℂ),
      0 < z.re → z.re < 1 → LFunction χ z = 0 → z.re = 1 / 2)
    {q : ℕ} [NeZero q] {b : Bool} {h n : ℕ} {f W : ℝ → ℂ} {V : ℝ}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (hs : tsupport f ⊆ Set.Ioi 0)
    (hh : 0 < h) (hn : 0 < n)
    (rep : ∀ᵐ t : ℝ, ∃ U : Change q, Frame V U ∧ W t = term q b h n f V t U) :
    Integrable W := by
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have col := Column51.integrable_columns (page_of_whole T24)
    (Axis53.recover (Cut59.raw60 grh)) hq hh hn b hf hc hs
  let F := fun i : IndexB q => factor q b h n f (Projective59.seedEquiv q i)
  have hsum : Integrable (fun t : ℝ => ∑ i : IndexB q, F i t) :=
    integrable_finsetSum (f := F) Finset.univ (fun i _ => col (Projective59.seedEquiv q i))
  apply (hsum.const_mul (1 / (4 * (Real.pi : ℂ)))).congr
  filter_upwards [rep, Measure.ae_ne (volume : Measure ℝ) 0] with t ht ht0
  obtain ⟨U, hu, r⟩ := ht
  have eq : W t = (1 / (4 * (Real.pi : ℂ))) *
      (pairing (lo q h t) (hi q b n t) * Scalar208.kernel b f t) :=
    r.trans (scalar hu _ _ _)
  have ep : pairing (lo q h t) (hi q b n t) = ∑ i : IndexB q, mixed b h n i t := rfl
  rw [eq, ep, Finset.sum_mul]
  apply congrArg ((1 / (4 * (Real.pi : ℂ))) * ·)
  refine Finset.sum_congr rfl fun i _ => ?_
  change FoldPairs.entry q b h n (Projective59.seedEquiv q i) t * Scalar208.kernel b f t = _
  rw [PairRead60.entry b i hh hn ht0]

#print axioms integrable_of_rep
end GoldbachBelowTwo.Hydra051.Gauge62
