import ScalarRoot63
/-! Signed translation of the continued Eisenstein row, keeping its source fixed. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
noncomputable section
open scoped Classical UpperHalfPlane Matrix
open GoldbachBelowTwo.V7Port.Spectral GoldbachBelowTwo.Zhu
open Review189 Review208 Review200.PrintedRaw Review161 Z216.Fold.Print.T17
namespace GoldbachBelowTwo.Hydra051.Fricke64
open Projective59 PairRead60

/-- The integer translation on the left of W acts trivially on the same source;
only the horizontal translation on the right contributes a signed phase. -/
theorem sshift {q : ℕ} [NeZero q] (i : IndexB q) (b : Bool)
    {n : ℕ} (hn : 0 < n) {t : ℝ} (ht : t ≠ 0) :
    slot i (sigmaOne q) (Review101.idx b n) t =
      eAdd ((Review101.idx b n : ℝ)/q) *
        slot i (fricke q (NeZero.pos q)) (Review101.idx b n) t := by
  have hγ : InGamma0 q (Review205.shift 1) := by
    refine ⟨!![1, 1; 0, 1], ?_, ?_⟩
    · intro j k; fin_cases j <;> fin_cases k <;> simp [Review205.shift, ent]
    · simp
  have hline (v : ℝ) (hv : 0 < v) :
      chartLine critical (chartMap (right_chart (NeZero.pos q)) (seed i)) 1 t v hv =
      chartLine critical (seed i) (fricke q (NeZero.pos q)) t v hv := by
    funext x
    rw [chartLine, one_smul, ← chart_at critical (seed i) t (right_chart (NeZero.pos q)) hv x,
      chartLine, ← line_shift, ← mul_smul, (charts (NeZero.pos q)).2.2.2, mul_smul]
    exact Review205.wave_invariant hγ critical (seed i) t _
  unfold slot
  rw [← Regular60.read i (sigmaOne q) ht (idx_ne b hn),
      ← Regular60.read i (fricke q (NeZero.pos q)) ht (idx_ne b hn),
      observe_right _ _ _ (NeZero.pos q)]
  unfold observe
  rw [hline]

#check @sshift
#print axioms sshift
end GoldbachBelowTwo.Hydra051.Fricke64
