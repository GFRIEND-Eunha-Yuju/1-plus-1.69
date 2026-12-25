import AxisTransfer53
import ProjectedS200
/-! Only a raw, undivided, height-one price. No regularity of the quotient is
assumed, and no Fourier expansion on the critical line is an input. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2700000
noncomputable section
open scoped Classical Topology UpperHalfPlane Matrix
open MeasureTheory Filter GoldbachBelowTwo.V7Port.Spectral GoldbachBelowTwo.Zhu
open Review208 Review200.PrintedRaw
namespace GoldbachBelowTwo.Hydra051.Axis53

def atOne (E : Series) (m : ℕ) (t : ℝ) : ℂ := A E m 1 (spectral t) / W m 1 (spectral t)

theorem extract {m : ℕ} (hm : 0 < m) {E : Series}
    (ha : ∀ k : ℕ, 0 < k → MeromorphicOn (A E m k) Set.univ)
    (he : ∀ k : ℕ, 0 < k → ∀ s : ℂ, 1 < s.re →
      A E m k s * W m 1 s = A E m 1 s * W m k s) :
    SignedFourierAt E 1 (m:ℤ) (atOne E m) := by
  intro k hk
  filter_upwards [one_ae hm, cross hm hk (ha k hk) (ha 1 one_pos) (he k hk)] with t hn h
  change A E m 1 (spectral t) / W m 1 (spectral t) * Wzero t k m = A E m k (spectral t)
  rw [div_mul_eq_mul_div, div_eq_iff hn, evalW]
  exact h.symm

theorem unscale {m q : ℕ} (hq : 0 < q) (hm : 0 < m) {C δ : ℝ}
    {α : Type} [Fintype α] (E : α → Series) :
    Projected C δ q m (fun i t => A (E i) m 1 (spectral t)) ↔
      BMDiagonal C δ q m (fun i => atOne (E i) m) := by
  apply projected_iff hq hm
  intro i
  filter_upwards [one_ae hm] with t ht
  have hw : wk t (4*Real.pi*m) = W m 1 (spectral t) := by
    rw [evalW, Nat.cast_one]
    simpa only [mul_one] using wk_eq t 1 m
  rw [hw]
  exact (div_mul_cancel₀ _ ht).symm

/-- The independent input is a price directly on horizontal integrals, plus
ordinary analytic facts about the same actual coset sums. -/
theorem supply {m q : ℕ} (hq : 0 < q) (hm : 0 < m) {C δ : ℝ}
    {α : Type} [Fintype α] (J : α ≃ Review205.Seeds q) (E : α → Series)
    (hE : ∀ i, ContinuesCosets (J i) (E i) ∧
      (∀ (k : ℕ) (t : ℝ), Continuous fun x : ℝ => E i ((1:SL2R) • horizontal k x) (spectral t)) ∧
      (∀ k : ℕ, 0 < k → MeromorphicOn (A (E i) m k) Set.univ) ∧
      (∀ k : ℕ, 0 < k → ∀ s : ℂ, 1 < s.re →
        A (E i) m k s * W m 1 s = A (E i) m 1 s * W m k s))
    (price : Projected C δ q m (fun i t => A (E i) m 1 (spectral t))) :
    BMAt C δ q m := by
  refine ⟨α, inferInstance, J, fun i => atOne (E i) m, ?_, (unscale hq hm E).mp price⟩
  intro i
  obtain ⟨hs, hc, ha, he⟩ := hE i
  exact ⟨E i, hs, measurable_lines hs 1 hc, extract hm ha he⟩

#print axioms extract
#print axioms unscale
#print axioms supply
end GoldbachBelowTwo.Hydra051.Axis53
