import EndExcess051
/-! Positive-axis tests need not even be measurable on the other half-axis.
We construct a globally smooth compact test before applying a printed estimate.
No values at nonpositive inputs, including 0, are ever read by the transforms. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4500000
noncomputable section
open scoped ContDiff
open Set Filter Topology MeasureTheory
open Z216.Fold.Print.T17 BesselPort214.Ord.T17Paper
namespace GoldbachBelowTwo.Hydra051.Transfer37
variable {f : ℝ → ℂ} {X Y : ℝ}

def zeroExtend (f : ℝ → ℂ) (x : ℝ) := if 0 < x then f x else 0

theorem agree : EqOn (zeroExtend f) f (Ioi 0) :=
  fun _ hx => ite_eq_left (mem_Ioi.mp hx)

theorem wholeTest (hx : 0 < X) (hf : Test X Y f) : Test24 X Y (zeroExtend f) := by
  have hs : Function.support (zeroExtend f) ⊆ Icc X (8*X) := by
    intro x h
    change zeroExtend f x ≠ 0 at h
    by_cases hp : 0 < x
    · exact by_contra fun hn => h ((agree hp).trans (hf.zero_off hp hn))
    · exact (h (ite_eq_right hp)).elim
  have sm : ContDiff ℝ ∞ (zeroExtend f) := by
    refine contDiff_iff_contDiffAt.mpr fun x => ?_
    by_cases hp : 0 < x
    · exact (hf.smooth.contDiffAt (Ioi_mem_nhds hp)).congr_of_eventuallyEq
        (eventually_of_mem (Ioi_mem_nhds hp) fun _ h => agree h)
    have hz : zeroExtend f =ᶠ[𝓝 x] (fun _ => (0:ℂ)) := by
      filter_upwards [Iio_mem_nhds ((not_lt.mp hp).trans_lt hx)] with y hy
      by_contra hn
      exact (not_lt_of_ge (hs hn).1) hy
    exact contDiffAt_const.congr_of_eventuallyEq hz
  refine ⟨sm,HasCompactSupport.of_support_subset_isCompact isCompact_Icc hs,
    closure_minimal hs isClosed_Icc,?_⟩
  intro n hn x hp
  have hd : ContDiffAt ℝ n (zeroExtend f) x := sm.contDiffAt.of_le (by simp)
  rw [← iteratedDerivWithin_eq_iteratedDeriv isOpen_Ioi.uniqueDiffOn hd (mem_Ioi.mpr hp),
    iteratedDerivWithin_congr agree (mem_Ioi.mpr hp)]
  exact hf.derivs n hn x hp

theorem transform_eq (f : ℝ → ℂ) (t : ℝ) :
    tildeJ (zeroExtend f) t = tildeJ f t ∧ checkK (zeroExtend f) t = checkK f t := by
  constructor <;> simp only [tildeJ,checkK] <;> congr 1 <;>
    apply setIntegral_congr_fun measurableSet_Ioi <;> intro x hx <;> simp only [agree (f := f) hx]

/-- What is used of T, Lemma 2.4, real parameters, lines two and three.
The argument is a numerical estimate, NOT an assertion of its formal proof. -/
theorem page_of_whole (T24 : ∃ C G L H : ℝ,
    ∀ X Y : ℝ, 0 < X → 0 < Y → C*Y < X → ∀ g, Test24 X Y g →
    ∀ t : ℝ, 0 < t → Est24 G L H X Y t (tildeJ g t) ∧ Est24 G L H X Y t (checkK g t)) :
    Page152 := by
  obtain ⟨C,G,L,H,h⟩ := T24
  refine ⟨C,G,L,H,?_⟩
  intro X Y hx hy hxy f hf
  have main (t : ℝ) (ht : 0 < t) := h X Y hx hy hxy _ (wholeTest hx hf) t ht
  simp only [(transform_eq f _).1, (transform_eq f _).2] at main
  exact ⟨fun t ht => (main t (by linarith)).1.1,fun t ht => (main t (by linarith)).2.1,
    fun t ht hfar => ⟨(main t ht).1.2 hfar,(main t ht).2.2 hfar⟩⟩

#print axioms wholeTest
#print axioms transform_eq
#print axioms page_of_whole
end GoldbachBelowTwo.Hydra051.Transfer37
