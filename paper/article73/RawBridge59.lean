import InvModel59
import ExactAxis53
/-! From an identity solely in the absolutely convergent half-plane to the
    required estimate on genuine, unscaled horizontal integrals. No division
    by a radial function. The unfolding identity itself is not asserted. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2100000
noncomputable section
open scoped Classical Topology UpperHalfPlane Matrix
open MeasureTheory Filter GoldbachBelowTwo.V7Port.Spectral GoldbachBelowTwo.Zhu
open Review189 Review208 Review200.PrintedRaw DirichletCharacter
namespace GoldbachBelowTwo.Hydra051.RawBridge59
open Axis53 InvModel59

/-- This implication transports an *unscaled* coefficient from Re(s)>1.
The radial function only needs to be analytic on the local disks. -/
theorem continue_mode {m k : ℕ} (hm : 0 < m) (hk : 0 < k) {g a : ℂ → ℂ}
    (hg : MeromorphicOn g Set.univ) (ha : MeromorphicOn a Set.univ)
    (he : ∀ s : ℂ, 1 < s.re → g s = a s * W m k s) :
    ∀ᵐ t : ℝ, g (spectral t) = a (spectral t) * W m k (spectral t) := by
  filter_upwards [regular_ae hg, regular_ae ha] with t htg hta
  let U := Metric.ball (spectral t) 1
  let F := g - a * W m k
  have h0 : spectral t ∈ U := Metric.mem_ball_self one_pos
  have hw := disk hm hk t
  have hF : MeromorphicOn F U := by
    intro s hs
    exact (hg s (Set.mem_univ _)).sub ((ha s (Set.mem_univ _)).mul (hw s hs).meromorphicAt)
  let z := spectral t + (3:ℂ)/4
  have hz : z ∈ U := by
    change dist (spectral t + (3:ℂ)/4) (spectral t) < 1
    rw [dist_eq_norm, add_sub_cancel_left, norm_div]
    norm_num
  have hr : 1 < z.re := by norm_num [z, spectral]
  have htop : meromorphicOrderAt F z = ⊤ := by
    apply meromorphicOrderAt_eq_top_iff.mpr
    have hh : ∀ᶠ s : ℂ in 𝓝 z, 1 < s.re := (Complex.isOpen_re_gt 1).mem_nhds hr
    filter_upwards [hh.filter_mono nhdsWithin_le_nhds] with s hs
    exact sub_eq_zero.mpr (he s hs)
  have ht := hF.meromorphicOrderAt_eq_top_of_isPreconnected
    (convex_ball (spectral t) 1).isPreconnected hz h0 htop
  have hc : ContinuousAt F (spectral t) :=
    htg.continuousAt.sub (hta.continuousAt.mul (hw _ h0).continuousAt)
  have hv : Tendsto F (𝓝[≠] (spectral t)) (𝓝 0) :=
    tendsto_const_nhds.congr' ((meromorphicOrderAt_eq_top_iff.mp ht).mono fun _ h => h.symm)
  have hv' : F (spectral t) = 0 := tendsto_nhds_unique (hc.tendsto.mono_left nhdsWithin_le_nhds) hv
  exact sub_eq_zero.mp hv'

/-- The price only needs an aggregate domination; the arrays can have
    different indices. No condition at a zero of wk is used. -/
theorem aggregate {q m : ℕ} {C δ : ℝ} {α β : Type} [Fintype α] [Fintype β]
    {p : α → ℝ → ℂ} {v : β → ℝ → ℂ}
    (h : ∀ᵐ t : ℝ, (∑ i, ‖p i t‖^2) ≤ (∑ j, ‖v j t‖^2) * ‖wk t (4*Real.pi*m)‖^2)
    (hp : Scalar208.positiveBM C δ q (Scalar208.root q) m v) : Projected C δ q m p := by
  unfold Projected
  unfold Scalar208.positiveBM at hp
  filter_upwards [h,hp] with t ht hv
  rw [← Finset.mul_sum] at hv
  have hn : 0 ≤ (m:ℝ) / Real.cosh (Real.pi*t) := div_nonneg (Nat.cast_nonneg _) (Real.cosh_pos _).le
  refine (mul_le_mul_of_nonneg_left ht hn).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hv (sq_nonneg _)

/-- Remaining qualitative construction. No GRH, height-price constant,
    loss exponent, critical-line identity or cross-product is part of it. -/
def HalfData : Prop :=
  ∀ (q : ℕ) [NeZero q] (m : ℕ), 0 < m →
    ∃ (J : IndexB q ≃ Review205.Seeds q) (E : IndexB q → Review208.Series),
    ∀ i, ContinuesCosets (J i) (E i) ∧
      (∀ (k : ℕ) (t : ℝ), Continuous fun x : ℝ => E i ((1:SL2R) • horizontal k x) (spectral t)) ∧
      (∀ k : ℕ, 0 < k → MeromorphicOn (A (E i) m k) Set.univ) ∧
      (∀ k : ℕ, 0 < k → ∀ s : ℂ, 1 < s.re → A (E i) m k s = rho m i s * W m k s)

theorem raw_of_half (grh : ∀ (n : ℕ) [NeZero n] (χ : DirichletCharacter ℂ n) (z : ℂ),
      0 < z.re → z.re < 1 → LFunction χ z = 0 → z.re = 1 / 2)
    (data : HalfData) : Axis53.RawInput := by
  intro δ hδ
  obtain ⟨C,hC,hprice⟩ := InvBridge59.model grh hδ
  refine ⟨C,hC,?_⟩
  intro q hq m hm
  let : NeZero q := ⟨hq.ne'⟩
  obtain ⟨J,E,hE⟩ := data q m hm
  refine ⟨IndexB q, inferInstance, J, E, ?_, ?_⟩
  · intro i
    obtain ⟨hc,hx,ha,hf⟩ := hE i
    refine ⟨hc,hx,ha,?_⟩
    intro k hk s hs
    rw [hf k hk s hs, hf 1 one_pos s hs, mul_right_comm]
  · refine aggregate ?_ (hprice q (IndexB q) (Equiv.refl _) m hm)
    have mode (i : IndexB q) : ∀ᵐ t : ℝ, A (E i) m 1 (spectral t) =
        Review209.BM.raw (Equiv.refl (IndexB q)) m i t * wk t (4*Real.pi*m) := by
      obtain ⟨_,_,ha,hf⟩ := hE i
      filter_upwards [continue_mode hm one_pos (ha 1 one_pos) (rho_mer hm i) (hf 1 one_pos)] with t ht
      rw [ht, rho_eval hm, evalW, Nat.cast_one]
      have hw : wk t (4*Real.pi*m) = Wzero t 1 m := by simpa only [mul_one] using wk_eq t 1 m
      rw [hw]
    filter_upwards [ae_all_iff.mpr mode] with t ht
    simp only [ht,norm_mul,mul_pow,← Finset.sum_mul,le_refl]

#print axioms continue_mode
#print axioms aggregate
#print axioms raw_of_half
end GoldbachBelowTwo.Hydra051.RawBridge59
