import FixedOrderS200
import Slice208
/-! Move the cross-product of two *actual* positive Fourier projections to the
critical line. The K-integral is needed only on a disk of radius one. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2500000
noncomputable section
open scoped Classical Topology UpperHalfPlane Matrix
open MeasureTheory Filter GoldbachBelowTwo.V7Port.Spectral GoldbachBelowTwo.Zhu
open Review208 Review200.PrintedRaw
namespace GoldbachBelowTwo.Hydra051.Axis53

def A (E : Series) (m k : ℕ) (s : ℂ) : ℂ :=
  ∫ x in (0:ℝ)..1, E ((1:SL2R) • horizontal k x) s * eAdd (-((m:ℤ):ℝ)*x)

def W (m k : ℕ) (s : ℂ) : ℂ :=
  2 * (Real.sqrt ((m:ℝ)*k) : ℂ) * besselK (s-1/2) (2*Real.pi*(m:ℝ)*k)

theorem evalW (m k : ℕ) (t : ℝ) : W m k (spectral t) = Wzero t k m := by
  unfold W spectral Wzero
  rw [add_sub_cancel_left, mul_comm (t:ℂ) Complex.I]

theorem one_ae {m : ℕ} (hm : 0 < m) : ∀ᵐ t : ℝ, W m 1 (spectral t) ≠ 0 := by
  simpa only [evalW, Nat.cast_one] using Fixed.W_one_ae hm

theorem disk {m k : ℕ} (hm : 0 < m) (hk : 0 < k) (t : ℝ) :
    AnalyticOnNhd ℂ (W m k) (Metric.ball (spectral t) 1) := by
  have hx : 6 ≤ 2*Real.pi*(m:ℝ)*k := by
    have h1 : (1:ℝ) ≤ m := by exact_mod_cast hm
    have h2 : (1:ℝ) ≤ k := by exact_mod_cast hk
    have h3 : 6 ≤ 2*Real.pi*(m:ℝ) := by nlinarith [Real.pi_gt_three]
    exact h3.trans (le_mul_of_one_le_right (by positivity) h2)
  intro s hs
  have h : |(s - 1/2).re| < 1 := by
    have he : (s-1/2).re = (s - spectral t).re := by simp [spectral]
    rw [he]
    exact (Complex.abs_re_le_norm _).trans_lt (by simpa only [Metric.mem_ball, dist_eq_norm] using hs)
  have hv : AnalyticAt ℂ (fun z : ℂ => z - 1/2) s := analyticAt_id.sub analyticAt_const
  exact analyticAt_const.mul ((Fixed.order_analytic hx (s - 1/2) h).comp
    (f:=fun z : ℂ => z - 1/2) hv)

/-- An identity only in Re s > 1, plus meromorphy of the two moments, suffices.
We do not assert any pointwise value at a pole or a removable singularity. -/
theorem cross {m k : ℕ} (hm : 0 < m) (hk : 0 < k) {E : Series}
    (ha : MeromorphicOn (A E m k) Set.univ) (hb : MeromorphicOn (A E m 1) Set.univ)
    (he : ∀ s : ℂ, 1 < s.re → A E m k s * W m 1 s = A E m 1 s * W m k s) :
    ∀ᵐ t : ℝ, A E m k (spectral t) * Wzero t (1:ℕ) m =
      A E m 1 (spectral t) * Wzero t k m := by
  filter_upwards [regular_ae ha, regular_ae hb] with t hta htb
  let U := Metric.ball (spectral t) 1
  let F := A E m k * W m 1 - A E m 1 * W m k
  have h0 : spectral t ∈ U := Metric.mem_ball_self one_pos
  have wa := disk hm hk t
  have wb := disk hm one_pos t
  have hF : MeromorphicOn F U := by
    intro s hs
    exact ((ha s (Set.mem_univ _)).mul (wb s hs).meromorphicAt).sub
      ((hb s (Set.mem_univ _)).mul (wa s hs).meromorphicAt)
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
    (hta.continuousAt.mul (wb _ h0).continuousAt).sub (htb.continuousAt.mul (wa _ h0).continuousAt)
  have hv : Tendsto F (𝓝[≠] (spectral t)) (𝓝 0) :=
    tendsto_const_nhds.congr' ((meromorphicOrderAt_eq_top_iff.mp ht).mono fun _ h => h.symm)
  have hv' : F (spectral t) = 0 := tendsto_nhds_unique (hc.tendsto.mono_left nhdsWithin_le_nhds) hv
  rw [← evalW, ← evalW]
  exact sub_eq_zero.mp hv'

#print axioms Fixed.W_one_ae
#print axioms one_ae
#print axioms disk
#print axioms cross
end GoldbachBelowTwo.Hydra051.Axis53
