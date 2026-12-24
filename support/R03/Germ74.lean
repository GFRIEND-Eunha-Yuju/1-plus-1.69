import Frame74
import Height60
import SlotPhase64
/-! The positive infinity coefficients on a single open patch determine the continuous
pairing at both signs. No supplied second column, Fourier summability or chartwise
choice of a continuation. The mixed spectral equality is still a hypothesis. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 5400000
set_option maxRecDepth 150000
noncomputable section
open scoped Classical Topology UpperHalfPlane Matrix ComplexConjugate ContDiff
open MeasureTheory Filter GoldbachBelowTwo.V7Port.Spectral GoldbachBelowTwo.Zhu
open Review189 Review208 Review200.PrintedRaw Review161 Audit236
open Review207.Budget.Fold.Journal Review207.Budget.Fold.Journal.Book
open Z216.Fold.Print.T17
namespace GoldbachBelowTwo.Hydra051.Germ74
open Projective59 Axis53 Moments60 PairRead60
variable {q m n h : ℕ} [NeZero q] {t : ℝ}

/-- A local scalar continuation of the explicit positive-frequency series.
Only a nonempty patch in the half-plane of convergence is required. -/
def Value (i : IndexB q) (m : ℕ) (t : ℝ) (x : ℂ) : Prop :=
  ∃ g : ℂ → ℂ, MeromorphicOn g (Metric.ball (spectral t) 1) ∧
    AnalyticAt ℂ g (spectral t) ∧ g (spectral t) = x ∧
    ∃ z ∈ Metric.ball (spectral t) 1, 1 < z.re ∧
      g =ᶠ[𝓝 z] OrbitRead59.coefficient i m

theorem value_iff (i : IndexB q) (hm : 0 < m) (t : ℝ) (x : ℂ) :
    Value i m t x ↔ x = measuredW (Regular60.E i) 1 m t := by
  let k := testHeight t
  let U := Metric.ball (spectral t) 1
  have h0 : spectral t ∈ U := Metric.mem_ball_self one_pos
  have hk : 0 < k := testHeight_pos t
  have hw := disk hm hk t
  have hn : W m k (spectral t) ≠ 0 := by
    rw [evalW]
    simpa only [Int.natAbs_natCast] using (signed_W (Int.natCast_ne_zero.mpr hm.ne') t).1
  let B := A (Regular60.E i) m k
  have mb : MeromorphicOn B U := by
    unfold B Regular60.E
    rw [moment_div]
    exact MeromorphicOn.div (fun z _ => ((Height60.moment i m k).analyticAt z).meromorphicAt)
      (fun z _ => ((Packet60.entire_D q).analyticAt z).meromorphicAt)
  have ab : AnalyticAt ℂ B (spectral t) := by
    unfold B Regular60.E
    rw [moment_div]
    exact ((Height60.moment i m k).analyticAt _).div ((Packet60.entire_D q).analyticAt _)
      (Regular60.denominator q t)
  have hb : B (spectral t) = measuredW (Regular60.E i) 1 m t * W m k (spectral t) := by
    rw [evalW]; exact Height60.at_height i hm hk t
  constructor
  · rintro ⟨g,mg,ag,rfl,z,hz,hr,he⟩
    let F := g * W m k - B
    have mf : MeromorphicOn F U := fun s hs =>
      ((mg s hs).mul (hw s hs).meromorphicAt).sub (mb s hs)
    have hp : meromorphicOrderAt F z = ⊤ := by
      apply meromorphicOrderAt_eq_top_iff.mpr
      have hh : ∀ᶠ s : ℂ in 𝓝 z, 1 < s.re := (Complex.isOpen_re_gt 1).mem_nhds hr
      filter_upwards [hh.filter_mono nhdsWithin_le_nhds,he.filter_mono nhdsWithin_le_nhds] with s hs es
      exact sub_eq_zero.mpr ((congrArg (· * W m k s) es).trans (Height60.ordinary i hm hk hs).symm)
    have ho := mf.meromorphicOrderAt_eq_top_of_isPreconnected
      (convex_ball (spectral t) 1).isPreconnected hz h0 hp
    have hc : ContinuousAt F (spectral t) :=
      (ag.continuousAt.mul (hw _ h0).continuousAt).sub ab.continuousAt
    have hl : Tendsto F (𝓝[≠] (spectral t)) (𝓝 0) :=
      tendsto_const_nhds.congr' ((meromorphicOrderAt_eq_top_iff.mp ho).mono fun _ h => h.symm)
    have hf : F (spectral t) = 0 := tendsto_nhds_unique (hc.tendsto.mono_left nhdsWithin_le_nhds) hl
    exact mul_right_cancel₀ hn ((sub_eq_zero.mp hf).trans hb)
  · rintro rfl
    refine ⟨B / W m k, mb.div (fun z hz => (hw z hz).meromorphicAt), ab.div (hw _ h0) hn,
      (div_eq_iff hn).mpr hb, ?_⟩
    have ex : ∃ z ∈ U, 1 < z.re ∧ W m k z ≠ 0 := by
      by_contra! no
      let z := spectral t + (3:ℂ)/4
      have hz : z ∈ U := by
        change dist (spectral t + (3:ℂ)/4) (spectral t) < 1
        rw [dist_eq_norm, add_sub_cancel_left, norm_div]; norm_num
      have hr : 1 < z.re := by norm_num [z,spectral]
      have ez : W m k =ᶠ[𝓝 z] (fun _ => 0) := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hz, (Complex.isOpen_re_gt 1).mem_nhds hr]
          with s hs h using no s hs h
      have az : AnalyticOnNhd ℂ (fun _ : ℂ => (0:ℂ)) U := fun _ _ => analyticAt_const
      exact hn (hw.eqOn_of_preconnected_of_eventuallyEq az (convex_ball (spectral t) 1).isPreconnected hz ez h0)
    obtain ⟨z,hz,hr,hne⟩ := ex
    refine ⟨z,hz,hr,?_⟩
    filter_upwards [(hw z hz).continuousAt.eventually_ne hne, (Complex.isOpen_re_gt 1).mem_nhds hr]
      with s hs hs' using (div_eq_iff hs).mpr (Height60.ordinary i hm hk hs')

/-- The reflection in the negative case is part of the permutation, not a change of t. -/
def turn (q : ℕ) [NeZero q] (b : Bool) := Scalar208.turn (seedEquiv q) (NeZero.pos q) b

theorem right (i : IndexB q) (b : Bool) (hn : 0 < n) (ht : t ≠ 0) :
    slot i (fricke q (NeZero.pos q)) (Review101.idx b n) t = slot (turn q b i) 1 n t := by
  apply mul_left_cancel₀ (show eAdd ((Review101.idx b n : ℝ)/q) ≠ 0 from Complex.exp_ne_zero _)
  exact (Fricke64.sshift i b hn ht).symm.trans (PairRead60.phase (NeZero.pos q) b i hn ht)

abbrev Col (q : ℕ) := ℝ → IndexB q → ℂ

def band (b : Bool) (h n : ℕ) (f : ℝ → ℂ) (u v : Col q) (t : ℝ) :=
  (∑ i : IndexB q, conj (u t i) * v t (turn q b i) *
    ((Real.sqrt ((h:ℝ)*n):ℂ) / (Real.cosh (Real.pi*t):ℂ))) * Scalar208.kernel b f t

theorem density (b : Bool) (hh : 0 < h) (hn : 0 < n) (f : ℝ → ℂ) {u v : Col q}
    (hu : ∀ᵐ t : ℝ, ∀ i, Value i h t (u t i)) (hv : ∀ᵐ t : ℝ, ∀ i, Value i n t (v t i)) :
    Fricke64.we q b h n f =ᵐ[volume] band b h n f u v := by
  filter_upwards [hu,hv,Measure.ae_ne (volume : Measure ℝ) 0] with t a c ht
  unfold Fricke64.we band
  apply congrArg (· * Scalar208.kernel b f t)
  unfold Review208.pairing dotProduct
  refine Finset.sum_congr rfl ?_
  intro i _
  simp only [Pi.star_apply, Complex.star_def, Gauge62.lo]
  rw [right i b hn ht,(value_iff i hh t _).mp (a i),
    (value_iff (turn q b i) hn t _).mp (c _)]
  exact T17Bridge74.factor false h n t _ _

/-- KY mixed trace with only scalar germs at infinity, for the two requested
positive frequencies. No assertions about a Fourier series at all heights. -/
def Trace : Prop := ∀ (q : ℕ) [NeZero q], ∀ b : Bool, ∀ f : ℝ → ℂ, ContDiff ℝ ∞ f →
    HasCompactSupport f → tsupport f ⊆ Set.Ioi 0 → ∀ h n : ℕ, 0 < h → 0 < n →
    ∃ (F : Maa) (K G : HolData) (_base : (table F K).BasisAt q) (u v : Col q),
      Expansion F 1 ∧ Expansion F (fricke q (NeZero.pos q)) ∧ Petersson (areaAt q) q K ∧
      (∀ᵐ t : ℝ, ∀ i, Value i h t (u t i)) ∧ (∀ᵐ t : ℝ, ∀ i, Value i n t (v t i)) ∧
      (b = false → Frame74.Comparison q h G K) ∧
      kloostermanSide q (fricke q (NeZero.pos q)) 1 h (Review101.idx b n) f =
        (∑' i, Fricke64.wm q F b h n f i) + (1/(4*Real.pi):ℂ) * (∫ t, band b h n f u v t) +
        (if b then 0 else ∑' k : Weights b, Frame74.block G (fricke q (NeZero.pos q)) h n f k.val)

theorem ofJoint (tr : Frame74.Joint) : Trace := by
  intro q z b f hf hc hs h n hh hn
  obtain ⟨F,K,G,base,L,R,ei,ew,pe,rows,c,e⟩ := tr q b f hf hc hs h n hh hn
  let a : ℕ → Col q := fun m t i => measuredW (Regular60.E i) 1 m t
  have ha (m : ℕ) (hm : 0 < m) : ∀ᵐ t : ℝ, ∀ i, Value i m t (a m t i) :=
    Filter.Eventually.of_forall fun t i => (value_iff i hm t _).mpr rfl
  refine ⟨F,K,G,base,a h,a n,ei,ew,pe,ha h hh,ha n hn,c,?_⟩
  rw [← integral_congr_ae (density b hh hn f (ha h hh) (ha n hn)),
      integral_congr_ae (T17Bridge74.density_eq b hh hn f rows), e]

theorem toFormula (tr : Trace) : Fricke64.Formula := by
  intro q z b f hf hc hs h n hh hn
  obtain ⟨F,K,G,base,u,v,ei,ew,pe,hu,hv,c,e⟩ := tr q b f hf hc hs h n hh hn
  refine ⟨F,K,base,ei,ew,pe,?_⟩
  rw [integral_congr_ae (density b hh hn f hu hv), e, add_right_comm]
  apply congrArg (fun x : ℂ ↦ (∑' i, Fricke64.wm q F b h n f i) +
    (1/(4*Real.pi):ℂ) * (∫ t, band b h n f u v t) + x)
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact (tsum_congr (Frame74.mixed q F G K h n hh hn f pe (c rfl))).symm
  · simp

#print axioms value_iff
#print axioms right
#print axioms density
#print axioms ofJoint
#print axioms toFormula
end GoldbachBelowTwo.Hydra051.Germ74
