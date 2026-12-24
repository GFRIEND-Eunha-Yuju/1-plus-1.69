import Same9
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 125000
noncomputable section
open scoped Classical ComplexConjugate ContDiff UpperHalfPlane MatrixGroups
open MeasureTheory Filter Topology Set
open GoldbachBelowTwo.V7Port.Spectral Review207.Budget.Fold.Journal
open Review207.Budget.Fold.Journal.Book Audit236 Z216.Fold.Print.T17
namespace GoldbachBelowTwo.Hydra051.Independent
open FoldPairs FoldPairs.EKBlock Review208 Review189 Review161
open Z216.Fold.Print (holo)
open Z216.Fold.Modes.Edge051 Review200.PrintedRaw Geo208.BookSieve
open GoldbachBelowTwo.Zhu
open GoldbachBelowTwo.Hydra051.Cut59 Shift56 Column51 Single49 Axis53 PairRead60 Gauge62 RealCut68
open FoldPairs.ReadLine FoldPairs.RaySum EKUnique

open Projective59 SeriesBridge LongBar66 T17Bridge74

open GoldbachBelowTwo.Hydra051
namespace R10
open R9
open R7 R7.Published
open R6 R6.Sources R6.Page Article4 Article5 FullTest

namespace G11

variable {a : ℝ} {F : ℂ → ℂ} {q : ℕ} {f : ℍ → ℂ}

private theorem second_nonpos {g : ℝ → ℝ} {x : ℝ} (hc : ContinuousAt g x)
    (hm : IsLocalMax g x) : deriv (deriv g) x ≤ 0 := by
  by_contra! hp
  have hn := isLocalMin_of_deriv_deriv_pos hp hm.deriv_eq_zero hc
  have e : g =ᶠ[𝓝 x] fun _ ↦ g x := by
    filter_upwards [hm, hn] with t ht hu
    exact le_antisymm ht hu
  have hz := e.deriv.deriv_eq
  simp at hz
  exact hp.ne' hz

def barrier (c d t : ℝ) : ℝ := c * t ^ 2 - d * t

private theorem test_line (L : ℂ →L[ℝ] ℝ) {u : ℝ → ℂ} {t c d : ℝ}
    (hu : ContDiffAt ℝ 2 u t)
    (hm : IsLocalMax (fun s ↦ L (u s) + barrier c d s) t) :
    L (deriv (deriv u) t) + 2 * c ≤ 0 := by
  have h (s : ℝ) : HasDerivAt (barrier c d) (2*c*s - d) s := by
    convert (((hasDerivAt_id' s).pow 2).const_mul c).sub
      ((hasDerivAt_id' s).const_mul d) using 1
    · rfl
    ring
  have hd (s : ℝ) (hs : ContDiffAt ℝ 2 u s) :
      HasDerivAt (fun w ↦ L (u w) + barrier c d w) (L (deriv u s) + (2*c*s - d)) s :=
    (L.hasFDerivAt.comp_hasDerivAt s
      (hs.differentiableAt (by norm_num)).hasDerivAt).add (h s)
  have e : deriv (fun w ↦ L (u w) + barrier c d w) =ᶠ[𝓝 t]
      fun s ↦ L (deriv u s) + (2*c*s - d) := by
    filter_upwards [hu.eventually (by simp)] with s hs
    exact (hd s hs).deriv
  have hu' : ContDiffAt ℝ 1 (deriv u) t := hu.derivWithin (by norm_num)
  have H := second_nonpos (hd t hu).continuousAt hm
  have hh := (L.hasFDerivAt.comp_hasDerivAt t
    hu'.differentiableAt_one.hasDerivAt).add
      (((hasDerivAt_id' t).const_mul (2*c)).sub_const d)
  rw [e.deriv_eq] at H
  change deriv (L ∘ deriv u + fun x ↦ 2 * c * x - d) t ≤ 0 at H
  rw [hh.deriv, mul_one] at H
  exact H

/-- A height perturbation contributes exactly twice its quadratic coefficient. -/
theorem lap_test (L : ℂ →L[ℝ] ℝ) (h : SmoothEigen a F) {x y c d : ℝ}
    (hy : 0 < y) (hx : ∀ t, L (F (D18.xy t y)) ≤ L (F (D18.xy x y)))
    (hv : IsLocalMax (fun t ↦ L (F (D18.xy x t)) + barrier c d t) y) :
    y^2 * (2*c) ≤ a * L (F (D18.xy x y)) := by
  have hz : D18.xy x y ∈ D18.U := by simpa [D18.U,D18.xy] using hy
  have hs : ContDiffAt ℝ 2 F (D18.xy x y) :=
    (h.sm.contDiffAt (D18.openU.mem_nhds hz)).of_le (by simp)
  have horizontal := test_line L (u := fun t ↦ F (D18.xy t y)) (t := x) (c := 0) (d := 0)
    (hs.comp x (f := fun t ↦ D18.xy t y) (by
      exact Complex.ofRealCLM.contDiff.contDiffAt.add contDiffAt_const))
    (Eventually.of_forall fun t ↦ add_le_add (hx t) (by simp [barrier]))
  have vertical := test_line L (u := fun t ↦ F (D18.xy x t))
    (hs.comp y (f := D18.xy x) (by
      exact contDiffAt_const.add (Complex.ofRealCLM.contDiff.contDiffAt.mul contDiffAt_const))) hv
  have e := (D18.eigen_xy h.sm a).mp h.eig x y hy
  unfold D18.coord at e
  rw [← Complex.ofReal_pow, ← Complex.ofReal_neg, ← Complex.real_smul,
    ← Complex.real_smul] at e
  have k := congrArg L e
  rw [map_smul, map_smul, map_add, smul_eq_mul, smul_eq_mul] at k
  rw [← k]
  nlinarith only [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg y) (add_nonpos horizontal vertical)]

def tile (f : ℍ → ℂ) (g : SL(2, ℤ)) (z : ℂ) :=
  f (g • UpperHalfPlane.ofComplex z)

theorem tile_eigen (h : Spatial.Eigen q a f) (g : SL(2, ℤ)) :
    SmoothEigen a (tile f g) := by
  have e : tile f g = fun z : ℂ ↦ (f ∘ UpperHalfPlane.ofComplex)
      ↑((g : SL2R) • UpperHalfPlane.ofComplex z) := by
    funext z
    rw [Function.comp_apply, UpperHalfPlane.ofComplex_apply, StripMatrix57.cast_smul]
    rfl
  rw [e]
  exact F09.move h.eig (g : SL2R)

private theorem reduce_x (hq : 1 ≤ q) (h : Invar q f) (g : SL(2, ℤ))
    (x y : ℝ) (hy : 0 < y) :
    ∃ r : ↥(repsAt q), ∃ t ∈ Icc (0:ℝ) 1,
      tile f g (D18.xy x y) = tile f r.val (D18.xy t y) := by
  let n := ⌊x⌋
  obtain ⟨r, hr, _⟩ := repsAt_ok hq (g * ModularGroup.T ^ n)
  refine ⟨r, x - n, ⟨sub_nonneg.mpr (Int.floor_le x), ?_⟩, ?_⟩
  · linarith [show x < (n:ℝ) + 1 from Int.lt_floor_add_one x]
  let z := UpperHalfPlane.ofComplex (D18.xy (x - n) y)
  have he : ModularGroup.T ^ n • z = UpperHalfPlane.ofComplex (D18.xy x y) := by
    apply UpperHalfPlane.ext
    rw [ModularGroup.coe_T_zpow_smul_eq]
    unfold z
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos (by simp [D18.xy,hy]),
      UpperHalfPlane.ofComplex_apply_of_im_pos (by simp [D18.xy,hy])]
    simp only [D18.xy, Complex.ofReal_sub, Complex.ofReal_intCast]
    ring
  have k := h _ hr (r.val • z)
  rw [mul_smul, inv_smul_smul, mul_smul, he] at k
  exact k

/-- On any closed strip, integer translations permute the finite set of sheets. -/
theorem strip_max (hq : 1 ≤ q) (h : Spatial.Eigen q a f) (L : ℂ →L[ℝ] ℝ)
    (c d T : ℝ) (hT : 1/2 ≤ T) :
    ∃ g : SL(2, ℤ), ∃ x y : ℝ, y ∈ Icc (1/2) T ∧
      ∀ r : SL(2, ℤ), ∀ s t : ℝ, t ∈ Icc (1/2) T →
        L (tile f r (D18.xy s t)) + barrier c d t ≤
        L (tile f g (D18.xy x y)) + barrier c d y := by
  let K := Icc (0:ℝ) 1 ×ˢ Icc (1/2:ℝ) T
  have hk : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hn : K.Nonempty := ⟨(0,1/2),⟨le_rfl,zero_le_one⟩,le_rfl,hT⟩
  let U (r : ↥(repsAt q)) (p : ℝ × ℝ) :=
    L (tile f r.val (D18.xy p.1 p.2)) + barrier c d p.2
  have hm (r : ↥(repsAt q)) : ∃ p ∈ K, IsMaxOn (U r) K p := by
    apply hk.exists_isMaxOn hn
    have hc := ((D18.smooth_xy _).mp (tile_eigen h r.val).sm).continuousOn
    exact (L.continuous.comp_continuousOn (hc.mono
      (show K ⊆ D18.V from fun p hp ↦ lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2)
        hp.2.1))).add (by unfold barrier; fun_prop)
  choose p hp hm' using hm
  obtain ⟨r₀, _, _⟩ := repsAt_ok hq 1
  obtain ⟨r, _, hr⟩ := Finset.univ.exists_max_image (fun r ↦ U r (p r))
    ⟨r₀, Finset.mem_univ _⟩
  refine ⟨r.val, (p r).1, (p r).2, (hp r).2, ?_⟩
  intro g s t ht
  obtain ⟨r',u,hu,e⟩ := reduce_x hq h.inv g s t
    (lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) ht.1)
  rw [e]
  exact (show U r' (u,t) ≤ U r' (p r') from hm' r' ⟨hu,ht⟩).trans (hr r' (Finset.mem_univ _))

private theorem choose_barrier {m u v B : ℝ} (hv : 0 < v) (hu : m < u) :
    ∃ c d T : ℝ, 0 < c ∧ v < T ∧ (∀ t ∈ Icc (0:ℝ) T, barrier c d t ≤ 0) ∧
      B + barrier c d T < m ∧ m < u + barrier c d v := by
  let d := (u-m)/(2*v)
  have hd : 0 < d := div_pos (sub_pos.mpr hu) (by positivity)
  have he : d*(2*v) = u-m := div_mul_cancel₀ _ (by positivity)
  obtain ⟨T,hT⟩ := exists_gt (max v (2*(B-m)/d))
  obtain ⟨hvT,hB⟩ := max_lt_iff.mp hT
  have ht := hv.trans hvT
  let c := d/(2*T)
  have hc : 0 < c := by unfold c; positivity
  have hf : c*(2*T) = d := div_mul_cancel₀ _ (by positivity)
  refine ⟨c,d,T,hc,hvT,?_,?_,?_⟩
  · rintro t ⟨ht0,htT⟩
    unfold barrier
    have hct : c*t ≤ d := by nlinarith [mul_le_mul_of_nonneg_left htT hc.le]
    nlinarith only [mul_le_mul_of_nonneg_right hct ht0]
  · unfold barrier
    nlinarith only [(div_lt_iff₀ hd).mp hB, congrArg (fun w ↦ w * T) hf]
  · unfold barrier
    nlinarith only [he,hu,mul_nonneg hc.le (sq_nonneg v)]

/-- Under the contradiction hypothesis the positive maximum is attained at finite height. -/
theorem attain (hq : 1 ≤ q) (h : Spatial.Eigen q a f) (L : ℂ →L[ℝ] ℝ)
    (ha : a ≤ 0) {w : ℍ} (hw : 0 < L (f w)) :
    ∃ z : ℍ, ∀ t : ℍ, L (f t) ≤ L (f z) := by
  obtain ⟨g,x,y,hy,hm⟩ := strip_max hq h L 0 0 (1/2) le_rfl
  let z := g • UpperHalfPlane.ofComplex (D18.xy x y)
  let m := max 0 (L (f z))
  have h0 : 0 ≤ m := le_max_left _ _
  have base (r : SL(2, ℤ)) (s : ℝ) : L (tile f r (D18.xy s (1/2))) ≤ m := by
    apply le_trans _ (le_max_right _ _)
    simpa [barrier, z, tile] using hm r s (1/2) ⟨le_rfl,le_rfl⟩
  obtain ⟨B,hB⟩ := h.bound
  have bound (t : ℍ) : L (f t) ≤ ‖L‖ * B :=
    (le_abs_self _).trans ((L.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (hB t) (norm_nonneg _)))
  have all (t : ℍ) : L (f t) ≤ m := by
    by_contra! hup
    obtain ⟨r,p,hp,ep⟩ := C14.value_on_tile (repsAt_ok hq) h.inv t
    have hp0 := p.im_pos
    have hmin : 1/2 ≤ p.im := by
      nlinarith [ModularGroup.three_le_four_mul_im_sq_of_mem_fd hp]
    obtain ⟨c,d,T,hc,hT,hn,htop,hgap⟩ :=
      choose_barrier (B := ‖L‖ * B) hp0 hup
    obtain ⟨b,u,v,hv,H⟩ := strip_max hq h L c d T (hmin.trans hT.le)
    have ep' : tile f r.val (D18.xy p.re p.im) = f t := by
      unfold tile
      rw [show D18.xy p.re p.im = (p:ℂ) from Complex.re_add_im _,
        UpperHalfPlane.ofComplex_apply, ep]
    have big := H r.val p.re p.im ⟨hmin,hT.le⟩
    rw [ep'] at big
    have hmax := hgap.trans_le big
    have hv0 : 0 < v := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) hv.1
    have val : m < L (tile f b (D18.xy u v)) :=
      hmax.trans_le (add_le_of_nonpos_right (hn v ⟨hv0.le,hv.2⟩))
    have lo : 1/2 < v := hv.1.lt_of_ne (by
      intro e
      rw [← e] at val
      exact (base b u).not_gt val)
    have hi : v < T := hv.2.lt_of_ne (by
      intro e
      rw [e] at hmax
      exact htop.not_ge (hmax.le.trans (add_le_add_left (bound _) _)))
    have hj := lap_test L (tile_eigen h b) (x := u) (c := c) (d := d) hv0
      (fun s ↦ le_of_add_le_add_right (H b s v hv)) (by
        filter_upwards [Icc_mem_nhds lo hi] with t ht
        exact H b u t ht)
    exact (not_lt_of_ge (hj.trans (mul_nonpos_of_nonpos_of_nonneg ha
      (h0.trans val.le)))) (by positivity)
  refine ⟨z, fun t ↦ (all t).trans ?_⟩
  exact max_le (le_of_not_gt fun e ↦ (hw.trans_le (all w)).not_ge
    (max_le le_rfl e.le)) le_rfl

private theorem positive_part (hf : f ≠ 0) :
    ∃ (L : ℂ →L[ℝ] ℝ) (w : ℍ), 0 < L (f w) := by
  obtain ⟨w,hw⟩ := Function.ne_iff.mp hf
  change f w ≠ 0 at hw
  refine ⟨Complex.reCLM.comp (ContinuousLinearMap.mul ℝ ℂ (f w)⁻¹), w, ?_⟩
  change 0 < ((f w)⁻¹ * f w).re
  simp [hw]

theorem nonneg (hq : 1 ≤ q) (h : Spatial.Eigen q a f) (hf : f ≠ 0) : 0 ≤ a := by
  by_contra! ha
  obtain ⟨L,w,hw⟩ := positive_part hf
  obtain ⟨z,hz⟩ := attain hq h L ha.le hw
  have ez : (f ∘ UpperHalfPlane.ofComplex) (D18.xy z.re z.im) = f z := by
    rw [show D18.xy z.re z.im = (z:ℂ) from Complex.re_add_im _, Function.comp_apply,
      UpperHalfPlane.ofComplex_apply]
  have hj := lap_test L h.eig (x := z.re) (c := 0) (d := 0) z.im_pos
    (fun s ↦ by rw [ez]; exact hz _) (by
      refine Eventually.of_forall fun t ↦ ?_
      change L ((f ∘ UpperHalfPlane.ofComplex) _) + barrier 0 0 t ≤
        L ((f ∘ UpperHalfPlane.ofComplex) (D18.xy z.re z.im)) + barrier 0 0 z.im
      rw [ez]
      exact add_le_add (hz _) (by simp [barrier]))
  rw [ez,mul_zero,mul_zero] at hj
  exact (mul_neg_of_neg_of_pos ha (hw.trans_le (hz w))).not_ge hj

private theorem harmonic (h : SmoothEigen 0 F) :
    InnerProductSpace.HarmonicOnNhd F D18.U := by
  intro z hz
  refine ⟨(h.sm.contDiffAt (D18.openU.mem_nhds hz)).of_le (by simp), ?_⟩
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]
  filter_upwards [D18.openU.mem_nhds hz] with t ht
  have ht' : 0 < t.im := ht
  have e := h.eig t ht'
  rw [Complex.ofReal_zero,zero_mul] at e
  have hn : (t.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht'.ne'
  exact (mul_eq_zero.mp e).resolve_left (neg_ne_zero.mpr (pow_ne_zero 2 hn))

/-- Local holomorphic lifting, then real analytic continuation on the upper half-plane. -/
private theorem harmonic_max {u : ℂ → ℝ} (h : InnerProductSpace.HarmonicOnNhd u D18.U)
    {z : ℂ} (hz : z ∈ D18.U) (hm : ∀ t ∈ D18.U, u t ≤ u z) :
    ∀ t ∈ D18.U, u t = u z := by
  obtain ⟨r,hr,hs⟩ := Metric.isOpen_iff.mp D18.openU z hz
  have hb : InnerProductSpace.HarmonicOnNhd u (Metric.ball z r) :=
    fun _ ht ↦ h _ (hs ht)
  obtain ⟨g,hg,he⟩ := hb.exists_analyticOnNhd_ball_re_eq
  have hz' := Metric.mem_ball_self (x := z) hr
  have e (t : ℂ) (ht : t ∈ Metric.ball z r) : ‖Complex.exp (g t)‖ = Real.exp (u t) := by
    rw [Complex.norm_exp, show (g t).re = u t from he ht]
  have hloc : IsLocalMax (norm ∘ fun t ↦ Complex.exp (g t)) z := by
    filter_upwards [Metric.ball_mem_nhds z hr] with t ht
    change ‖Complex.exp (g t)‖ ≤ ‖Complex.exp (g z)‖
    rw [e t ht, e z hz']
    exact Real.exp_le_exp.mpr (hm t (hs ht))
  have localEq := Complex.eventually_eq_of_isLocalMax_norm (by
    filter_upwards [Metric.ball_mem_nhds z hr] with t ht
    exact (hg t ht).differentiableAt.cexp) hloc
  have hu : AnalyticOnNhd ℝ u D18.U := fun t ht ↦ HarmonicAt.analyticAt (h t ht)
  have hc : Convex ℝ D18.U := convex_halfSpace_gt Complex.imLm.isLinear 0
  have hu' : u =ᶠ[𝓝 z] fun _ ↦ u z := by
    filter_upwards [localEq, Metric.ball_mem_nhds z hr] with t ht ht'
    apply Real.exp_injective
    rw [← e t ht', ← e z hz', ht]
  exact fun _ ht ↦ hu.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
    hc.isPreconnected hz hu' ht

theorem zero_eigen (hq : 1 ≤ q) (h : Spatial.Eigen q 0 f) : f = 0 := by
  by_contra hf
  obtain ⟨L,w,hw⟩ := positive_part hf
  obtain ⟨z,hz⟩ := attain hq h L le_rfl hw
  have hmax : ∀ t ∈ D18.U, (L ∘ (f ∘ UpperHalfPlane.ofComplex)) t ≤
      (L ∘ (f ∘ UpperHalfPlane.ofComplex)) (z:ℂ) := by
    intro t _
    simp only [Function.comp_apply, UpperHalfPlane.ofComplex_apply]
    exact hz _
  have eq (t : ℍ) : L (f t) = L (f z) := by
    have hc := harmonic_max ((harmonic h.eig).comp_CLM L) (z := (z:ℂ)) z.im_pos hmax
    simpa only [Function.comp_apply, UpperHalfPlane.ofComplex_apply] using hc t t.im_pos
  have : NeZero q := ⟨by omega⟩
  let i : IndexB q := ⟨⟨1,Nat.mem_divisors.mpr ⟨one_dvd q,by omega⟩⟩,0⟩
  have cont : Continuous (fun x : ℝ ↦ f (chart i • hpt x 1 zero_lt_one)) := by
    apply (C14.continuous_of_smooth h.eig.sm).comp
    apply Continuous.const_smul
    apply UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr
    change Continuous (fun x : ℝ ↦ (x:ℂ) + ((1:ℝ):ℂ) * Complex.I)
    fun_prop
  have key := L.intervalIntegral_comp_comm
    (cont.intervalIntegrable (0:ℝ) 1 (μ := volume))
  rw [h.mean i 1 zero_lt_one, map_zero] at key
  simp only [eq,intervalIntegral.integral_const,sub_zero,one_smul] at key
  exact (hw.trans_le (hz w)).ne' key

/-- Strict positivity uses only the four fields of Eigen and nonvanishing. -/
theorem pos (hq : 1 ≤ q) (h : Spatial.Eigen q a f) (hf : f ≠ 0) : 0 < a := by
  refine (nonneg hq h hf).lt_of_ne ?_
  rintro rfl
  exact hf (zero_eigen hq h)

open WitnessMove Paper39 P39 B2 C18

/-- The diagonal Gram identity supplies nonvanishing for each row. -/
theorem positive_of_gram (hq : 1 ≤ q) {ev : ℕ → ℝ} {form : ℕ → ℍ → ℂ}
    (eig : ∀ i, Spatial.Eigen q (ev i) (form i))
    (gram : ∀ i j, (∫ z, form i z * conj (form j z) ∂areaAt q) = if i = j then 1 else 0) :
    ∀ i, 0 < ev i := by
  intro i
  apply pos hq (eig i)
  intro hi
  have e := gram i i
  simp [hi] at e

/-- Construct the original R9 basis without a separate spectral sign assumption. -/
def basis (hq : 1 ≤ q) (ev : ℕ → ℝ) (form : ℕ → ℍ → ℂ)
    (sorted : Monotone ev) (count : Spatial.Weyl ev)
    (eig : ∀ i, Spatial.Eigen q (ev i) (form i))
    (gram : ∀ i j, (∫ z, form i z * conj (form j z) ∂areaAt q) = if i = j then 1 else 0)
    (parseval : Spatial.Parseval q form) : Spatial.CuspBasis q :=
  ⟨ev, form, positive_of_gram hq eig gram, sorted, count, eig, gram, parseval⟩

#check @pos
#check @basis
#print axioms positive_of_gram
#print axioms basis
#print axioms lap_test
#print axioms strip_max
#print axioms attain
#print axioms nonneg
#print axioms zero_eigen
#print axioms pos

end G11
end R10
end GoldbachBelowTwo.Hydra051.Independent
