import Direct7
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
namespace R8
open R7 R7.Published
open R6 R6.Sources R6.Page Article4 Article5 FullTest

namespace E13

open EKLimit Spatial70

variable {x : ℝ} {r : ℤ → ℂ} {F : ℍ → ℂ}

/-- The zero mode vanishes. All other radial arguments stay on the positive axis. -/
theorem term_c1 (r : ℤ → ℂ) (t : ℝ) (m : ℤ) (z : ℂ) (hz : 0 < z.im) :
    ContDiffAt ℝ 1 (Spatial70.term r t m) z := by
  by_cases hm : m = 0
  · subst m
    have he : Spatial70.term r t 0 = fun _ ↦ 0 := by
      funext w
      simp [Spatial70.term, amp]
    rw [he]
    exact contDiffAt_const
  have hn := Int.natAbs_pos.mpr hm
  have hp : 0 < 2*Real.pi*m.natAbs*z.im := by positivity
  have hk : ContDiffOn ℝ 1 (kMoment t 0) (Ioi (0 : ℝ)) := by
    rw [kMoment_zero]
    exact (besselK_real_contDiffOn t).of_le (by norm_num)
  have hi : ContDiffAt ℝ 1 (fun w : ℂ ↦ 2*Real.pi*m.natAbs*w.im) z :=
    contDiffAt_const.mul Complex.imCLM.contDiff.contDiffAt
  have hr : ContDiffAt ℝ 1 (Spatial70.radial t m) z :=
    (hk.contDiffAt (isOpen_Ioi.mem_nhds hp)).comp z hi
  have hre : ContDiffAt ℝ 1 (fun w : ℂ ↦ 2*Real.pi*(m:ℝ)*w.re) z :=
    contDiffAt_const.mul Complex.reCLM.contDiff.contDiffAt
  have hph : ContDiffAt ℝ 1 (Spatial70.phase m) z :=
    ((Complex.ofRealCLM.contDiff.contDiffAt.comp z hre).mul
      (contDiffAt_const (c := Complex.I))).cexp
  exact (contDiffAt_const (c := amp r m)).mul (hr.mul hph)

-- Normalization from Spatial70.lean (its term_mode is private).
private theorem term_mode (hx : 1/4 ≤ x) (v : ℍ) (m : ℤ) :
    (Real.sqrt v.im : ℂ) * Spatial70.term r (Real.sqrt (x-1/4)/2) m v =
      mode150 x r v.im m * eAdd ((m:ℝ)*v.re) := by
  by_cases hm : m = 0
  · simp [hm,Spatial70.term,Spatial70.amp,mode150]
  have hh : Spatial70.phase m v = eAdd ((m:ℝ)*v.re) := by
    unfold Spatial70.phase eAdd; congr 1; push_cast; change _ * (v.re:ℂ) * _ = _; ring
  rw [Spatial70.term,hh,Spatial70.amp,Spatial70.radial,kMoment_zero,mode150,ite_eq_right hm,Spatial70.principal hx]
  change _ * (_ * (besselK _ (2*Real.pi*m.natAbs*v.im) * _)) = r m * Review200.PrintedRaw.wk _ _ * _
  rw [wk_eq,Review208.Wzero,Real.sqrt_mul (by positivity), Complex.ofReal_mul,
    show 2*Complex.I*↑(Real.sqrt (x-1/4)/2) = Complex.I*(Real.sqrt (x-1/4):ℂ) by push_cast;ring]
  ring

/-- Work on a half-plane above half the height of the point, as in Spatial70.spatial. -/
theorem spatial_c1 (hx : 1/4 ≤ x) (hs : Sym150 x r F) (v : ℍ) :
    ContDiffAt ℝ 1 (↑ₕ F) (v : ℂ) := by
  let a := v.im/2
  have ha : 0 < a := half_pos v.im_pos
  let b := Real.pi*a
  have hb : 0 < b := mul_pos Real.pi_pos ha
  let t := Real.sqrt (x-1/4)/2
  let S := {z : ℂ | a < z.im}
  have ho : IsOpen S := isOpen_lt continuous_const Complex.continuous_im
  have hc : IsPreconnected S := (convex_halfSpace_gt Complex.imCLM.isLinear a).isPreconnected
  have hv : (v:ℂ) ∈ S := half_lt_self v.im_pos
  have der (m : ℤ) (z : ℂ) (hz : z ∈ S) := Spatial70.derivative r t hb m z (mul_lt_mul_of_pos_left hz Real.pi_pos)
  have series (w : ℍ) : HasSum (fun m => Spatial70.term r t m w) ((Real.sqrt w.im : ℂ)⁻¹ * F w) := by
    have h := (hs.sum (by linarith) w).mul_left (Real.sqrt w.im : ℂ)⁻¹
    refine h.congr_fun fun m => ?_
    have hn : (Real.sqrt w.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr w.im_pos).ne'
    rw [← term_mode hx w m,inv_mul_cancel_left₀ hn]
  have hmaj := (Spatial70.weights hs hx hb).mul_right
    (2*Real.pi*(Spatial70.cost t b 0 + Spatial70.cost t b 1))
  let D := fun m ↦ fderiv ℝ (Spatial70.term r t m)
  have hd : ContDiffAt ℝ 1 (fun z : ℂ ↦ ∑' m, Spatial70.term r t m z) (v : ℂ) := by
    refine contDiffAt_one_iff.mpr ⟨fun z ↦ ∑' m, D m z, S, ho.mem_nhds hv, ?_, ?_⟩
    · refine continuousOn_tsum (f := D) ?_ hmaj (fun m z hz ↦ (der m z hz).2)
      intro m z hz
      exact ((term_c1 r t m z (ha.trans hz)).continuousAt_fderiv
        one_ne_zero).continuousWithinAt
    · intro z hz
      exact hasFDerivAt_tsum_of_isPreconnected (f := Spatial70.term r t) (f' := D)
        hmaj ho hc (fun m w hw ↦ (der m w hw).1.hasFDerivAt)
        (fun m w hw ↦ (der m w hw).2) hv (series v).summable hz
  have ds : ContDiffAt ℝ 1 (fun z : ℂ ↦ (Real.sqrt z.im : ℂ)) (v : ℂ) :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp (v:ℂ)
      (Complex.imCLM.contDiff.contDiffAt.sqrt v.im_pos.ne')
  apply (ds.mul hd).congr_of_eventuallyEq
  filter_upwards [ho.mem_nhds hv] with z hz
  have hp : 0 < z.im := ha.trans hz
  let w : ℍ := ⟨z,hp⟩
  change F (UpperHalfPlane.ofComplex z) = (Real.sqrt w.im : ℂ) * ∑' m, Spatial70.term r t m w
  rw [UpperHalfPlane.ofComplex_apply_of_im_pos hp, (series w).tsum_eq,
    mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr w.im_pos).ne')]

/-- Add the two constant waves back using the principal logarithm at positive heights. -/
theorem withDC_c1 {p s α β : ℂ} (hx : 1/4 ≤ x)
    (hs : Sym150 x r (fun w ↦ F w - dc α β p s w.im)) (v : ℍ) :
    ContDiffAt ℝ 1 (↑ₕ F) (v : ℂ) := by
  have dy (a : ℂ) : ContDiffAt ℝ 1 (fun z : ℂ ↦ (z.im:ℂ)^a) (v : ℂ) := by
    have hl : ContDiffAt ℝ 1 Complex.log (v.im : ℂ) :=
      (Complex.contDiffAt_log (Complex.ofReal_mem_slitPlane.mpr v.im_pos)).restrict_scalars ℝ
    have hi : ContDiffAt ℝ 1 (fun z : ℂ ↦ (z.im : ℂ)) (v : ℂ) :=
      Complex.ofRealCLM.contDiff.contDiffAt.comp (v:ℂ) Complex.imCLM.contDiff.contDiffAt
    apply ((hl.comp (v:ℂ) hi).mul (contDiffAt_const (c := a))).cexp.congr_of_eventuallyEq
    filter_upwards [UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds
      (show (v:ℂ) ∈ UpperHalfPlane.upperHalfPlaneSet from v.im_pos)] with z hz
    exact Complex.cpow_def_of_ne_zero
      (Complex.ofReal_ne_zero.mpr (show 0 < z.im from hz).ne') a
  have d : ContDiffAt ℝ 1 (fun z : ℂ ↦ dc α β p s z.im) (v:ℂ) :=
    ((contDiffAt_const (c := p)).mul (dy α)).add ((contDiffAt_const (c := s)).mul (dy β))
  apply ((spatial_c1 hx hs v).add d).congr_of_eventuallyEq
  have ho : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  filter_upwards [ho.mem_nhds (show (v : ℂ) ∈ {z : ℂ | 0 < z.im} from v.im_pos)] with z hz
  change F (UpperHalfPlane.ofComplex z) = F (UpperHalfPlane.ofComplex z) -
    dc α β p s (UpperHalfPlane.ofComplex z).im + dc α β p s z.im
  rw [UpperHalfPlane.ofComplex_apply_of_im_pos hz]; exact (sub_add_cancel _ _).symm

#print axioms withDC_c1

-- E01.sym_of_fourier, restated locally to keep Direct7 as the sole import.
variable {q : ℕ} {t : ℝ} {w : ℍ → ℂ} {ρ : ℤ → ℂ}

/-- At a nonnegative parameter remove the two constant waves, preserving both signs. -/
theorem sym_of_fourier (ht : 0 ≤ t) (h : Fourier t w ρ) :
    ∃ p r : ℂ, Sym150 (1/4+t^2) ρ (fun z ↦ w z -
      dc (1/2+(t:ℂ)*Complex.I) (1/2-(t:ℂ)*Complex.I) p r z.im) := by
  obtain ⟨A,p,r,hs,hW,h0⟩ := h
  have hsp : spec (1/4+t^2) = (t : ℂ) := by
    rw [Spatial70.principal (by linarith [sq_nonneg t]),add_sub_cancel_left,Real.sqrt_sq ht]
  refine ⟨p,r,fun y hy x ↦ ?_⟩
  have hi : (Review200.PrintedRaw.line y hy x).im = y := by
    change ((x : ℂ) + (y : ℂ) * Complex.I).im = y
    simp
  have hr : (Review200.PrintedRaw.line y hy x).re = x := by
    change ((x : ℂ) + (y : ℂ) * Complex.I).re = x
    simp
  have hh := hs (Review200.PrintedRaw.line y hy x)
  rw [hi,hr] at hh
  have he : HasSum (fun d : ℤ ↦ mode150 (1/4+t^2) ρ y d * eAdd ((d:ℝ)*x))
      (w (Review200.PrintedRaw.line y hy x) - A y 0) := by
    refine (hh.sub (hasSum_ite_eq (0 : ℤ) (A y 0))).congr_fun fun d ↦ ?_
    by_cases hd : d = 0
    · subst d
      simp [mode150,eAdd]
    have hm : mode150 (1/4+t^2) ρ y d = A y d := by
      rw [mode150,ite_eq_right hd,hsp,hW y hy d hd,← wk_eq]
      rfl
    simp only [hm,hd,ite_false,sub_zero]
  rw [h0 y hy] at he
  have hv := (show Tendsto (fun s : Finset ℤ ↦
    ∑ d ∈ s, mode150 (1/4+t^2) ρ y d * eAdd ((d:ℝ)*x)) atTop _ from he).comp window_top
  simpa only [poly,zero_add,Function.comp_def,hi] using hv

private theorem c1_nonneg (ht : 0 ≤ t) (h : Fourier t w ρ) :
    ContDiffOn ℝ 1 (↑ₕ w) UpperHalfPlane.upperHalfPlaneSet := by
  obtain ⟨p,s,hs⟩ := sym_of_fourier ht h
  apply UpperHalfPlane.isOpen_upperHalfPlaneSet.contDiffOn_iff.mpr
  intro z hz
  exact withDC_c1 (F := w) (by linarith [sq_nonneg t]) hs ⟨z,hz⟩

/-- Either spectral sign gives the same spatial regularity, including at zero. -/
theorem contDiffOn_of_fourier (h : Fourier t w ρ) :
    ContDiffOn ℝ 1 (↑ₕ w) UpperHalfPlane.upperHalfPlaneSet := by
  rcases le_total 0 t with ht | ht
  · exact c1_nonneg ht h
  · exact c1_nonneg (neg_nonneg.mpr ht) (Fourier.neg h)

variable [NeZero q]

/-- The only exceptional set used is the zero set from RealConstant.ae_det. -/
theorem regular_c1_at (t : ℝ) (ht : RealConstant.det (spectral t) ≠ 0) (i : IndexB q) :
    ContDiffOn ℝ 1 (↑ₕ (fun z ↦ Regular60.E i z (spectral t)))
      UpperHalfPlane.upperHalfPlaneSet :=
  contDiffOn_of_fourier (spatial_pointwise t ht i).1

/-- R3 Common23, spatial clause, with one full-measure set for all rows. -/
theorem regular_c1 (q : ℕ) [NeZero q] :
    ∀ᵐ t : ℝ, ∀ i : IndexB q, ContDiffOn ℝ 1 (↑ₕ (fun z ↦ Regular60.E i z (spectral t)))
      UpperHalfPlane.upperHalfPlaneSet := by
  filter_upwards [RealConstant.ae_det] with t ht i
  exact regular_c1_at t ht i

/-- All four conjuncts in the almost-everywhere portion of Common23. -/
theorem common23_rows (q : ℕ) [NeZero q] :
    ∀ᵐ t : ℝ, ∀ i : IndexB q,
      (∀ z : ℍ, AnalyticAt ℂ (Regular60.E i z) (spectral t)) ∧
      ContDiffOn ℝ 1 (↑ₕ (fun z ↦ Regular60.E i z (spectral t)))
        UpperHalfPlane.upperHalfPlaneSet ∧
      Fourier t (fun z ↦ Regular60.E i z (spectral t)) (infinityW q t i) ∧
      Fourier t (fun z ↦ Regular60.E i (fricke q (NeZero.pos q) • z) (spectral t))
        (frickeRows (infinityW q) t i) := by
  filter_upwards [RealConstant.ae_det] with t ht i
  exact ⟨fun z ↦ Regular60.analytic i z t, regular_c1_at t ht i, spatial_pointwise t ht i⟩

#print axioms contDiffOn_of_fourier
#print axioms regular_c1_at
#print axioms regular_c1
#print axioms common23_rows

end E13
end R8
end GoldbachBelowTwo.Hydra051.Independent
