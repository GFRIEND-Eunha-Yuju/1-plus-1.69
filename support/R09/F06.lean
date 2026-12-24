import Finish8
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
namespace R9
open R7 R7.Published
open R6 R6.Sources R6.Page Article4 Article5 FullTest

namespace F06
open DirichletCharacter
variable {q : ℕ} [NeZero q]

open Metric AuxInv59.GoldbachQuasiRh AuxInv59.GoldbachGrhGrowth
private def base (y : ℝ) : ℂ := 1 + Complex.I * y
private def ctr (y : ℝ) : ℂ := base y + 1/2

private theorem coordinates {y r : ℝ} {w : ℂ} (h : dist w (ctr y) ≤ r) :
    |w.re - 3/2| ≤ r ∧ |w.im - y| ≤ r := by
  rw [dist_eq_norm] at h
  constructor
  · simpa [ctr,base,show (3:ℝ)/2 = 1+2⁻¹ by norm_num] using (Complex.abs_re_le_norm _).trans h
  · simpa [ctr,base] using (Complex.abs_im_le_norm _).trans h

private theorem right_bound :
    ∃ M : ℝ, 0 < M ∧ ∀ χ : DirichletCharacter ℂ q, ∀ w : ℂ,
      10001/10000 ≤ w.re → ‖LFunction χ w‖ ≤ M := by
  let s : ℂ := 10001/10000
  have hs : 1 < s.re := by norm_num [s]
  have hu : Summable (LSeries.term 1 s) := LSeriesSummable_one_iff.mpr hs
  refine ⟨1 + ∑' n, ‖LSeries.term 1 s n‖, by positivity, ?_⟩
  intro χ w hw
  have hw' : s.re ≤ w.re := by simpa [s] using hw
  rw [LFunction_eq_LSeries χ (hs.trans_le hw')]
  have hc : Summable (LSeries.term (fun n : ℕ => χ n) w) :=
    LSeriesSummable_of_one_lt_re χ (hs.trans_le hw')
  refine (norm_tsum_le_tsum_norm hc.norm).trans ((Summable.tsum_le_tsum ?_ hc.norm hu.norm).trans
    (le_add_of_nonneg_left zero_le_one))
  intro n
  refine (LSeries.norm_term_le w (g:=1) ?_).trans (LSeries.norm_term_le_of_re_le_re 1 hw' n)
  simpa using χ.norm_le_one (n : ZMod q)

private theorem outer (χ : DirichletCharacter ℂ q) {y T : ℝ} (hy : 2 ≤ |y|)
    (ht : 1 ≤ T) (hyt : |y| ≤ 4*T) {w : ℂ} (hw : dist w (ctr y) ≤ 1) :
    w ≠ 1 ∧ ‖LFunction χ w‖ ≤ 25 * (q:ℝ) * 100 * T^2 := by
  obtain ⟨a,b⟩ := coordinates hw
  have him : 1 ≤ |w.im| := by linarith [abs_sub_abs_le_abs_sub y w.im, abs_sub_comm y w.im]
  have hn : w ≠ 1 := by rintro rfl; norm_num at him
  refine ⟨hn,?_⟩
  have h := norm_regularizedLFunction_le χ (s:=w) (by linarith [(abs_le.mp a).1])
  have hh : ‖LFunction χ w‖ ≤ 25 * (q:ℝ) * (1 + ‖w‖)^2 := by
    split at h
    · next he =>
      subst χ
      rw [LFunctionTrivChar₁,Function.update_of_ne hn,norm_mul] at h
      have hw1 : 1 ≤ ‖w - 1‖ := by
        refine le_trans ?_ (Complex.abs_im_le_norm _)
        simpa using him
      exact (le_mul_of_one_le_left (norm_nonneg _) hw1).trans h
    · exact h
  have hs : 1 + ‖w‖ ≤ 10*T := by
    have hr : |w.re| ≤ 5/2 := abs_le.mpr (by constructor <;> linarith [(abs_le.mp a).1,(abs_le.mp a).2])
    linarith [Complex.norm_le_abs_re_add_abs_im w, abs_sub_abs_le_abs_sub w.im y]
  refine hh.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hs 2)
    (by positivity : 0 ≤ 25 * (q:ℝ))).trans_eq ?_)
  ring

private theorem disk (q : ℕ) [NeZero q] :
    ∃ K : ℝ, 0 < K ∧ ∀ χ : DirichletCharacter ℂ q, ∀ y T : ℝ,
      2 ≤ |y| → 1 ≤ T → |y| ≤ 4*T → ∀ z ∈ ball (base y) (1/10000),
      z ≠ 1 ∧ ‖LFunction χ z‖ ≤ K * T^((1:ℝ)/128) := by
  obtain ⟨M,hM,h⟩ := right_bound (q:=q)
  let lam := Real.log ((5001/10000)/(4999/10000)) / Real.log (1/(4999/10000))
  have hlam : 2 * lam ≤ 1/128 := by
    unfold lam
    rw [← mul_div_assoc,div_le_iff₀ (Real.log_pos (by norm_num))]
    linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < (5001/10000)/(4999/10000) by norm_num),
      Real.one_sub_inv_le_log_of_pos (show (0:ℝ) < 1/(4999/10000) by norm_num)]
  let A := 25 * (q:ℝ) * 100
  have hq := NeZero.pos q
  have ha : 0 < A := by unfold A; positivity
  refine ⟨M^(1-lam) * A^lam,by positivity,?_⟩
  intro χ y T hy ht hyt z hz
  have o := fun w hw => outer χ hy ht hyt (w:=w) hw
  have hd : DifferentiableOn ℂ (LFunction χ) (closedBall (ctr y) 1) :=
    fun w hw => (differentiableAt_LFunction χ w (.inl (o w hw).1)).differentiableWithinAt
  have hz' : dist z (ctr y) ≤ 5001/10000 := by
    have e : dist (base y) (ctr y) = 1/2 := by
      rw [dist_comm, dist_eq_norm, ctr, add_sub_cancel_left]; norm_num
    linarith [dist_triangle z (base y) (ctr y),mem_ball.mp hz]
  refine ⟨(o z (by linarith)).1,?_⟩
  have hT : 0 < T := by linarith
  have bound : ‖LFunction χ z‖ ≤ M^(1-lam) * (A * T^2)^lam := by
    refine qlg (r1:=4999/10000) (r2:=5001/10000) (r3:=1) (c:=ctr y)
      (by norm_num) (by norm_num) (by norm_num) hM (by positivity)
      (hd.mono ball_subset_closedBall) hd.continuousOn ?_ ?_ (mem_closedBall.mpr hz')
    · intro w hw
      exact h χ w (by linarith [(abs_le.mp (coordinates (mem_sphere.mp hw).le).1).1])
    · exact fun w hw => (o w (mem_sphere.mp hw).le).2
  rw [Real.mul_rpow ha.le (sq_nonneg T), ← Real.rpow_natCast_mul hT.le,
    ← mul_assoc] at bound
  exact bound.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le ht
    (by simpa using hlam)) (by positivity))

private theorem principal_bound (q : ℕ) [NeZero q] {x : ℝ} (hx : 0 < x) (h : x ≤ 1) :
    ‖LFunctionTrivChar q (1 + (x:ℂ))‖ ≤ 225 * (q:ℝ) / x := by
  have he : (1:ℂ) + x ≠ 1 := by simp [hx.ne']
  have b := norm_regularizedLFunction_le (1 : DirichletCharacter ℂ q) (s:=1+(x:ℂ))
    (by simp; linarith)
  rw [ite_eq_left rfl,LFunctionTrivChar₁,Function.update_of_ne he,add_sub_cancel_left,
    norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hx] at b
  rw [le_div_iff₀ hx,mul_comm]
  refine b.trans ?_
  have hr : 1 + ‖(1:ℂ)+x‖ ≤ 3 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_add,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (by positivity)]
    linarith
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hr 2)
    (by positivity : 0 ≤ 25 * (q:ℝ))).trans_eq ?_
  ring

private theorem contradiction341 {D a b c u : ℝ} (hD : 32 ≤ D)
    (ha : 0 ≤ a) (hc : 0 ≤ c) (ha' : a ≤ D / (D^9)⁻¹)
    (hb : b ≤ u + D * (D^9)⁻¹) (hb0 : 0 ≤ b)
    (hc' : c ≤ D) (h : 1 ≤ a^3 * b^4 * c) : u⁻¹ ≤ D^8 := by
  have hd : 0 < D := by linarith
  by_contra! hno
  have hu : u ≤ (D^8)⁻¹ := (lt_inv_comm₀ (by positivity) (inv_pos.mp
    (lt_trans (by positivity : 0 < D^8) hno))).mp hno |>.le
  have ha2 : a ≤ D^10 := ha'.trans_eq (by rw [div_inv_eq_mul]; ring)
  have hb2 : b ≤ 2 / D^8 := by
    refine hb.trans ((add_le_add_left hu _).trans_eq ?_)
    field_simp
    ring
  have hh := h.trans (mul_le_mul
    (mul_le_mul (pow_le_pow_left₀ ha ha2 3) (pow_le_pow_left₀ hb0 hb2 4)
      (by positivity) (by positivity)) hc' hc (by positivity))
  rw [show (D^10)^3 * (2 / D^8)^4 * D = 16 / D by field_simp; ring] at hh
  linarith [(le_div_iff₀ hd).mp hh]

private theorem high (q : ℕ) [NeZero q] :
    ∃ C : ℝ, 0 < C ∧ ∀ χ : DirichletCharacter ℂ q, ∀ t : ℝ, 1 ≤ |t| →
      ‖(LFunction χ (2 * spectral t))⁻¹‖ ≤ C * (1+|t|)^((1:ℝ)/16) := by
  obtain ⟨K,hK,d⟩ := disk q
  let A := 32 + 225 * (q:ℝ) + 20000 * K
  have ha : 0 < A := by unfold A; positivity
  refine ⟨A^8,by positivity,?_⟩
  intro χ t ht
  let T := 1+|t|
  have ht1 : 1 ≤ T := by unfold T; simp
  let B := T^((1:ℝ)/128)
  have hb : 1 ≤ B := Real.one_le_rpow ht1 (by norm_num)
  have hb0 : 0 < B := by linarith
  let D := A * B
  have hda : A ≤ D := le_mul_of_one_le_right ha.le hb
  have hD : 32 ≤ D := by unfold A at hda; linarith [Nat.cast_nonneg (α:=ℝ) q]
  have hd : 0 < D := by linarith
  let x := (D^9)⁻¹
  have hx : 0 < x := by unfold x; positivity
  have hxs : x < 1/10000 := by
    unfold x
    rw [inv_eq_one_div]
    exact one_div_lt_one_div_of_lt (by norm_num)
      (lt_of_lt_of_le (by norm_num : (10000:ℝ) < 32^9) (pow_le_pow_left₀ (by norm_num) hD 9))
  have hK' : 20000 * (K * B) ≤ D := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by unfold A; linarith [Nat.cast_nonneg (α:=ℝ) q]) hb0.le
  have u := d χ (2*t) T (by rw [abs_mul]; norm_num; linarith) ht1
    (by rw [abs_mul]; unfold T; norm_num; linarith)
  have v := d (χ^2) (4*t) T (by rw [abs_mul]; norm_num; linarith) ht1
    (by rw [abs_mul]; unfold T; norm_num)
  have shift (y : ℝ) : dist (base y + x) (base y) = x := by
    rw [dist_eq_norm, add_sub_cancel_left, Complex.norm_real,Real.norm_eq_abs,abs_of_pos hx]
  have hdiff : DifferentiableOn ℂ (LFunction χ) (ball (base (2*t)) (1/10000)) :=
    fun w hw => (differentiableAt_LFunction χ w (.inl (u w hw).1)).differentiableWithinAt
  have hmap : MapsTo (LFunction χ) (ball (base (2*t)) (1/10000))
      (closedBall (LFunction χ (base (2*t))) (2 * (K * B))) := by
    intro z hz
    rw [mem_closedBall,dist_eq_norm,two_mul (K*B)]
    exact (norm_sub_le _ _).trans (add_le_add (u _ hz).2 (u _ (mem_ball_self (by norm_num))).2)
  have lip := Complex.dist_le_div_mul_dist_of_mapsTo_ball hdiff hmap
    (z:=base (2*t) + x) (mem_ball.mpr (by rw [shift]; exact hxs))
  rw [shift,dist_eq_norm,show 2 * (K*B)/(1/10000) = 20000 * (K*B) by ring] at lip
  have hshift : ‖LFunction χ (base (2*t) + x)‖ ≤ ‖LFunction χ (base (2*t))‖ + D*x := by
    have hsub := norm_sub_norm_le (LFunction χ (base (2*t)+x)) (LFunction χ (base (2*t)))
    linarith only [hsub,lip.trans (mul_le_mul_of_nonneg_right hK' hx.le)]
  have hu := norm_LFunction_product_ge_one χ hx (2*t)
  rw [norm_mul,norm_mul,norm_pow,norm_pow,
    show 1+(x:ℂ)+Complex.I*((2*t:ℝ):ℂ) = base (2*t)+x by unfold base; ring,
    show 1+(x:ℂ)+2*Complex.I*((2*t:ℝ):ℂ) = base (4*t)+x by unfold base; push_cast; ring] at hu
  have h₁ := (principal_bound q hx (by linarith)).trans
    (div_le_div_of_nonneg_right (show 225*(q:ℝ) ≤ D by unfold A at hda; linarith) hx.le)
  have h₂ : ‖LFunction (χ^2) (base (4*t) + x)‖ ≤ D :=
    (v (base (4*t) + x) (mem_ball.mpr (by rw [shift]; exact hxs))).2.trans
      (by change K*B ≤ D; linarith [mul_pos hK hb0])
  have result := contradiction341 hD (norm_nonneg _) (norm_nonneg _) h₁ hshift (norm_nonneg _) h₂ hu
  rw [norm_inv,show 2 * spectral t = base (2*t) by unfold spectral base; push_cast; ring]
  refine result.trans_eq ?_
  unfold D B T
  rw [mul_pow, ← Real.rpow_mul_natCast (by positivity : 0 ≤ 1 + |t|)]
  norm_num

/-- A constant for the fixed modulus, common to all its characters. At t=0
the principal character uses the continuous reciprocal with value zero. -/
theorem inverse_fixed (q : ℕ) [NeZero q] :
    ∃ E : ℝ, 0 < E ∧ ∀ χ : DirichletCharacter ℂ q, ∀ t : ℝ,
      ‖inverseLine χ t‖ ≤ E * (1+|t|)^((1:ℝ)/16) := by
  obtain ⟨C,hC,h⟩ := high q
  have low (χ : DirichletCharacter ℂ q) := (isCompact_Icc (a:=(-1:ℝ)) (b:=1)).exists_bound_of_continuousOn
    (inverseLine_cont χ).continuousOn
  choose M hm using low
  obtain ⟨B,hB⟩ := (Set.finite_range M).bddAbove
  refine ⟨max C B,hC.trans_le (le_max_left _ _),?_⟩
  intro χ t
  by_cases ht : 1 ≤ |t|
  · have ht0 : t ≠ 0 := by rintro rfl; norm_num at ht
    rw [inverseLine_eq χ (.inr ht0)]
    exact (h χ t ht).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · have ha := abs_le.mp (le_of_not_ge ht)
    exact (hm χ t ha).trans ((hB (Set.mem_range_self χ)).trans
      ((le_max_right _ _).trans (le_mul_of_one_le_right
        (hC.le.trans (le_max_left _ _)) (Real.one_le_rpow (by simp) (by norm_num)))))

theorem partial_fixed (q : ℕ) [NeZero q] :
    ∃ E : ℝ, 0 < E ∧ Review209.BM.PartialBound q E (1/4) := by
  obtain ⟨E,hE,h⟩ := inverse_fixed q
  refine ⟨E,hE,?_⟩
  intro w χ t ht
  rw [← inverseLine_eq _ (.inr ht), show (1:ℝ)/4/4 = 1/16 by norm_num]
  refine (h _ _).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by positivity) (le_mul_of_one_le_left (by positivity) ?_) (by norm_num)) hE.le)
  exact_mod_cast NeZero.pos q

#print axioms inverse_fixed
#print axioms partial_fixed

section Columns
open Axis53 InvModel59 RawBridge59 Scalar208 Review101 Review119 BesselPort214.Ord.T17Paper
/-- Localize the R59 transfer to the single level used by both columns. -/
theorem fixed_bm {E : ℝ} (hE : 0 < E) (inv : Review209.BM.PartialBound q E (1/4)) :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 0 < m → BMAt C (1/4) q m := by
  obtain ⟨D,hd,H⟩ := Review209.BM.uniform_partial (show (0:ℝ) < 1/4 by norm_num) E
  have hprice := H q inv
  refine ⟨D^5*E^2, by positivity, ?_⟩
  intro m hm
  obtain ⟨J,L,hL⟩ := Cut59.half60 q m hm
  refine Axis53.supply (NeZero.pos q) hm J L ?_ ?_
  · intro i
    obtain ⟨hc,hx,ha,hf⟩ := hL i
    refine ⟨hc,hx,ha,?_⟩
    intro k hk s hs
    rw [hf k hk s hs, hf 1 one_pos s hs, mul_right_comm]
  · refine aggregate ?_ (hprice (IndexB q) (Equiv.refl _) m hm)
    have mode (i : IndexB q) : ∀ᵐ t : ℝ, A (L i) m 1 (spectral t) =
        Review209.BM.raw (Equiv.refl (IndexB q)) m i t * wk t (4*Real.pi*m) := by
      obtain ⟨_,_,ha,hf⟩ := hL i
      filter_upwards [continue_mode hm one_pos (ha 1 one_pos) (rho_mer hm i) (hf 1 one_pos)] with t ht
      rw [ht, rho_eval hm, evalW, Nat.cast_one]
      have hw : wk t (4*Real.pi*m) = Wzero t 1 m := by simpa only [mul_one] using wk_eq t 1 m
      rw [hw]
    filter_upwards [ae_all_iff.mpr mode] with t ht
    simp only [ht,norm_mul,mul_pow,← Finset.sum_mul,le_refl]

/-- Only two frequencies and one exponent are used by the R51 moment argument. -/
theorem fixed_columns {z h n : ℕ} {f : ℝ → ℂ} (hp : Page152) {C : ℝ} (hC : 0 < C)
    (hz : 0 < z) (hh : 0 < h) (hn : 0 < n)
    (hu : BMAt C (1/4) z h) (hv : BMAt C (1/4) z n)
    (b : Bool) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (hs : tsupport f ⊆ Set.Ioi 0) :
    ∀ i, Integrable (factor z b h n f i) := by
  suffices regular b f ∧ ∀ i, Integrable (factor z b h n f i) from this.2
  refine pieces (P := fun g => regular b g ∧ ∀ i, Integrable (factor z b h n g i)) ?_ ?_ hf hc hs
  · intro X hx D g hg
    obtain ⟨G,L,H,_,_,p⟩ := hp.lemma24.uniform_printed D
    have hm := hg.1.continuous.measurable
    have ht : 0 < 2*X := by positivity
    have hk := Axis.moment (Xf:=X) (η:=1/4) ht (Or.inr (by ring)) (by norm_num)
      (by norm_num) hm (((p X hx g hg).sign b).axis hx)
    exact ⟨regular_bump hx hg b,(bm_absolute hz hh hn hC.le (billK_nn _ _ _ _) ht hm hu hv hk).1⟩
  · intro g k hg hk
    obtain ⟨reg,add⟩ := hg.1.add hk.1
    refine ⟨reg,fun i => ?_⟩
    have eq : factor z b h n (g+k) i = factor z b h n g i + factor z b h n k i := by
      funext t
      simp only [Review200.PrintedRaw.factor,Pi.add_apply,add t,mul_add]
    rw [eq]
    exact (hg.2 i).add (hk.2 i)
end Columns

theorem mixed_of_local {E : ℝ} (hE : 0 < E) (inv : Review209.BM.PartialBound q E (1/4))
    (a : LockTrace60.expectedT) (b : Bool) {h n : ℕ} (hh : 0 < h) (hn : 0 < n)
    {f : ℝ → ℂ} (hf : FoldPairs.test f) :
    ∀ i, Integrable (sourceTerm b h n f (infinityW q) (frickeRows (infinityW q)) i) := by
  obtain ⟨C,hC,u⟩ := fixed_bm hE inv
  have col := fixed_columns (Transfer37.page_of_whole a) hC (NeZero.pos q) hh hn
    (u h hh) (u n hn) b hf.1 hf.2.1 hf.2.2
  obtain ⟨he,hs⟩ := incoming_constructed q
  intro i
  have nz : Fricke64.phase q b n ≠ 0 := Complex.exp_ne_zero _
  apply (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr nz) _).mp
  exact (col (seedEquiv q i)).congr (source_phase_ae19 he hs b hh hn f i)

#print axioms fixed_bm
#print axioms fixed_columns
#print axioms mixed_of_local

/-- Both signs, all positive frequencies and the original compact smooth tests. -/
theorem mixed (a : LockTrace60.expectedT) (b : Bool) {h n : ℕ} (hh : 0 < h) (hn : 0 < n)
    {f : ℝ → ℂ} (hf : FoldPairs.test f) :
    ∀ i, Integrable (sourceTerm b h n f (infinityW q) (frickeRows (infinityW q)) i) := by
  obtain ⟨E,hE,e⟩ := partial_fixed q
  exact mixed_of_local hE e a b hh hn hf

#print axioms mixed

attribute [local instance] Incident.fin
open R8.NoGap (sums mt)
open Z216.Fold.Print (realLine)

/-- At the identity matrix the actual incident axis can be integrated directly. -/
theorem axis (u : Topa24) (b : Bool) {h n : ℕ} (hh : 0 < h) (hn : 0 < n)
    {f : ℝ → ℂ} (hf : FoldPairs.test f) :
    (actualWaves q).axis b h n f =
    SeriesBridge.full b h n f (infinityW q) (frickeRows (infinityW q)) := by
  have hi := mixed (q:=q) (estimate24 u) b hh hn hf
  unfold Waves.axis SeriesBridge.full
  apply congrArg ((1/(4*Real.pi):ℂ) * ·)
  rw [← integral_finsetSum _ (fun i _ => hi i)]
  apply integral_congr_ae
  filter_upwards [ae_value hf b] with t ht
  change kernel151 b f t = Scalar208.kernel b f t at ht
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [actualWaves, mixWaves, Matrix.one_apply, sourceTerm, ht]

theorem waves (u : Topa24)
    (J : Incident q) (b : Bool) {h n : ℕ} (hh : 0 < h) (hn : 0 < n)
    {f : ℝ → ℂ} (hf : FoldPairs.test f) (j : J.ι) :
    Integrable (Page.wave J b h n f j) := by
  obtain ⟨e,he⟩ := J.matching
  apply (mixed (estimate24 u) b hh hn hf (e j)).congr
  filter_upwards [he j,ae_value hf b] with t ht hw
  change kernel151 b f t = Scalar208.kernel b f t at hw
  rw [Page.wave, (ht h (Int.natCast_ne_zero.mpr hh.ne')).1,
      (ht (Review101.idx b n) (idx_ne b hn)).2, hw]
  rfl

variable {f g F : ℝ → ℂ} {b : Bool} {c : ℂ} {h n : ℕ}
-- R5 FullLine, with direct absolute integrability.
theorem trunc_add (u : Topa24) (D : Article4.Pair q)
    (hh : 0 < h) (hn : 0 < n) (hf : FoldPairs.test f) (hg : FoldPairs.test g)
    (hF : FoldPairs.test F)
    (e : ∀ t : ℂ, t ≠ 0 ∨ b = true →
      transform b F 0 t = c * transform b f 0 t + transform b g 0 t)
    (a : ∀ k, holo F k = c * holo f k + holo g k) (j : ℕ) :
    truncation4 D.F D.K D.base b h n F j =
    c * truncation4 D.F D.K D.base b h n f j + truncation4 D.F D.K D.base b h n g j := by
  have w := fill hf hg hF e
  let L := infinityW q
  let R := frickeRows (infinityW q)
  let A := Set.Icc (-(j:ℝ)) (j:ℝ)
  have mw (i : ℕ) : Fricke64.wm q D.F b h n F i =
      c * Fricke64.wm q D.F b h n f i + Fricke64.wm q D.F b h n g i := by
    unfold Fricke64.wm
    rw [← kernel_eq hF, ← kernel_eq hf, ← kernel_eq hg,w]
    ring
  have kw (k : ℕ) (i : Fin (D.K.dim k)) : Fricke64.wk q D.F D.K h n F k i =
      c * Fricke64.wk q D.F D.K h n f k i + Fricke64.wk q D.F D.K h n g k i := by
    unfold Fricke64.wk
    rw [a]
    ring
  have ip {v : ℝ → ℂ} (hv : FoldPairs.test v) :
      IntegrableOn (T17Bridge74.density b h n v L R) A := by
    exact (SeriesBridge.integrate _ _ _ _ _ _
      (mixed (q:=q) (estimate24 u) b hh hn hv)).1.integrableOn
  have ie : (∫ t in A, T17Bridge74.density b h n F L R t) =
      c * (∫ t in A, T17Bridge74.density b h n f L R t) +
        ∫ t in A, T17Bridge74.density b h n g L R t := by
    rw [← integral_const_mul, ← integral_add ((ip hf).const_mul c) (ip hg)]
    apply integral_congr_ae
    apply ae_restrict_of_ae
    filter_upwards [ae_value hf b,ae_value hg b,ae_value hF b] with t h₁ h₂ h₃
    change kernel151 b f t = _ at h₁
    change kernel151 b g t = _ at h₂
    change kernel151 b F t = _ at h₃
    unfold T17Bridge74.density
    rw [← h₃,← h₂,← h₁,w]
    ring
  unfold truncation4
  dsimp only [A,L,R] at ie
  rw [ie]
  split <;> simp only [mw,kw,Finset.sum_add_distrib,← Finset.mul_sum] <;> ring
-- R8 Extend8 and Trace8, retaining the original tests and the two signs.
theorem conv_fixed (u : Topa24) (s : P39.Selected39)
    (D : Article4.Pair q) (b : Bool) {h n : ℕ} (hh : 0 < h) (hn : 0 < n)
    {f : ℝ → ℂ} (hf : FoldPairs.test f) :
    Tendsto (truncation4 D.F D.K D.base b h n f) atTop (𝓝 (mainValue D b h n f)) := by
  have frames := P39.frames_of_selected s
  have bands := P39.bands_of_pascadi39 frames (P39.all_bases s)
  have hi := mixed (q:=q) (estimate24 u) b hh hn hf
  obtain ⟨hm,hk⟩ := sums (estimate24 u) bands D.base D.ei D.ew D.hol
    b hf.1 hf.2.1 hf.2.2 hh hn
  unfold mainValue
  refine truncation4_limit D.base hm.hasSum hi ?_
  cases b
  · exact (hk rfl).hasSum
  · rfl

theorem lin_fixed (u : Topa24) (s : P39.Selected39)
    (D : Article4.Pair q)
    (hh : 0 < h) (hn : 0 < n) (hf : FoldPairs.test f) (hg : FoldPairs.test g)
    (hF : FoldPairs.test F)
    (e : ∀ t : ℂ, t ≠ 0 ∨ b = true →
      transform b F 0 t = c * transform b f 0 t + transform b g 0 t)
    (a : ∀ k, holo F k = c * holo f k + holo g k) :
    mainValue D b h n F = c * mainValue D b h n f + mainValue D b h n g := by
  have i := conv_fixed u s D b hh hn hf
  have j := conv_fixed u s D b hh hn hg
  apply tendsto_nhds_unique (conv_fixed u s D b hh hn hF)
  refine ((i.const_mul c).add j).congr' (Eventually.of_forall ?_)
  intro m
  exact (trunc_add u D hh hn hf hg hF e a m).symm

def ValidFixed (D : Article4.Pair q) (b : Bool) (h n : ℕ) (f : ℝ → ℂ) : Prop :=
  ∀ hf : FoldPairs.test f, deltaSide q b h n hf = mainValue D b h n f

section
variable (u : Topa24) (s : P39.Selected39) (D : Article4.Pair q)
variable (hh : 0 < h) (hn : 0 < n)
include u s D hh hn

theorem add_fixed (hf : FoldPairs.test f) (hg : FoldPairs.test g)
    (pf : ValidFixed D b h n f) (pg : ValidFixed D b h n g) : ValidFixed D b h n (f + g) := by
  intro ht
  trans deltaSide q b h n hf + deltaSide q b h n hg
  · exact B18.deltaSide_add q b h n hf hg
  rw [pf hf,pg hg]
  symm
  rw [← one_mul (mainValue _ _ _ _ f)]
  apply lin_fixed u s D hh hn hf hg ht
  · intro t he
    rw [one_mul]
    cases b
    · exact B15.transform_add hf hg (he.resolve_right (by decide))
    · exact B16.transform_true_add hf hg t
  · intro k
    rw [one_mul, B15.holo_add hf hg k]

theorem smul_fixed (c : ℂ) (hf : FoldPairs.test f)
    (pf : ValidFixed D b h n f) : ValidFixed D b h n (c • f) := by
  intro ht
  trans c * deltaSide q b h n hf
  · exact B18.deltaSide_smul q b h n c hf
  rw [pf hf]
  symm
  have step : ∀ a : ℂ, c * a = (c - 1) * a + a := fun a => by ring
  rw [step]
  apply lin_fixed u s D hh hn hf hf ht
  · intro t he
    rw [← step]
    cases b
    · exact B15.transform_smul f c (he.resolve_right (by decide))
    · exact B16.transform_true_smul c f t
  · intro k
    rw [← step, B15.holo_smul]
end

theorem piece_fixed (u : Topa24) (p : Page.One) (s : P39.Selected39)
    (D : Article4.Pair q) (b : Bool)
    (hh : 0 < h) (hn : 0 < n) (hf : FoldPairs.test f)
    {X : ℝ} (hX : 0 < X) (hw : tsupport f ⊆ Icc X (4*X)) :
    ValidFixed D b h n f := by
  let a := 3*X/4
  have ha : 0 < a := by unfold a; positivity
  have hU : B17.TestOn (Ioo a (8*a)) f := by
    refine ⟨hf, fun x hx => ?_⟩
    obtain ⟨hx1,hx2⟩ := hw hx
    unfold a
    exact ⟨by linarith,by linarith⟩
  refine B17.test_induction_on isOpen_Ioo (ValidFixed D b h n) ?_ ?_ ?_ hU
  · intro v hv htest
    obtain ⟨S,H,J,p0,read⟩ := p q b h n hh hn a ha v htest hv.1.2 hv.2
    have hi := waves u J b hh hn htest
    have eq := read (Page.unit J) hi _ _ (mt u s S p0 D b hh hn htest)
      (R7.D19.ht s S p0 D b hh hn htest)
    rw [Page.swap J b h n v hi,J.axis_eq b hh hn v,axis (q:=q) u b hh hn htest] at eq
    refine (delta_eq q b h n htest).trans ((Geometry17.finite_side q b h n htest).symm.trans ?_)
    cases b <;> exact eq
  · exact fun v w hv hw => add_fixed u s D hh hn hv.1 hw.1
  · exact fun c v hv => smul_fixed u s D hh hn c hv.1

theorem scalar_fixed (u : Topa24) (p : Page.One) (s : P39.Selected39)
    (D : Article4.Pair q) : 
    ∀ (b : Bool) (h n : ℕ), 0 < h → 0 < n → ∀ f, ∀ hf : FoldPairs.test f,
      Geometry17.finiteSide q b h n hf = mainValue D b h n f := by
  intro b h n hh hn f hf
  rw [← delta_eq q b h n hf]
  suffices ValidFixed D b h n f from this hf
  obtain ⟨a,ha,m,he⟩ := B14.exists_dyadic hf
  rw [he]
  let g := fun i : ℕ => B14.piece (2 ^ i * a) f
  have term (i : ℕ) : ValidFixed D b h n (g i) := by
    have pos : 0 < (2:ℝ)^i*a := by positivity
    exact piece_fixed u p s D b hh hn (B14.piece_test hf _) pos (B14.piece_window pos f)
  have step (r : ℕ) : FoldPairs.test (∑ i ∈ Finset.range (r + 1), g i) ∧
      ValidFixed D b h n (∑ i ∈ Finset.range (r + 1), g i) := by
    induction r with
    | zero =>
      rw [Finset.sum_range_succ,Finset.sum_range_zero,zero_add]
      exact ⟨B14.piece_test hf _, term 0⟩
    | succ r ih =>
      rw [Finset.sum_range_succ]
      have hg : FoldPairs.test (g (r+1)) := B14.piece_test hf _
      exact ⟨B14.test_add ih.1 hg, add_fixed u s D hh hn ih.1 hg ih.2 (term _)⟩
  exact (step m).2


#print axioms scalar_fixed
theorem equality (u : Topa24) (v : Page.One) (s : Sieve)
    (D : Article4.Pair q) (b : Bool) {h n : ℕ} (hh : 0 < h) (hn : 0 < n)
    {f : ℝ → ℂ} (hf : FoldPairs.test f) :
    kloostermanSide q 1 (fricke q (NeZero.pos q)) h (Review101.idx b n) f =
      mainValue D b h n f :=
  (Geometry17.finite_side q b h n hf).trans
    (scalar_fixed u v (selected (classical_large (unpack s))) D b h n hh hn f hf)

theorem concrete (u : Topa24) (v : Page.One) (s : Sieve) : Concrete23 := by
  intro q hq
  let L := classical_large (unpack s)
  let D := (R7.fixed L q).toPair
  refine ⟨D.F,D.K,D.base,infinityW q,frickeRows (infinityW q),D.ei,D.ew,D.hol,
    spatial_constructed q,?_⟩
  intro b h n hh hn f hf
  have r := selected L
  have bound := P39.bands_of_pascadi39 (P39.frames_of_selected r) (P39.all_bases r)
  obtain ⟨hm,hk⟩ := sums (estimate24 u) bound D.base D.ei D.ew D.hol b hf.1 hf.2.1 hf.2.2 hh hn
  have hi := mixed (q:=q) (estimate24 u) b hh hn hf
  have eq := equality u v s D b hh hn hf
  unfold mainValue at eq
  refine ⟨_,_,hm.hasSum,hi,?_,eq⟩
  cases b
  · exact (hk rfl).hasSum
  · rfl


theorem printed (u : Topa24) (v : Page.One) (s : Sieve) : Printed23 :=
  exact_residual.mpr (concrete u v s)

#print axioms equality
#print axioms concrete
#print axioms printed
end F06
end R9
end GoldbachBelowTwo.Hydra051.Independent
