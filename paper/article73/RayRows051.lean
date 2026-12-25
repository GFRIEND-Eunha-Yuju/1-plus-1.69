import FoldTrace051
import CalibrationCleared051
import Coset208
/-! From the two large-real Mellin formulae and Fourier expansion to one-sided
    separation of actual functions.  We do not assume that the two frequency
    families jointly separate, or that any row has a parity. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4200000
set_option maxRecDepth 150000
noncomputable section
open scoped Classical ComplexConjugate UpperHalfPlane MatrixGroups
open Filter Topology GoldbachBelowTwo.V7Port.Spectral
namespace GoldbachBelowTwo.Hydra051.FoldPairs
open Calibration Calibration.Split
variable {z h n : ℕ} {b : Bool} {t : ℝ} {ι : Type}

/-- No eigenvalue equation is needed here. A horizontal function with zero
    low-height limit cannot be invariant under even one matrix moving infinity. -/
theorem horizontal_zero {w : ℍ → ℂ} {Z : ℝ → ℂ} (g : SL2R) (hc : ent g 1 0 ≠ 0)
    (inv : ∀ v : ℍ, w (g • v) = w v) (only : ∀ v : ℍ, w v = Z v.im)
    (low : Tendsto Z (𝓝 0) (𝓝 0)) : w = 0 := by
  funext v
  let a := ent g 1 0
  let d := ent g 1 1
  let u (x : ℝ) : ℍ := ⟨⟨(x-d)/a,v.im⟩,v.im_pos⟩
  have height (x : ℝ) : (g • u x : ℍ).im = v.im / (x*x + (a*v.im)*(a*v.im)) := by
    rw [Review208.height_action, Complex.normSq_apply]
    simp only [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
      Complex.ofReal_im,zero_mul,sub_zero,add_zero]
    change v.im / ((a*((x-d)/a)+d)*(a*((x-d)/a)+d)+(a*v.im)*(a*v.im)) = _
    have e : a*((x-d)/a)+d = x := by
      rw [mul_div_cancel₀ _ (show a ≠ 0 from hc),sub_add_cancel]
    rw [e]
  have ht : Tendsto (fun x : ℝ => x*x + (a*v.im)*(a*v.im)) atTop atTop := by
    apply tendsto_atTop_mono (f:=fun x : ℝ => x*x) (fun x => le_add_of_nonneg_right (mul_self_nonneg _))
    exact tendsto_id.atTop_mul_atTop₀ tendsto_id
  have hlim : Tendsto (fun _ : ℝ => w v) atTop (𝓝 0) := by
    apply (low.comp (ht.const_div_atTop v.im)).congr'
    refine Eventually.of_forall fun x => ?_
    change Z (v.im / (x*x+(a*v.im)*(a*v.im))) = w v
    rw [← height, ← only, inv, only, only v]
    rfl
  exact tendsto_nhds_unique tendsto_const_nhds hlim

theorem horizontal_gamma (hz : 0 < z) {w : ℍ → ℂ} {Z : ℝ → ℂ}
    (inv : ∀ g : SL2R, InGamma0 z g → ∀ v : ℍ, w (g • v) = w v)
    (only : ∀ v : ℍ, w v = Z v.im) (low : Tendsto Z (𝓝 0) (𝓝 0)) : w = 0 := by
  let g : SL2R := ⟨!![1,0;(z:ℝ),1],by simp [Matrix.det_fin_two]⟩
  have mem : InGamma0 z g := by
    refine ⟨!![1,0;(z:ℤ),1],?_,?_⟩
    · intro i j; fin_cases i <;> fin_cases j <;> simp [g,ent]
    · simp
  apply horizontal_zero g _ (inv g mem) only low
  change (z:ℝ) ≠ 0
  exact_mod_cast hz.ne'

/-- The two zero-mode coefficients are in height units, with any positive
    dilation already absorbed into them. -/
def dc (α β p r : ℂ) (y : ℝ) : ℂ := p * (y:ℂ)^α + r * (y:ℂ)^β

theorem small_dc {α β : ℂ} (ha : 0 < α.re) (hb : 0 < β.re) (p r : ℂ) :
    Tendsto (dc α β p r) (𝓝 0) (𝓝 0) := by
  have h0 {a : ℂ} (h : 0 < a.re) : Tendsto (fun y : ℝ => (y:ℂ)^a) (𝓝 0) (𝓝 0) := by
    have hn : a ≠ 0 := by intro e; simp [e] at h
    simpa only [Complex.ofReal_zero,Complex.zero_cpow hn] using
      (Complex.continuousAt_ofReal_cpow_const 0 a (Or.inl h)).tendsto
  unfold dc
  simpa only [mul_zero,add_zero] using ((h0 ha).const_mul p).add ((h0 hb).const_mul r)

/-- Large-real formulae, before dividing the two Mellin factors. The second
    twist is arbitrary, and there is no analytic condition on a quotient of
    Dirichlet series. The two coefficients p,r use ray height, not chart height. -/
def rayData (c : ℕ → ℂ) (α β : ℂ) : Prop :=
  ∃ (a d : ℕ → ℂ) (I J K L B : ℝ → ℂ) (M : ℝ) (p r : ℂ),
    AnalyticOnNhd ℝ I Set.univ ∧ AnalyticOnNhd ℝ J Set.univ ∧
    AnalyticOnNhd ℝ K Set.univ ∧ AnalyticOnNhd ℝ L Set.univ ∧
    (∃ C : ℝ, ∀ n : ℕ, n ≠ 0 → ‖a n‖ ≤ C * (n:ℝ)^M) ∧
    (∀ i : ℕ, ∃ v : ℂ, v ≠ 0 ∧ a (i+1) = v * c i) ∧
    ∀ᶠ x : ℝ in atTop, B x ≠ 0 ∧
      I x + J (-x) + remainder α β p r x = B x * G α β x * LSeries a x ∧
      K x - L (-x) = B x * (2*G α β (x+1)) * LSeries a x ∧
      J x + I (-x) + remainder α β p r x = B x * G α β x * LSeries d x ∧
      L x - K (-x) = B x * (2*G α β (x+1)) * LSeries d x

theorem rayData.zero {c : ℕ → ℂ} {α β : ℂ} (h : rayData c α β)
    (ha : 0 < α.re) (hb : 0 < β.re) : ∀ i, c i = 0 := by
  obtain ⟨a,d,I,J,K,L,B,M,p,r,hi,hj,hk,hl,hg,hw,form⟩ := h
  apply RayExpansion.vanish
  apply of_split (B:=fun x => B x * G α β x) p r ha hb hi hj hk hl hg hw
  filter_upwards [form,eventually_gt_atTop (max (-α.re) (-β.re))] with x e hx
  have gn : G α β x ≠ 0 := by
    intro eq
    exact (ratio hx).2 (by simp [A,eq])
  obtain ⟨ne,eu,ev,eu',ev'⟩ := e
  refine ⟨?_,?_,mul_ne_zero ne gn,eu⟩
  · rw [eu,ev,A]; field_simp
  · rw [eu',ev',A]; field_simp

/-- Expansion needed only for a vector annihilated by the negative columns.
    The nonzero-frequency kernel can depend on that vector. -/
def oneSided (z : ℕ) (w : ℍ → ℂ) : Prop :=
  (∀ g : SL2R, InGamma0 z g → ∀ v : ℍ, w (g • v) = w v) ∧
  ∃ (α β p r : ℂ) (c : ℕ → ℂ) (k : ℍ → ℕ → ℂ),
    0 < α.re ∧ 0 < β.re ∧ rayData c α β ∧
    ∀ v : ℍ, HasSum (fun i => c i * k v i) (w v - dc α β p r v.im)

theorem oneSided.zero (hz : 0 < z) {w : ℍ → ℂ} (h : oneSided z w) : w = 0 := by
  obtain ⟨inv,α,β,p,r,c,k,ha,hb,ray,expansion⟩ := h
  apply horizontal_gamma hz inv _ (small_dc ha hb p r)
  intro v
  apply sub_eq_zero.mp
  have e : HasSum (fun _ : ℕ => (0:ℂ)) (w v - dc α β p r v.im) :=
    (expansion v).congr_fun (by intro i; rw [ray.zero ha hb i,zero_mul])
  exact e.unique hasSum_zero

theorem rows_of_rays (hz : 0 < z) {L R : ℝ → ι → ℂ} {N : ℕ → ℝ → ι → ℂ}
    (W : Submodule ℂ (ℍ → ℂ)) (u : ι → W) (v : Both z → W)
    (P Q : Module.Dual ℂ W) (M : ℕ → Module.Dual ℂ W)
    (rays : ∀ w : W, (∀ j, M j w = 0) → oneSided z w.val)
    (xp : ∀ i, P (u i) = L t i) (xq : ∀ i, Q (u i) = R t i)
    (xm : ∀ j i, M j (u i) = N j t i)
    (yp : ∀ i, P (v i) = col z 1 h t i)
    (yq : ∀ i, Q (v i) = col z (GoldbachBelowTwo.Zhu.sigmaOne z) (Review101.idx b n) t i)
    (ym : ∀ j i, M j (v i) = col z 1 (Review101.idx true (j+1)) t i) :
    rowsAt z h n b L R N t := by
  exact ⟨W,u,v,P,Q,M,fun w hw => Subtype.ext ((rays w hw).zero hz),xp,xq,xm,yp,yq,ym⟩
end GoldbachBelowTwo.Hydra051.FoldPairs
