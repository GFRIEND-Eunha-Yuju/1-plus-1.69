import Forum11
import H13
import H18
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
namespace R12
open R9 R10 R11
open R7 R7.Published
open R6 R6.Sources R6.Page Article4 Article5 FullTest

namespace I07
open MaaAux57 CongruenceSubgroup
variable {p q : ℕ} {κ : ℂ} {f : ℍ → ℂ}

theorem branch_eq_hecke (hp : p.Prime) (hd : p ∣ q) :
    R11.Pull.branch q p hp.pos f = heckeOp 0 q p f := by
  funext w
  rw [H13.hecke_bad hp hd]
  simp only [R11.Pull.branch, hd, ite_true, add_zero, H05.U, H13.upper_smul]
  refine congrArg ((Real.sqrt p : ℂ)⁻¹ * ·) (Finset.sum_congr rfl fun b _ ↦ congrArg f ?_)
  apply UpperHalfPlane.ext
  rw [H05.branch_coe, coe_affine Nat.one_pos hp.pos]
  simp

-- Local chart identities adapted from the private lemmas of MaaAux57.lean:402–445.
-- The matrix factorization itself is MaaAux57.normal_form.
private def frac (N : Mat) (z : ℂ) : ℂ :=
  ((N 0 0:ℂ)*z + N 0 1) / ((N 1 0:ℂ)*z + N 1 1)

private theorem frac_comp (A B : Mat) (z : ℍ) (hb : B.det ≠ 0) :
    frac (A * B) (z:ℂ) = frac A (frac B (z:ℂ)) := by
  have hn : (B 1 0:ℂ)*(z:ℂ) + B 1 1 ≠ 0 := by
    intro he
    have hi : (B 1 0:ℝ)*z.im = 0 := by simpa [Complex.mul_im] using congrArg Complex.im he
    have hc : B 1 0 = 0 := by exact_mod_cast (mul_eq_zero.mp hi).resolve_right z.im_pos.ne'
    have hd : B 1 1 = 0 := by simpa [hc] using he
    exact hb (by simp [Matrix.det_fin_two,hc,hd])
  unfold frac
  rw [mul_div_assoc',mul_div_assoc',div_add' _ _ _ hn,div_add' _ _ _ hn,
    div_div_div_cancel_right₀ hn]
  congr 1 <;> simp only [Matrix.mul_apply, Fin.sum_univ_two,Int.cast_add,Int.cast_mul] <;> ring

private theorem frac_sl (γ : SL(2,ℤ)) (z : ℍ) : ((γ • z : ℍ) : ℂ) = frac γ.val (z:ℂ) := by
  rw [UpperHalfPlane.coe_specialLinearGroup_apply (R := ℤ)]
  simp [frac]

private theorem frac_rep (hp : p.Prime) (i : Slot p) (z : ℍ) :
    (sheet p i z : ℂ) = frac (rep p i) (z:ℂ) := by
  cases i <;> simp [sheet,rep,frac,coe_affine hp.pos Nat.one_pos,coe_affine Nat.one_pos hp.pos]

private theorem point_eq (hp : p.Prime) {i j : Slot p} {γ δ : SL(2,ℤ)}
    (he : rep p i * γ.val = δ.val * rep p j) (z : ℍ) :
    sheet p i (γ • z) = δ • sheet p j z := by
  apply UpperHalfPlane.ext
  rw [frac_rep hp,frac_sl γ,frac_sl δ, frac_rep hp,
    ← frac_comp _ γ.val z (by rw [γ.property]; exact one_ne_zero),he,
    frac_comp _ (rep p j) z (by rw [det_rep]; exact_mod_cast hp.ne_zero)]

private theorem sheet_chart {a d : ℕ} (ha : 0 < a) (hd : 0 < d) (b : ℕ)
    (x y : ℝ) (hy : 0 < y) :
    affineMap a b d (hpt x y hy) = hpt ((a:ℝ)/d*x+(b:ℝ)/d) ((a:ℝ)/d*y) (by positivity) := by
  apply UpperHalfPlane.ext
  rw [MaaLaplace48.coe_affineMap _ ⟨ha,hd⟩]
  simp [hpt, Complex.real_smul]
  ring


/-- After an arbitrary cusp change of chart the upper representative may land in
either slot. In both cases its slope times p is an integer. -/
private theorem upper_chart (hp : p.Prime) (i : Fin p) (γ : SL(2,ℤ))
    (y : ℝ) (hy : 0 < y) :
    ∃ (δ : SL(2,ℤ)) (v : ℝ) (hv : 0 < v) (c b : ℝ) (m : ℕ),
      c ≠ 0 ∧ c * p = (m : ℝ) ∧ ∀ x : ℝ,
        H13.upper p hp.pos i.val • (γ • hpt x y hy) = δ • hpt (c*x+b) v hv := by
  obtain ⟨j, δ, he⟩ := MaaAux57.normal_form hp (rep p (some i) * γ.val)
    (by rw [Matrix.det_mul, det_rep, γ.property, mul_one])
  have he' (z : ℍ) : H13.upper p hp.pos i.val • (γ • z) = δ • sheet p j z := by
    rw [H13.upper_smul]
    exact point_eq hp he z
  have hp0 := hp.pos
  cases j with
  | none =>
    refine ⟨δ, (p:ℝ)/1*y, by positivity, (p:ℝ)/1, 0, p*p, by positivity, by simp, fun x ↦ ?_⟩
    rw [he', sheet, sheet_chart hp.pos Nat.one_pos]
    simp
  | some b =>
    refine ⟨δ, 1/(p:ℝ)*y, by positivity, 1/(p:ℝ), (b.val:ℝ)/p, 1, by positivity, ?_, fun x ↦ ?_⟩
    · have hp' : (p : ℝ) ≠ 0 := by positivity
      rw [Nat.cast_one, one_div, inv_mul_cancel₀ hp']
    · rw [he', sheet, sheet_chart Nat.one_pos hp.pos]
      simp

/-- Each upper representative has zero integral over the long interval, without
requiring invariance of any individual summand. -/
theorem upper_strip (hp : p.Prime) (hf : IsMaassCuspForm q κ f) (i : Fin p)
    (γ : SL(2,ℤ)) (y : ℝ) (hy : 0 < y) :
    Continuous (fun x ↦ f (H13.upper p hp.pos i.val • (γ • hpt x y hy))) ∧
    ∫ x in (0 : ℝ)..((p : ℝ) * q), f (H13.upper p hp.pos i.val • (γ • hpt x y hy)) = 0 := by
  obtain ⟨δ, v, hv, c, b, m, hc, hm, he⟩ := upper_chart hp i γ y hy
  let U := fun t ↦ f (δ • hpt t v hv)
  have hu : Continuous U := (nice hf).cont.comp ((act_cont δ).comp
    (show Continuous (fun t ↦ hpt t v hv) by unfold hpt; fun_prop))
  simp_rw [he]
  exact ⟨hu.comp (by fun_prop : Continuous (fun x : ℝ ↦ c*x+b)),
    strip_zero hu (MaaAux57.chart_period hf.invariant δ v hv) (hf.cuspidal δ v hv) hc b m hm⟩

/-- Bad-prime cuspidality follows from invariance of the complete weighted sum. -/
theorem branch_cuspidal (hp : p.Prime) (hd : p ∣ q) (hf : IsMaassCuspForm q κ f)
    (hinv : ∀ γ ∈ Gamma0 q, ∀ w : ℍ,
      R11.Pull.branch q p hp.pos f (γ • w) = R11.Pull.branch q p hp.pos f w)
    (γ : SL(2,ℤ)) (y : ℝ) (hy : 0 < y) :
    ∫ x in (0 : ℝ)..(q : ℝ), R11.Pull.branch q p hp.pos f (γ • hpt x y hy) = 0 := by
  let V := fun (i : Fin p) (x : ℝ) ↦ f (H13.upper p hp.pos i.val • (γ • hpt x y hy))
  have each (i : Fin p) : Continuous (V i) ∧ ∫ x in (0 : ℝ)..((p : ℝ)*q), V i x = 0 :=
    upper_strip hp hf i γ y hy
  have pack (x : ℝ) : R11.Pull.branch q p hp.pos f (γ • hpt x y hy) =
      (Real.sqrt p : ℂ)⁻¹ * ∑ i : Fin p, V i x := by
    rw [branch_eq_hecke hp hd, H13.hecke_bad hp hd,
      ← Fin.sum_univ_eq_sum_range (fun b ↦ f (H13.upper p hp.pos b • (γ • hpt x y hy))) p]
  refine MaaAux57.shorten hp ?_ (MaaAux57.chart_period hinv γ y hy) ?_
  · simp_rw [pack]
    exact continuous_const.mul (continuous_finsetSum _ fun i _ ↦ (each i).1)
  · have hi (i : Fin p) (_ : i ∈ Finset.univ) :
        IntervalIntegrable (V i) volume 0 ((p : ℝ)*q) := (each i).1.intervalIntegrable _ _
    simp_rw [pack]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum hi,
      Finset.sum_eq_zero (fun i _ ↦ (each i).2), mul_zero]

/-- Transfer the two arithmetic fields to the weight-zero Hecke closure theorem. -/
theorem branch_maass (hp : p.Prime) (hd : p ∣ q) (hf : IsMaassCuspForm q κ f)
    (hinv : ∀ γ ∈ Gamma0 q, ∀ w : ℍ,
      R11.Pull.branch q p hp.pos f (γ • w) = R11.Pull.branch q p hp.pos f w) :
    IsMaassCuspForm q κ (R11.Pull.branch q p hp.pos f) := by
  rw [branch_eq_hecke hp hd, HeckeClosure48.maass_iff hf p, ← branch_eq_hecke hp hd]
  exact ⟨hinv, branch_cuspidal hp hd hf hinv⟩

#print axioms branch_eq_hecke
#print axioms upper_strip
#print axioms branch_cuspidal
#print axioms branch_maass
end I07
end R12
end GoldbachBelowTwo.Hydra051.Independent
