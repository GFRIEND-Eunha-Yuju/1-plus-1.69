import ExactShift56
import PrimeRoot236
import ForumPrime40
import HeckeClosure48
import LawComplex57
import LawInt58

/-! R58. The (nonnegative) correspondence law suffices for holomorphic Hecke
closure, Petersson adjointness and a common basis. No individual row is
assumed to preserve the level domain. All slashes are the raw GL slashes. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxRecDepth 12000
noncomputable section
open scoped UpperHalfPlane MatrixGroups Classical ContDiff ComplexConjugate
open Filter Topology MeasureTheory GoldbachBelowTwo.V7Port.Spectral
open Review207.Budget.Fold.Journal Review207.Budget.Fold.Journal.Book
open Z216.Fold.Print.T17 Z216.Fold.Modes.Edge051 Review200.PrintedRaw Geo208.BookSieve
open Audit236 Geo208.BookSieve.Grid212 BesselPort214.Ord.T17Paper
open Z216.Fold.Print (realLine)
open GoldbachBelowTwo.Audit209.Budget (HeightDiagonals)
namespace GoldbachBelowTwo.Hydra051
open DirichletCharacter Audit217 Satake Window Paper39 FixedP WitnessMove
open Calibration Calibration.Split
open FoldPairs Transfer37
open Review207.Scalar216 (endpoint P26)
open Audit255.Paper12 (lhs)
open FoldPairs.EKBlock FoldPairs.ReadLine FoldPairs.RaySum Review208
open Bridge38
open Bridge39
open Bridge40
open Forum40 Bridge41
open Joint41
open Review207.Scalar216 (rate14)
open FoldPairs.ReadLine Review208 Bridge38 Bridge39 Bridge40 Forum40 Bridge41 Joint41
open GoldbachBelowTwo.Zhu
namespace HolLaw58
open Column51 Single49 Axis53 Shift56

/-- Projection from the actual fixed hypothesis of `Shift56.exact_shift56`. -/
theorem frames_of_fixed
    (fixed : ∀ d : ℝ, 0 < d → ∃ A B M P : ℝ, 0 < M ∧ 0 < P ∧
      ∀ z : ℕ, 1 ≤ z → ∃ (F : Maa) (K : HolData) (base : (table F K).BasisAt z),
        Band26 (mc17 base.discrete) (mW (table F K)) (rm17 (table F K) 1 false) z z M d ∧
        Band26 (hc17 (table F K)) (wh17 (table F K)) (rh17 (table F K) 1) z z P d ∧
        Joint41.Chart z F K ∧
        (∀ h : ℕ, 0 < h → ∀ Y : ℝ, 1 ≤ Y →
           let x := Audit236.point (mc17 base.discrete Y) (mW (table F K)) (rm17 (table F K) 1 false) h
           let y := Audit236.point (hc17 (table F K) Y) (wh17 (table F K)) (rh17 (table F K) 1) h
           x ≤ rhs27 A d Y z 1 z h ∧ y ≤ rhs27 B d Y z 1 z h ∧
           OldBlock z h (7/64) (Audit236.point (mc17 base.discrete Y) (mW (table F K)) (rm17 (table F K) 1 false)) ∧
           OldBlock z h 0 (Audit236.point (hc17 (table F K) Y) (wh17 (table F K)) (rh17 (table F K) 1))) ∧
        Expansion F 1 ∧ Expansion F (sigmaCusp z 1) ∧ Petersson (areaAt z) z K ∧
        ∀ b : Bool, ∀ f : ℝ → ℂ, ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ Set.Ioi 0 →
        ∀ h n : ℕ, 0 < h → 0 < n →
        Tendsto (fun j : ℕ => ((∑ i ∈ mc17 base.discrete (j:ℝ), mBook (table F K) z b h n f (realLine false f 0) i) +
          (if b then 0 else ∑ k ∈ below b j, ∑ i, hBook (table F K) z h n f k.val i)) +
          (1/(4*Real.pi):ℂ) * ∫ t in Set.Ioc (0:ℝ) (j:ℝ),
            FoldPairs.density z b h n t * Scalar208.kernel b f t) atTop (𝓝 (geom z b h n f)))
    : ∀ q : ℕ, 1 ≤ q → ∃ K : HolData, Petersson (areaAt q) q K := by
  intro q hq
  obtain ⟨_, _, _, _, _, _, levels⟩ := fixed 1 one_pos
  obtain ⟨_, K, _, _, _, _, _, _, _, hK, _⟩ := levels q hq
  exact ⟨K, hK⟩

/-- Same quantifier order as the separate Fhol argument, not an eigenvalue
    assertion about the original table. -/
def GoalH : Prop := ∀ q : ℕ, 1 ≤ q → ∃ K : HolData, Petersson (areaAt q) q K ∧
    ∀ k : Weights false, ∀ i, ∀ p : ℕ, p.Prime → p.Coprime q → ∃ c : ℂ,
      Forum40.doubleCoset k.val p (K.form k.val i) = c • K.form k.val i

theorem from_primes
    (frames : ∀ q : ℕ, 1 ≤ q → ∃ K : HolData, Petersson (areaAt q) q K)
    (laws : ∀ q : ℕ, 1 ≤ q → ∀ K : HolData, Petersson (areaAt q) q K →
      PrimeHol (areaAt q) q) : GoalH := by
  intro q hq
  obtain ⟨K, hK⟩ := frames q hq
  obtain ⟨L, hL, he⟩ := hK.diagonalize ((laws q hq K hK).laws hK)
  refine ⟨L, hL, ?_⟩
  intro k i p hp hc
  obtain ⟨a, ha⟩ := he k i
  exact (Forum40.line_iff (k := k.val) (f := L.form k.val i) hp hc).mp ⟨a p, ha p hp.pos hc⟩

open scoped ModularForm
open UpperHalfPlane (petersson)

abbrev Gamma (q : ℕ) : Subgroup (GL (Fin 2) ℝ) :=
  ((CongruenceSubgroup.Gamma0 q : Subgroup SL(2, ℤ)) : Subgroup (GL (Fin 2) ℝ))

/-- Geometric input, uniform in the weight. `law` concerns only measurable
nonnegative functions, with no integrability or adjointness assumptions. -/
structure Sheets (q p : ℕ) where
  M : Hecke57.Slot p → GL (Fin 2) ℝ
  pack : ∀ (k : ℤ) (f : ℍ → ℂ), Forum40.doubleCoset k p f =
    (((p : ℝ) ^ (1 - (k : ℝ)/2) : ℝ) : ℂ) • ∑ i, (f ∣[k] M i)
  perm : ∀ γ ∈ Gamma q, ∃ e : Equiv.Perm (Hecke57.Slot p), ∀ i,
    ∃ δ ∈ Gamma q, M i * γ = δ * M (e i)
  Z : GL (Fin 2) ℝ
  zdet : Z.det.val = (p : ℝ) * p
  zact : ∀ z : ℍ, Z • z = z
  zden : ∀ z : ℍ, UpperHalfPlane.denom Z z = ((p : ℝ) : ℂ)
  mdet : ∀ i, (M i).det.val = (p : ℝ)
  law : Hecke57.Law q (areaAt q) M Z

variable {q p : ℕ} {k : ℤ} {f : ℍ → ℂ}

private theorem inv_slash (hf : IsHoloCuspForm q k f) (γ : GL (Fin 2) ℝ)
    (hγ : γ ∈ Gamma q) : (f ∣[k] γ) = f := by
  obtain ⟨F, rfl⟩ := hf
  exact F.slash_action_eq' γ hγ

/-- No bound at a cusp is needed: integrability of the diagonal follows from
    the isometry on the original complete frame, including the zero vector. -/
theorem frame_int {K : HolData} (hK : Petersson (areaAt q) q K) (w : Weights false)
    (hf : IsHoloCuspForm q w.val f) : Integrable (petersson w.val f f) (areaAt q) := by
  obtain ⟨x, rfl⟩ := (hK w).model.onto f hf
  by_contra h
  have e := (hK w).isometry x x
  rw [integral_undef h] at e
  have hx := (inner_self_eq_zero (𝕜 := ℂ)).mp e.symm
  have hz : petersson (w.val : ℤ) (0 : ℍ → ℂ) 0 = (0 : ℍ → ℂ) := by
    funext z
    simp [petersson]
  rw [hx, map_zero, hz] at h
  exact h (integrable_zero ℍ ℂ (areaAt q))

private theorem mixed {μ : Measure ℍ} {u v : ℍ → ℂ} (hu : Continuous u) (hv : Continuous v)
    (huu : Integrable (petersson k u u) μ) (hvv : Integrable (petersson k v v) μ) :
    Integrable (petersson k u v) μ := by
  refine (huu.norm.add hvv.norm).mono'
    (UpperHalfPlane.petersson_continuous _ hu hv).aestronglyMeasurable ?_
  filter_upwards with z
  simp only [Pi.add_apply, petersson, norm_mul, RCLike.norm_conj]
  rw [← add_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  nlinarith [sq_nonneg (‖u z‖ - ‖v z‖), sq_nonneg (‖u z‖), sq_nonneg (‖v z‖)]

private theorem cont_slash (hf : Continuous f) (k : ℤ) (M : GL (Fin 2) ℝ) :
    Continuous (f ∣[k] M) := by
  rw [ModularForm.slash_def]
  refine Continuous.mul (Continuous.mul ?_ continuous_const)
    (UpperHalfPlane.mdifferentiable_denom_zpow M (-k)).continuous
  exact (UpperHalfPlane.σ M).continuous.comp (hf.comp (continuous_const_smul M))

namespace Sheets
variable (s : Sheets q p)

theorem raw (hp : p.Prime) (hc : p.Coprime q) (k : ℤ) :
    ∃ c : ℝ, ∀ u : ℍ → ℂ, heckeOp k q p u = (c : ℂ) • ∑ i, (u ∣[k] s.M i) := by
  refine ⟨(p : ℝ) ^ (-(1 : ℝ)/2) * (p : ℝ) ^ (1 - (k : ℝ)/2), fun u => ?_⟩
  rw [Forum40.normalized hp hc, s.pack, smul_smul, Complex.ofReal_mul]

include s in
/-- Right multiplication permutes the *sum*, not its individual terms. -/
theorem closed [NeZero q] (hp : p.Prime) (hc : p.Coprime q) (hf : IsHoloCuspForm q k f) :
    IsHoloCuspForm q k (heckeOp k q p f) := by
  apply HeckeClosure48.hol_of_slash hf
  intro γ hγ
  obtain ⟨e, he⟩ := s.perm γ hγ
  obtain ⟨c, hc'⟩ := s.raw hp hc k
  rw [hc' f, ModularForm.smul_slash, UpperHalfPlane.σ_ofReal, SlashAction.sum_slash]
  apply congrArg (fun u : ℍ → ℂ => (c : ℂ) • u)
  refine Eq.trans ?_ (Equiv.sum_comp e (fun i => f ∣[k] s.M i))
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨δ, hd, hδ⟩ := he i
  rw [← SlashAction.slash_mul, hδ, SlashAction.slash_mul, inv_slash hf δ hd]

/-- The raw slash by pI contributes exactly the determinant factor of the
    two-slot Petersson covariance. -/
theorem center (hp : p.Prime) (k : ℤ) (u : ℍ → ℂ) :
    (u ∣[k] s.Z) = (((p : ℝ) : ℂ) ^ (k-2)) • u := by
  have h : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hZ : 0 < s.Z.det.val := by rw [s.zdet]; exact mul_pos h h
  have hn : ((p : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h.ne'
  have he : (((p : ℝ) : ℂ) * ((p : ℝ) : ℂ)) ^ (k-1) * ((p : ℝ) : ℂ) ^ (-k) =
      ((p : ℝ) : ℂ) ^ (k-2) := by
    rw [mul_zpow, ← zpow_add₀ hn, ← zpow_add₀ hn, show k-1+(k-1) + -k = k-2 by omega]
  funext z
  rw [ModularForm.slash_apply, s.zact, UpperHalfPlane.σ, ite_eq_left hZ,
    ContinuousAlgEquiv.refl_apply, s.zdet, abs_of_pos (mul_pos h h), Complex.ofReal_mul,
    s.zden z, mul_assoc, he, Pi.smul_apply, smul_eq_mul, mul_comm]

private theorem mem_Gamma (γ : Hecke57.GG q) : (γ.val : GL (Fin 2) ℝ) ∈ Gamma q :=
  ⟨γ.val, γ.property, rfl⟩

/-- Covariance first by the determinant-p slot and then by the integral
matrix. The latter step uses exactly the SL-action occurring in `Law`. -/
private theorem cov (hp : p.Prime) (i : Hecke57.Slot p) (γ : Hecke57.GG q)
    (k : ℤ) (u v : ℍ → ℂ) (z : ℍ) :
    petersson k (u ∣[k] ((γ.val : GL (Fin 2) ℝ) * s.M i))
      (v ∣[k] ((γ.val : GL (Fin 2) ℝ) * s.M i)) z =
      ((p : ℝ) : ℂ) ^ (k-2) * petersson k u v (γ.val • (s.M i • z)) := by
  have h : 0 < (s.M i).det.val := by rw [s.mdet]; exact_mod_cast hp.pos
  rw [SlashAction.slash_mul, SlashAction.slash_mul, UpperHalfPlane.petersson_slash,
    UpperHalfPlane.σ, ite_eq_left h, ContinuousAlgEquiv.refl_apply, abs_of_pos h, s.mdet,
    ← ModularForm.SL_slash, ← ModularForm.SL_slash, UpperHalfPlane.petersson_slash_SL]

private theorem pull (hf : IsHoloCuspForm q k f) (i : Hecke57.Slot p) (γ : Hecke57.GG q) :
    (f ∣[k] ((γ.val : GL (Fin 2) ℝ) * s.M i)) = (f ∣[k] s.M i) := by
  rw [SlashAction.slash_mul, inv_slash hf _ (mem_Gamma γ)]

variable {g : ℍ → ℂ}

/-- Pointwise adjoint kernel on every return edge, before integration. The
factor on the second slot contributed by the center cancels covariance. -/
theorem reverse_kernel (hp : p.Prime) (hf : IsHoloCuspForm q k f)
    (hg : IsHoloCuspForm q k g) (i j : Hecke57.Slot p) (γ δ : Hecke57.GG q)
    (edge : s.M j * ((γ.val : GL (Fin 2) ℝ) * s.M i) = (δ.val : GL (Fin 2) ℝ) * s.Z)
    (z : ℍ) : petersson k (f ∣[k] s.M i) g z =
      petersson k f (g ∣[k] s.M j) (γ.val • (s.M i • z)) := by
  have hb : ((g ∣[k] s.M j) ∣[k] ((γ.val : GL (Fin 2) ℝ) * s.M i)) =
      (((p : ℝ) : ℂ) ^ (k-2)) • g := by
    rw [← SlashAction.slash_mul, edge, SlashAction.slash_mul,
      inv_slash hg _ (mem_Gamma δ), s.center hp]
  have h : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have e := s.cov hp i γ k f (g ∣[k] s.M j) z
  rw [hb, s.pull hf i γ] at e
  apply mul_left_cancel₀ (zpow_ne_zero (k-2) (Complex.ofReal_ne_zero.mpr h.ne'))
  rw [← e]
  simp only [petersson, Pi.smul_apply, smul_eq_mul]
  ring

private theorem cont (hf : IsHoloCuspForm q k f) : Continuous f := by
  obtain ⟨F, rfl⟩ := hf
  exact ModularFormClass.continuous F

/-- Apply `Law.int` to diagonal squares: the target is the same multiple
of the original diagonal in every slot, not a sum over unknown cut domains. -/
theorem square_int (hp : p.Prime) (hf : IsHoloCuspForm q k f)
    (hi : Integrable (petersson k f f) (areaAt q)) :
    ∀ i, Integrable (petersson k (f ∣[k] s.M i) (f ∣[k] s.M i)) (areaAt q) := by
  have hc := cont hf
  have hu (i) := cont_slash hc k (s.M i)
  refine s.law.int (fun i => petersson k (f ∣[k] s.M i) (f ∣[k] s.M i))
    (fun _ z => ((p : ℝ) : ℂ) ^ (k-2) * petersson k f f z)
    (fun i => (UpperHalfPlane.petersson_continuous k (hu i) (hu i)).measurable)
    (fun _ => (continuous_const.mul (UpperHalfPlane.petersson_continuous k hc hc)).measurable)
    (fun _ => hi.const_mul _) ?_
  intro i j γ δ _ z
  have e := s.cov hp i γ k f f z
  rw [s.pull hf i γ] at e
  exact congrArg norm e

/-- Both cross terms are absolutely integrable, even before summation. -/
theorem branch_int (hp : p.Prime) (hf : IsHoloCuspForm q k f) (hg : IsHoloCuspForm q k g)
    (hi : Integrable (petersson k f f) (areaAt q))
    (hj : Integrable (petersson k g g) (areaAt q)) (i : Hecke57.Slot p) :
    Integrable (petersson k (f ∣[k] s.M i) g) (areaAt q) ∧
    Integrable (petersson k f (g ∣[k] s.M i)) (areaAt q) :=
  ⟨mixed (cont_slash (cont hf) k _) (cont hg) (s.square_int hp hf hi i) hj,
   mixed (cont hf) (cont_slash (cont hg) k _) hi (s.square_int hp hg hj i)⟩

/-- The complex law applies only after establishing slotwise integrability. -/
theorem raw_adjoint (hp : p.Prime) (w : ℕ) (hf : IsHoloCuspForm q w f)
    (hg : IsHoloCuspForm q w g) (hi : Integrable (petersson w f f) (areaAt q))
    (hj : Integrable (petersson w g g) (areaAt q)) :
    holInner (areaAt q) w (∑ i, (f ∣[(w : ℤ)] s.M i)) g =
      holInner (areaAt q) w f (∑ i, (g ∣[(w : ℤ)] s.M i)) := by
  let F := fun i => petersson w (f ∣[(w : ℤ)] s.M i) g
  let G := fun i => petersson w f (g ∣[(w : ℤ)] s.M i)
  have iF (i) : Integrable (F i) (areaAt q) := (s.branch_int hp hf hg hi hj i).1
  have iG (i) : Integrable (G i) (areaAt q) := (s.branch_int hp hf hg hi hj i).2
  have left (z : ℍ) : petersson w (∑ i, (f ∣[(w : ℤ)] s.M i)) g z = ∑ i, F i z := by
    simp only [F, petersson, Finset.sum_apply, map_sum, Finset.sum_mul]
  have right (z : ℍ) : petersson w f (∑ i, (g ∣[(w : ℤ)] s.M i)) z = ∑ i, G i z := by
    simp only [G, petersson, Finset.sum_apply, Finset.mul_sum, Finset.sum_mul]
  unfold holInner
  simp_rw [left, right]
  rw [integral_finsetSum _ (f := F) (fun i _ => iF i),
    integral_finsetSum _ (f := G) (fun i _ => iG i)]
  exact s.law.integral F G
    (fun i => (UpperHalfPlane.petersson_continuous _ (cont_slash (cont hf) _ (s.M i))
      (cont hg)).measurable)
    (fun i => (UpperHalfPlane.petersson_continuous _ (cont hf)
      (cont_slash (cont hg) _ (s.M i))).measurable)
    iF iG (s.reverse_kernel hp hf hg)

private theorem scale_left (μ : Measure ℍ) (w : ℕ) (c : ℝ) (u v : ℍ → ℂ) :
    holInner μ w ((c : ℂ) • u) v = (c : ℂ) * holInner μ w u v := by
  unfold holInner
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  simp only [petersson, Pi.smul_apply, smul_eq_mul, map_mul, Complex.conj_ofReal, mul_assoc]

private theorem scale_right (μ : Measure ℍ) (w : ℕ) (c : ℝ) (u v : ℍ → ℂ) :
    holInner μ w u ((c : ℂ) • v) = (c : ℂ) * holInner μ w u v := by
  unfold holInner
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  simp only [petersson, Pi.smul_apply, smul_eq_mul]
  ring

include s in
/-- Actual two-function adjointness for the normalized operator. -/
theorem adjoint (hp : p.Prime) (hc : p.Coprime q) (w : ℕ) (hf : IsHoloCuspForm q w f)
    (hg : IsHoloCuspForm q w g) (hi : Integrable (petersson w f f) (areaAt q))
    (hj : Integrable (petersson w g g) (areaAt q)) :
    holInner (areaAt q) w (heckeOp w q p f) g = holInner (areaAt q) w f (heckeOp w q p g) := by
  obtain ⟨c, he⟩ := s.raw hp hc w
  rw [he f, he g, scale_left, scale_right, s.raw_adjoint hp w hf hg hi hj]

include s in
theorem diagonal (hp : p.Prime) (hc : p.Coprime q) (w : ℕ) (hf : IsHoloCuspForm q w f)
    (hi : Integrable (petersson w f f) (areaAt q)) :
    conj (holInner (areaAt q) w (heckeOp w q p f) f) =
      holInner (areaAt q) w (heckeOp w q p f) f := by
  conv_lhs => rw [s.adjoint hp hc w hf hf hi hi]
  unfold holInner
  rw [← integral_conj]
  exact integral_congr_ae (Filter.Eventually.of_forall fun z =>
    (UpperHalfPlane.petersson_symm w f (heckeOp w q p f) z).symm)
end Sheets

/-- No extra analytic hypotheses. What remains is the geometric
    certificate at each level and good prime (independent of weight). -/
theorem prime_of_sheets (hq : 1 ≤ q) {K : HolData} (hK : Petersson (areaAt q) q K)
    (geom : ∀ p : ℕ, p.Prime → p.Coprime q → Nonempty (Sheets q p)) :
    PrimeHol (areaAt q) q := by
  let : NeZero q := ⟨Nat.ne_of_gt hq⟩
  intro w
  constructor
  · intro p hp hc u hu
    obtain ⟨s⟩ := geom p hp hc
    exact s.closed hp hc hu
  · intro p hp hc u hu
    obtain ⟨s⟩ := geom p hp hc
    exact s.diagonal hp hc w.val hu (frame_int hK w hu)

/-- On the original frame all good indices are closed, adjoint and commuting.
No separate integrability assumption remains in this interface. -/
theorem laws_of_sheets (hq : 1 ≤ q) {K : HolData} (hK : Petersson (areaAt q) q K)
    (geom : ∀ p : ℕ, p.Prime → p.Coprime q → Nonempty (Sheets q p)) :
    HolLaws (areaAt q) q :=
  (prime_of_sheets hq hK geom).laws hK

/-- Apply to `frames_of_fixed fixed`; the result unfolds to the literal Fhol. -/
theorem fhol_of_sheets
    (frames : ∀ q : ℕ, 1 ≤ q → ∃ K : HolData, Petersson (areaAt q) q K)
    (geom : ∀ q : ℕ, 1 ≤ q → ∀ p : ℕ, p.Prime → p.Coprime q → Nonempty (Sheets q p)) :
    GoalH :=
  from_primes frames (fun q hq _ hK => prime_of_sheets hq hK (geom q hq))

#print axioms frames_of_fixed
#print axioms from_primes
#print axioms frame_int
#print axioms Sheets.closed
#print axioms Sheets.center
#print axioms Sheets.reverse_kernel
#print axioms Sheets.branch_int
#print axioms Sheets.square_int
#print axioms Sheets.raw_adjoint
#print axioms Sheets.adjoint
#print axioms Sheets.diagonal
#print axioms prime_of_sheets
#print axioms laws_of_sheets
#print axioms fhol_of_sheets
end HolLaw58
end GoldbachBelowTwo.Hydra051
