import I09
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

namespace I22
open scoped ModularForm
open Matrix.SpecialLinearGroup (mapGL)
open UpperHalfPlane (petersson)
variable {p q : ℕ} {k : ℤ} {f g : ℍ → ℂ}

private theorem level_slash (hf : IsHoloCuspForm q k f)
    (γ : SL(2, ℤ)) (hγ : γ ∈ CongruenceSubgroup.Gamma0 q) :
    (f ∣[k] (γ : GL (Fin 2) ℝ)) = f := by
  obtain ⟨F, rfl⟩ := hf
  exact F.slash_action_eq' _ ⟨γ, hγ, rfl⟩

/-- A trivial action of determinant one is central with scalar ±1.
Both signs are already in the level group. -/
theorem slash_of_trivial_action (hf : IsHoloCuspForm q k f) (A : GL (Fin 2) ℝ)
    (hd : A.val.det = 1) (ha : ∀ z : ℍ, A • z = z) : (f ∣[k] A) = f := by
  obtain ⟨r, hr⟩ := Matrix.GeneralLinearGroup.mem_center_iff_val_mem_range_scalar.mp
    (UpperHalfPlane.forall_smul_eq_self_iff_mem_center.mp ha)
  have hr2 : r ^ 2 = 1 := by simpa using (congrArg Matrix.det hr).trans hd
  rcases sq_eq_one_iff.mp hr2 with h | h
  · have he : A = 1 := Units.ext (by rw [← hr, h]; simp)
    rw [he, SlashAction.slash_one]
  · have he : A = ((-1 : SL(2, ℤ)) : GL (Fin 2) ℝ) := by
      apply Units.ext
      rw [← hr, h, map_neg, map_one]
      simp
    rw [he]
    apply level_slash hf
    rw [CongruenceSubgroup.Gamma0_mem]
    change ((-((1 : SL(2, ℤ)) 1 0) : ℤ) : ZMod q) = 0
    simp

theorem petersson_slash (A : SL2R) (k : ℤ) (f g : ℍ → ℂ) (z : ℍ) :
    petersson k (f ∣[k] mapGL ℝ A) (g ∣[k] mapGL ℝ A) z = petersson k f g (A • z) := by
  rw [UpperHalfPlane.petersson_slash]
  simp [UpperHalfPlane.σ]
  rfl

private theorem bounded (hq : 0 < q) (hf : IsHoloCuspForm q k f) :
    ∃ C, ∀ z : ℍ, ‖petersson k f f z‖ ≤ C := by
  let : NeZero q := ⟨hq.ne'⟩
  obtain ⟨F, rfl⟩ := hf
  exact CuspFormClass.petersson_bounded_left k _ F F

/-- The return map is required to invert the forward map only on the upper half-plane. -/
theorem paired_kernel (hf : IsHoloCuspForm q k f) (hg : IsHoloCuspForm q k g)
    (U V : SL2R) (γ δ : ↥(CongruenceSubgroup.Gamma0 q))
    (h : ∀ z : ℍ, δ.val • (V • (γ.val • (U • z))) = z) (z : ℍ) :
    petersson k (f ∣[k] mapGL ℝ U) g z =
      petersson k f (g ∣[k] mapGL ℝ V) (γ.val • (U • z)) := by
  let A := (δ.val : GL (Fin 2) ℝ) * mapGL ℝ V *
    ((γ.val : GL (Fin 2) ℝ) * mapGL ℝ U)
  have hd : A.val.det = 1 := by
    have hd' : A.det = 1 := by simp [A]
    rw [← Matrix.GeneralLinearGroup.val_det_apply, hd', Units.val_one]
  have ha : ∀ w : ℍ, A • w = w := by
    intro w
    simp only [A, mul_smul]
    exact h w
  have back := slash_of_trivial_action hg A hd ha
  simp only [A, SlashAction.slash_mul, level_slash hg δ.val δ.property] at back
  rw [← UpperHalfPlane.petersson_slash_SL, ModularForm.SL_slash, ModularForm.SL_slash,
    level_slash hf γ.val γ.property, ← petersson_slash, back]

private theorem cont (hf : IsHoloCuspForm q k f) : Continuous f := by
  obtain ⟨F, rfl⟩ := hf
  exact ModularFormClass.continuous F

private theorem cont_slash (hf : IsHoloCuspForm q k f) (A : SL2R) :
    Continuous (f ∣[k] mapGL ℝ A) := by
  obtain ⟨F, rfl⟩ := hf
  exact ModularFormClass.continuous (CuspForm.translate F (mapGL ℝ A))

private theorem diag_int (hq : 0 < q) (hf : IsHoloCuspForm q k f) (A : SL2R) :
    Integrable (petersson k (f ∣[k] mapGL ℝ A) (f ∣[k] mapGL ℝ A)) (areaAt q) := by
  let : IsFiniteMeasure (areaAt q) := R6.area_finite hq
  obtain ⟨C, hC⟩ := bounded hq hf
  refine (integrable_const C).mono'
    (UpperHalfPlane.petersson_continuous k (cont_slash hf A)
      (cont_slash hf A)).aestronglyMeasurable (Eventually.of_forall fun z ↦ ?_)
  rw [petersson_slash]
  exact hC _

/-- Both translates may be arbitrary real determinant-one matrices.
The diagonal bounds are pulled back pointwise, without changing the integration domain. -/
theorem mixed_int (hq : 0 < q) (hf : IsHoloCuspForm q k f) (hg : IsHoloCuspForm q k g)
    (A B : SL2R) :
    Integrable (petersson k (f ∣[k] mapGL ℝ A) (g ∣[k] mapGL ℝ B)) (areaAt q) := by
  refine ((diag_int hq hf A).norm.add (diag_int hq hg B).norm).mono'
    (UpperHalfPlane.petersson_continuous _ (cont_slash hf A)
      (cont_slash hg B)).aestronglyMeasurable ?_
  filter_upwards with z
  simp only [Pi.add_apply, petersson, norm_mul, RCLike.norm_conj]
  rw [← add_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  generalize ‖(f ∣[k] mapGL ℝ A) z‖ = a
  generalize ‖(g ∣[k] mapGL ℝ B) z‖ = b
  nlinarith [sq_nonneg (a - b), sq_nonneg a, sq_nonneg b]

private theorem int_left (hq : 0 < q) (hf : IsHoloCuspForm q k f)
    (hg : IsHoloCuspForm q k g) (A : SL2R) :
    Integrable (petersson k (f ∣[k] mapGL ℝ A) g) (areaAt q) := by
  simpa only [map_one, SlashAction.slash_one] using mixed_int hq hf hg A 1

private theorem int_right (hq : 0 < q) (hf : IsHoloCuspForm q k f)
    (hg : IsHoloCuspForm q k g) (B : SL2R) :
    Integrable (petersson k f (g ∣[k] mapGL ℝ B)) (areaAt q) := by
  simpa only [map_one, SlashAction.slash_one] using mixed_int hq hf hg 1 B

/-- Transfer each Petersson kernel along the permutation before summing the integrals. -/
theorem paired_integral (hq : 0 < q) (U V : Fin p → SL2R)
    (e : Equiv.Perm (Fin p × ↥(CongruenceSubgroup.Gamma0 q)))
    (h : ∀ t z, (e t).2.val • (V (e t).1 • (t.2.val • (U t.1 • z))) = (z : ℍ))
    (hf : IsHoloCuspForm q k f) (hg : IsHoloCuspForm q k g) :
    (∑ i, ∫ z, petersson k (f ∣[k] mapGL ℝ (U i)) g z ∂areaAt q) =
      ∑ i, ∫ z, petersson k f (g ∣[k] mapGL ℝ (V i)) z ∂areaAt q := by
  exact I09.paired_integral hq U V e h
    (fun i ↦ petersson k (f ∣[k] mapGL ℝ (U i)) g)
    (fun i ↦ petersson k f (g ∣[k] mapGL ℝ (V i)))
    (fun i ↦ (UpperHalfPlane.petersson_continuous k (cont_slash hf (U i)) (cont hg)).measurable)
    (fun i ↦ (UpperHalfPlane.petersson_continuous k (cont hf) (cont_slash hg (V i))).measurable)
    (fun i ↦ int_left hq hf hg (U i)) (fun i ↦ int_right hq hf hg (V i))
    (fun t ↦ paired_kernel hf hg _ _ t.2 (e t).2 (h t))

/-- Paired determinant-one families are adjoint for the Petersson pairing,
with no common scalar factor and no parity or primality restriction. -/
theorem paired_adjoint_raw (hq : 0 < q) (U V : Fin p → SL2R)
    (e : Equiv.Perm (Fin p × ↥(CongruenceSubgroup.Gamma0 q)))
    (h : ∀ t z, (e t).2.val • (V (e t).1 • (t.2.val • (U t.1 • z))) = (z : ℍ))
    (hf : IsHoloCuspForm q k f) (hg : IsHoloCuspForm q k g) :
    (∫ z, petersson k (∑ i, (f ∣[k] mapGL ℝ (U i))) g z ∂areaAt q) =
      ∫ z, petersson k f (∑ i, (g ∣[k] mapGL ℝ (V i))) z ∂areaAt q := by
  let F := fun i ↦ petersson k (f ∣[k] mapGL ℝ (U i)) g
  let G := fun i ↦ petersson k f (g ∣[k] mapGL ℝ (V i))
  have left (z : ℍ) : petersson k (∑ i, (f ∣[k] mapGL ℝ (U i))) g z = ∑ i, F i z := by
    simp only [F, petersson, Finset.sum_apply, map_sum, Finset.sum_mul]
  have right (z : ℍ) : petersson k f (∑ i, (g ∣[k] mapGL ℝ (V i))) z = ∑ i, G i z := by
    simp only [G, petersson, Finset.sum_apply, Finset.mul_sum, Finset.sum_mul]
  simp_rw [left, right]
  rw [integral_finsetSum _ (f := F) (fun i _ ↦ int_left hq hf hg (U i)),
    integral_finsetSum _ (f := G) (fun i _ ↦ int_right hq hf hg (V i))]
  exact paired_integral hq U V e h hf hg

/-- Journal notation for the paired identity, in particular for even holomorphic weights. -/
theorem paired_adjoint {w : ℕ} (hq : 0 < q) (U V : Fin p → SL2R)
    (e : Equiv.Perm (Fin p × ↥(CongruenceSubgroup.Gamma0 q)))
    (h : ∀ t z, (e t).2.val • (V (e t).1 • (t.2.val • (U t.1 • z))) = (z : ℍ))
    (hf : IsHoloCuspForm q w f) (hg : IsHoloCuspForm q w g) :
    (∫ z, petersson w (∑ i, slashH (U i) w f) g z ∂areaAt q) =
      ∫ z, petersson w f (∑ i, slashH (V i) w g) z ∂areaAt q := by
  have eq (A : SL2R) (u : ℍ → ℂ) : (u ∣[(w : ℤ)] mapGL ℝ A) = slashH A w u :=
    slash_as_translate u A w
  simpa only [eq] using paired_adjoint_raw hq U V e h hf hg

/-- The same real normalization, e.g. the bad-prime factor p^(-1/2), acts on both sides. -/
theorem paired_adjoint_scaled (c : ℝ) (hq : 0 < q) (U V : Fin p → SL2R)
    (e : Equiv.Perm (Fin p × ↥(CongruenceSubgroup.Gamma0 q)))
    (h : ∀ t z, (e t).2.val • (V (e t).1 • (t.2.val • (U t.1 • z))) = (z : ℍ))
    (hf : IsHoloCuspForm q k f) (hg : IsHoloCuspForm q k g) :
    (∫ z, petersson k ((c : ℂ) • ∑ i, (f ∣[k] mapGL ℝ (U i))) g z ∂areaAt q) =
      ∫ z, petersson k f ((c : ℂ) • ∑ i, (g ∣[k] mapGL ℝ (V i))) z ∂areaAt q := by
  have left (u : ℍ → ℂ) (z : ℍ) :
      petersson k ((c : ℂ) • u) g z = c * petersson k u g z := by
    simp only [petersson, Pi.smul_apply, smul_eq_mul, map_mul, Complex.conj_ofReal, mul_assoc]
  have right (v : ℍ → ℂ) (z : ℍ) :
      petersson k f ((c : ℂ) • v) z = c * petersson k f v z := by
    simp only [petersson, Pi.smul_apply, smul_eq_mul]
    ring
  simp_rw [left, right]
  rw [integral_const_mul, integral_const_mul, paired_adjoint_raw hq U V e h hf hg]

#print axioms slash_of_trivial_action
#print axioms petersson_slash
#print axioms paired_kernel
#print axioms mixed_int
#print axioms paired_integral
#print axioms paired_adjoint_raw
#print axioms paired_adjoint
#print axioms paired_adjoint_scaled

end I22
end R12
end GoldbachBelowTwo.Hydra051.Independent
