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

namespace I09
open scoped ENNReal

-- Exchange57.lean keeps these four definitions and proofs private.
-- Repeat them locally, unchanged, to pair distinct forward and reverse families.
/-- The two cuts impose `z ∈ D` and `a • z ∈ D`, respectively. -/
private def cell (D : Set ℍ) (a : GL (Fin 2) ℝ) (f : ℍ → ℝ≥0∞) (z : ℍ) : ℝ≥0∞ :=
  D.indicator (fun _ ↦ (1 : ℝ≥0∞)) (a • z) * D.indicator f z

private lemma measurable_cell {D : Set ℍ} (hd : MeasurableSet D) (a : GL (Fin 2) ℝ)
    {f : ℍ → ℝ≥0∞} (hf : Measurable f) : Measurable (cell D a f) := by
  have hχ : Measurable (D.indicator (fun _ ↦ (1 : ℝ≥0∞))) := measurable_const.indicator hd
  exact (hχ.comp (measurePreserving_smul a (volume : Measure ℍ)).measurable).mul (hf.indicator hd)

/-- Change variables on the whole plane, interchanging the cuts without boundary assumptions. -/
private lemma swap_cell {D : Set ℍ} (hd : MeasurableSet D) {a b : GL (Fin 2) ℝ}
    (hinv : ∀ z : ℍ, b • (a • z) = z) {f g : ℍ → ℝ≥0∞} (hg : Measurable g)
    (hx : ∀ z, f z = g (a • z)) :
    (∫⁻ z, cell D a f z) = ∫⁻ z, cell D b g z := by
  have hp := measurePreserving_smul a (volume : Measure ℍ)
  rw [← hp.lintegral_comp (measurable_cell hd b hg)]
  apply lintegral_congr
  intro z
  unfold cell
  rw [hinv z]
  by_cases hz : z ∈ D <;> by_cases ha : a • z ∈ D <;> simp [hz, ha, hx z]

/-- The row multiplicity is needed only almost everywhere, separately for each row. -/
private lemma sum_cells {I J : Type} [Fintype I] [Countable J] {D : Set ℍ}
    (hd : MeasurableSet D) (A : I × J → GL (Fin 2) ℝ)
    (hcount : ∀ i, ∀ᵐ z : ℍ, ∑' j, D.indicator (fun _ ↦ (1 : ℝ≥0∞)) (A (i, j) • z) = 2)
    (F : I → ℍ → ℝ≥0∞) (hf : ∀ i, Measurable (F i)) :
    (∑' t : I × J, ∫⁻ z, cell D (A t) (F t.1) z) = 2 * ∑ i, ∫⁻ z in D, F i z := by
  rw [tsum_prod', tsum_fintype, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← lintegral_tsum (f := fun j : J ↦ cell D (A (i, j)) (F i))
    (fun j ↦ (measurable_cell hd (A (i, j)) (hf i)).aemeasurable),
    ← lintegral_indicator hd (F i), ← lintegral_const_mul 2 ((hf i).indicator hd)]
  apply lintegral_congr_ae
  filter_upwards [hcount i] with z hz
  simp only [cell, ENNReal.tsum_mul_right, hz]

/-- Two families may have different rows. Each has multiplicity two, and the
permutation pairs the cells in the first family with those in the second. -/
theorem balance_pair {I J : Type} [Fintype I] [Countable J] {D : Set ℍ}
    (hd : MeasurableSet D) (A B : I × J → GL (Fin 2) ℝ) (e : Equiv.Perm (I × J))
    (hinv : ∀ t z, B (e t) • (A t • z) = (z : ℍ))
    (ha : ∀ i, ∀ᵐ z : ℍ, ∑' j, D.indicator (fun _ ↦ (1 : ℝ≥0∞)) (A (i, j) • z) = 2)
    (hb : ∀ i, ∀ᵐ z : ℍ, ∑' j, D.indicator (fun _ ↦ (1 : ℝ≥0∞)) (B (i, j) • z) = 2)
    (F G : I → ℍ → ℝ≥0∞) (hf : ∀ i, Measurable (F i)) (hg : ∀ i, Measurable (G i))
    (hx : ∀ t z, F t.1 z = G (e t).1 (A t • z)) :
    (∑ i, ∫⁻ z in D, F i z) = ∑ i, ∫⁻ z in D, G i z := by
  apply (ENNReal.mul_right_inj (show (2 : ℝ≥0∞) ≠ 0 from two_ne_zero) ENNReal.ofNat_ne_top).mp
  rw [← sum_cells hd A ha F hf, ← sum_cells hd B hb G hg]
  calc
    _ = ∑' t : I × J, ∫⁻ z, cell D (B (e t)) (G (e t).1) z :=
      tsum_congr fun t ↦ swap_cell hd (hinv t) (hg (e t).1) (hx t)
    _ = _ := e.tsum_eq (fun t ↦ ∫⁻ z, cell D (B t) (G t.1) z)

/-- LawOfPerm58 with separate forward and reverse rows and an inverse at action level. -/
theorem paired_lintegral {q : ℕ} {I : Type} [Fintype I] (hq : 0 < q)
    (U V : I → SL2R) (e : Equiv.Perm (I × ↥(CongruenceSubgroup.Gamma0 q)))
    (h : ∀ t z, (e t).2.val • (V (e t).1 • (t.2.val • (U t.1 • z))) = (z : ℍ))
    (F G : I → ℍ → ℝ≥0∞) (hf : ∀ i, Measurable (F i)) (hg : ∀ i, Measurable (G i))
    (hx : ∀ t z, F t.1 z = G (e t).1 (t.2.val • (U t.1 • z))) :
    (∑ i, ∫⁻ z, F i z ∂areaAt q) = ∑ i, ∫⁻ z, G i z ∂areaAt q := by
  have inj : Function.Injective (fun g : SL(2,ℤ) ↦ fun i j : Fin 2 ↦ g i j) := by
    intro a b hab
    ext i j
    exact congrFun (congrFun hab i) j
  let : Countable SL(2,ℤ) := inj.countable
  let D : Set ℍ := ⋃ a ∈ repsAt q, (fun w : ℍ ↦ a • w) '' ModularGroup.fd
  have hd : MeasurableSet D := by
    refine (repsAt q).measurableSet_biUnion fun a _ ↦ ?_
    exact (measurableEmbedding_const_smul (a : GL (Fin 2) ℝ)).measurableSet_image'
      ModularGroup.isClosed_fd.measurableSet
  let A (M : I → SL2R) (t : I × ↥(CongruenceSubgroup.Gamma0 q)) : GL (Fin 2) ℝ :=
    (t.2.val : GL (Fin 2) ℝ) * (M t.1 : GL (Fin 2) ℝ)
  have hc (M : I → SL2R) (i : I) : ∀ᵐ z : ℍ,
      ∑' γ : ↥(CongruenceSubgroup.Gamma0 q),
        D.indicator (fun _ ↦ (1 : ℝ≥0∞)) (A M (i, γ) • z) = 2 := by
    have ht := ReturnTwo57.two (repsAt_ok hq) Interior57.fd_ae
    simp only [A, mul_smul]
    exact (measurePreserving_smul (M i : GL (Fin 2) ℝ)
      (volume : Measure ℍ)).quasiMeasurePreserving.ae ht
  refine balance_pair hd (A U) (A V) e ?_ (hc U) (hc V) F G hf hg ?_
  · intro t z
    simp only [A, mul_smul]
    exact h t z
  · intro t z
    simp only [A, mul_smul]
    exact hx t z

/-- Transfer the paired nonnegative law coordinate by coordinate, as in LawComplex57. -/
theorem paired_integral {q : ℕ} {I : Type} [Fintype I] (hq : 0 < q)
    (U V : I → SL2R) (e : Equiv.Perm (I × ↥(CongruenceSubgroup.Gamma0 q)))
    (h : ∀ t z, (e t).2.val • (V (e t).1 • (t.2.val • (U t.1 • z))) = (z : ℍ))
    (F G : I → ℍ → ℂ) (hf : ∀ i, Measurable (F i)) (hg : ∀ i, Measurable (G i))
    (hfi : ∀ i, Integrable (F i) (areaAt q)) (hgi : ∀ i, Integrable (G i) (areaAt q))
    (hx : ∀ t z, F t.1 z = G (e t).1 (t.2.val • (U t.1 • z))) :
    (∑ i, ∫ z, F i z ∂areaAt q) = ∑ i, ∫ z, G i z ∂areaAt q := by
  let pos (ℓ : ℂ →L[ℝ] ℝ) (H : I → ℍ → ℂ) : ℝ≥0∞ :=
    ∑ i, ∫⁻ z, ENNReal.ofReal (ℓ (H i z)) ∂areaAt q
  have keep (ℓ : ℂ →L[ℝ] ℝ) : pos ℓ F = pos ℓ G := by
    refine paired_lintegral hq U V e h
      (fun i z ↦ ENNReal.ofReal (ℓ (F i z))) (fun i z ↦ ENNReal.ofReal (ℓ (G i z)))
      (fun i ↦ (ℓ.continuous.measurable.comp (hf i)).ennreal_ofReal)
      (fun i ↦ (ℓ.continuous.measurable.comp (hg i)).ennreal_ofReal) ?_
    intro t z
    rw [hx t z]
  have split (ℓ : ℂ →L[ℝ] ℝ) (H : I → ℍ → ℂ) (hH : ∀ i, Integrable (H i) (areaAt q)) :
      ℓ (∑ i, ∫ z, H i z ∂areaAt q) = (pos ℓ H).toReal - (pos (-ℓ) H).toReal := by
    -- Finiteness is needed before distributing `toReal` over the slot sums.
    have fin (k : ℂ →L[ℝ] ℝ) (i : I) :
        (∫⁻ z, ENNReal.ofReal (k (H i z)) ∂areaAt q) ≠ ⊤ :=
      (lt_of_le_of_lt (lintegral_ofReal_le_lintegral_eNorm (fun z ↦ k (H i z)))
        (k.integrable_comp (hH i)).hasFiniteIntegral).ne
    unfold pos
    rw [map_sum, ENNReal.toReal_sum (fun i _ ↦ fin ℓ i),
      ENNReal.toReal_sum (fun i _ ↦ fin (-ℓ) i), ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← ℓ.integral_comp_comm (hH i)]
    exact integral_eq_lintegral_pos_part_sub_lintegral_neg_part (ℓ.integrable_comp (hH i))
  have coord (ℓ : ℂ →L[ℝ] ℝ) : ℓ (∑ i, ∫ z, F i z ∂areaAt q) = ℓ (∑ i, ∫ z, G i z ∂areaAt q) := by
    rw [split ℓ F hfi, split ℓ G hgi, keep ℓ, keep (-ℓ)]
  exact Complex.ext (coord Complex.reCLM) (coord Complex.imCLM)

/-- The two unnormalised sums are adjoint on bounded continuous invariant functions. -/
theorem paired_adjoint {q p : ℕ} (hq : 0 < q) (U V : Fin p → SL2R)
    (e : Equiv.Perm (Fin p × ↥(CongruenceSubgroup.Gamma0 q)))
    (h : ∀ t z, (e t).2.val • (V (e t).1 • (t.2.val • (U t.1 • z))) = (z : ℍ))
    (f g : ℍ → ℂ) (hf : Nice f) (hg : Nice g) (if' : R6.Invar q f) (ig : R6.Invar q g) :
    (∫ z, (∑ i, f (U i • z)) * conj (g z) ∂areaAt q) =
      ∫ z, f z * conj (∑ i, g (V i • z)) ∂areaAt q := by
  let F := fun (i : Fin p) (z : ℍ) ↦ f (U i • z) * conj (g z)
  let G := fun (i : Fin p) (z : ℍ) ↦ f z * conj (g (V i • z))
  have nf (i) : Nice (fun z ↦ f (U i • z)) := MaaLaw58.nice_slot (U i) hf
  have ng (i) : Nice (fun z ↦ g (V i • z)) := MaaLaw58.nice_slot (V i) hg
  have iF (i) : Integrable (F i) (areaAt q) := PairArea58.int hq (nf i) hg
  have iG (i) : Integrable (G i) (areaAt q) := PairArea58.int hq hf (ng i)
  have left (z : ℍ) : (∑ i, f (U i • z)) * conj (g z) = ∑ i, F i z := by
    rw [Finset.sum_mul]
  have right (z : ℍ) : f z * conj (∑ i, g (V i • z)) = ∑ i, G i z := by
    rw [map_sum, Finset.mul_sum]
  simp_rw [left, right]
  rw [integral_finsetSum _ (f := F) (fun i _ ↦ iF i),
    integral_finsetSum _ (f := G) (fun i _ ↦ iG i)]
  refine paired_integral hq U V e h F G
    (fun i ↦ ((nf i).cont.mul (Complex.continuous_conj.comp hg.cont)).measurable)
    (fun i ↦ (hf.cont.mul (Complex.continuous_conj.comp (ng i).cont)).measurable) iF iG ?_
  intro t z
  have back := ig (e t).2.val (e t).2.property (V (e t).1 • (t.2.val • (U t.1 • z)))
  rw [h t z] at back
  unfold F G
  rw [if' t.2.val t.2.property, back]

#check paired_adjoint
#print axioms balance_pair
#print axioms paired_lintegral
#print axioms paired_integral
#print axioms paired_adjoint
end I09
end R12
end GoldbachBelowTwo.Hydra051.Independent
