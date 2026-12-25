import JournalPair207
import Mathlib.Analysis.Complex.UpperHalfPlane.Measure
import Mathlib.MeasureTheory.Group.MeasurableEquiv
import Mathlib.MeasureTheory.Integral.Lebesgue.Map

/-! R57. A measurable partial transversal costs at most the sum over the closed
modular tiles. Disjointify on the source, not on the target. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000
noncomputable section
open MeasureTheory Set
open scoped UpperHalfPlane MatrixGroups ENNReal Function
open Review207.Budget.Fold.Journal
namespace GoldbachBelowTwo.Hydra051.StripCover57

variable {q : ℕ} {R : Finset SL(2,ℤ)} {S : Set ℍ} {f : ℍ → ℝ≥0∞}

private lemma preserve (g : SL(2,ℤ)) :
    MeasurePreserving (fun w : ℍ => g • w) volume volume :=
  measurePreserving_smul (g : GL (Fin 2) ℝ) (volume : Measure ℍ)

private lemma embed (g : SL(2,ℤ)) : MeasurableEmbedding (fun w : ℍ => g • w) :=
  measurableEmbedding_const_smul (g : GL (Fin 2) ℝ)

/-- Cut `S` by the first group element sending the point into `D`. Two distinct
pieces cannot meet after transport, even at an elliptic fixed point. -/
theorem strip_le_cover {D : Set ℍ} (hS : MeasurableSet S) (hD : MeasurableSet D)
    (hsep : ∀ γ ∈ CongruenceSubgroup.Gamma0 q, ∀ w ∈ S, γ • w ∈ S → γ • w = w)
    (hinv : ∀ γ ∈ CongruenceSubgroup.Gamma0 q, ∀ w : ℍ, f (γ • w) = f w)
    (hcover : ∀ w ∈ S, ∃ γ ∈ CongruenceSubgroup.Gamma0 q, γ • w ∈ D) :
    (∫⁻ w in S, f w) ≤ ∫⁻ w in D, f w := by
  classical
  have inj : Function.Injective (fun g : SL(2,ℤ) => fun i j : Fin 2 => g i j) := by
    intro a b hab
    ext i j
    exact congrFun (congrFun hab i) j
  letI : Countable SL(2,ℤ) := inj.countable
  obtain ⟨a, ha⟩ := exists_surjective_nat ↥(CongruenceSubgroup.Gamma0 q)
  let g : ℕ → SL(2,ℤ) := fun n => (a n).val
  have hg (n : ℕ) : g n ∈ CongruenceSubgroup.Gamma0 q := (a n).property
  let U : ℕ → Set ℍ := fun n => S ∩ (fun w : ℍ => g n • w) ⁻¹' D
  let P := disjointed U
  let V : ℕ → Set ℍ := fun n => (fun w : ℍ => g n • w) '' P n
  have hm (n : ℕ) : MeasurableSet (U n) := hS.inter (hD.preimage (preserve (g n)).measurable)
  have hp (n : ℕ) : MeasurableSet (P n) := MeasurableSet.disjointed hm n
  have hv (n : ℕ) : MeasurableSet (V n) := (embed (g n)).measurableSet_image' (hp n)
  have hsub (n : ℕ) : P n ⊆ U n := disjointed_subset U n
  have hsrc : S ⊆ ⋃ n, P n := by
    change S ⊆ ⋃ n, disjointed U n
    rw [iUnion_disjointed]
    intro w hw
    obtain ⟨γ, hγ, hw'⟩ := hcover w hw
    obtain ⟨n, hn⟩ := ha ⟨γ, hγ⟩
    refine mem_iUnion.mpr ⟨n, hw, ?_⟩
    change (a n).val • w ∈ D
    rw [hn]
    exact hw'
  have htgt : (⋃ n, V n) ⊆ D := by
    intro y hy
    obtain ⟨n, w, hw, rfl⟩ := mem_iUnion.mp hy
    exact (hsub n hw).2
  have hd : Pairwise (Disjoint on V) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
    have he : ((g i)⁻¹ * g j) • y = x := by
      change g j • y = g i • x at hxy
      rw [mul_smul, hxy, inv_smul_smul]
    have hγ := (CongruenceSubgroup.Gamma0 q).mul_mem
      ((CongruenceSubgroup.Gamma0 q).inv_mem (hg i)) (hg j)
    have hyx := hsep _ hγ y (hsub j hy).1 (by rw [he]; exact (hsub i hx).1)
    rw [he] at hyx
    exact Set.disjoint_left.mp (disjoint_disjointed U hij) hx (hyx.symm ▸ hy)
  have eq (n : ℕ) : (∫⁻ w in P n, f w) = ∫⁻ w in V n, f w := by
    change _ = ∫⁻ w in (fun x : ℍ => g n • x) '' P n, f w
    rw [← (preserve (g n)).setLIntegral_comp_emb (embed (g n)) f (P n)]
    simp only [hinv _ (hg n)]
  calc
    _ ≤ ∫⁻ w in ⋃ n, P n, f w := lintegral_mono_set hsrc
    _ = ∑' n, ∫⁻ w in P n, f w := lintegral_iUnion hp (disjoint_disjointed U) f
    _ = ∑' n, ∫⁻ w in V n, f w := tsum_congr eq
    _ = ∫⁻ w in ⋃ n, V n, f w := (lintegral_iUnion hv hd f).symm
    _ ≤ _ := lintegral_mono_set htgt

/-- No boundary-null, freeness, integrability or measurability of `f` is required. -/
theorem strip_le_sum (hR : Reps q R) (hS : MeasurableSet S)
    (hsep : ∀ γ ∈ CongruenceSubgroup.Gamma0 q, ∀ w ∈ S, γ • w ∈ S → γ • w = w)
    (hinv : ∀ γ ∈ CongruenceSubgroup.Gamma0 q, ∀ w : ℍ, f (γ • w) = f w) :
    (∫⁻ w in S, f w) ≤ ∑ g ∈ R, ∫⁻ w in ModularGroup.fd, f (g • w) := by
  classical
  let A : SL(2,ℤ) → Set ℍ := fun g => (fun w : ℍ => g • w) '' ModularGroup.fd
  let D : Set ℍ := ⋃ g : ↥R, A g.val
  have hm : MeasurableSet D := MeasurableSet.iUnion fun g : ↥R =>
    (embed g.val).measurableSet_image' ModularGroup.isClosed_fd.measurableSet
  have hc (w : ℍ) (_ : w ∈ S) : ∃ γ ∈ CongruenceSubgroup.Gamma0 q, γ • w ∈ D := by
    obtain ⟨u, hu⟩ := ModularGroup.exists_smul_mem_fd w
    obtain ⟨g, hg⟩ := (hR u⁻¹).exists
    refine ⟨_, (CongruenceSubgroup.Gamma0 q).inv_mem hg, mem_iUnion.mpr ⟨g, u • w, hu, ?_⟩⟩
    simp only [mul_inv_rev, inv_inv, mul_smul]
  calc
    _ ≤ ∫⁻ w in D, f w := strip_le_cover hS hm hsep hinv hc
    _ ≤ ∑' g : ↥R, ∫⁻ w in A g.val, f w := lintegral_iUnion_le (fun g : ↥R => A g.val) f
    _ = ∑ g ∈ R, ∫⁻ w in A g, f w :=
      Finset.tsum_subtype R (fun g => ∫⁻ w in A g, f w)
    _ = _ := Finset.sum_congr rfl fun g _ =>
      ((preserve g).setLIntegral_comp_emb (embed g) f ModularGroup.fd).symm

#print axioms strip_le_cover
#print axioms strip_le_sum
end GoldbachBelowTwo.Hydra051.StripCover57
