import JournalPair207
import Mathlib.Analysis.Complex.UpperHalfPlane.Measure

/-! The closed union of modular tiles has return multiplicity two in Γ₀(q),
counting matrices rather than their projective classes. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000
noncomputable section
open MeasureTheory Set
open scoped UpperHalfPlane MatrixGroups ENNReal
open Review207.Budget.Fold.Journal
namespace GoldbachBelowTwo.Hydra051.ReturnTwo57

variable {q : ℕ} {R : Finset SL(2,ℤ)}

private lemma neg_mem_level {g : SL(2,ℤ)} (h : g ∈ CongruenceSubgroup.Gamma0 q) :
    -g ∈ CongruenceSubgroup.Gamma0 q := by
  rw [CongruenceSubgroup.Gamma0_mem] at h ⊢
  change ((-(g 1 0) : ℤ) : ZMod q) = 0
  rw [Int.cast_neg, h, neg_zero]

private lemma distinct_signs (g : SL(2,ℤ)) : g ≠ -g := by
  intro h
  have e : g * g⁻¹ = -g * g⁻¹ := congrArg (fun x : SL(2,ℤ) => x * g⁻¹) h
  rw [neg_mul, mul_inv_cancel] at e
  have bad := congrArg (fun x : SL(2,ℤ) => x 0 0) e
  norm_num [Matrix.one_apply] at bad

/-- Only the source representative must be interior; the target may be closed. -/
private lemma signs {u b η : SL(2,ℤ)} {z v : ℍ} (hu : u • z ∈ ModularGroup.fdo)
    (hv : v ∈ ModularGroup.fd) (he : b • v = η • z) :
    η = b * u ∨ η = -(b * u) := by
  have hm : (b⁻¹ * η * u⁻¹) • (u • z) ∈ ModularGroup.fd := by
    rw [mul_smul, inv_smul_smul, mul_smul, ← he, inv_smul_smul]
    exact hv
  have h : b * (b⁻¹ * η * u⁻¹) * u = η := by
    rw [mul_assoc b _ u, inv_mul_cancel_right, mul_inv_cancel_left]
  rcases ModularGroup.eq_one_or_neg_one_of_mem_fdo_mem_fd hu hm with h1 | h1
  · rw [h1, mul_one] at h
    exact Or.inl h.symm
  · rw [h1, mul_neg, mul_one, neg_mul] at h
    exact Or.inr h.symm

/-- With an interior lift `u • z`, the representative of `u⁻¹` determines both returns. -/
private lemma two_at (hr : Reps q R) {z : ℍ} {u : SL(2,ℤ)} (hu : u • z ∈ ModularGroup.fdo) :
    ∑' γ : ↥(CongruenceSubgroup.Gamma0 q),
      ((⋃ a ∈ R, (fun w : ℍ => a • w) '' ModularGroup.fd) : Set ℍ).indicator
        (fun _ => (1 : ℝ≥0∞)) (γ.val • z) = 2 := by
  classical
  let D : Set ℍ := ⋃ a ∈ R, (fun w : ℍ => a • w) '' ModularGroup.fd
  obtain ⟨a, ha⟩ := (hr u⁻¹).exists
  have hγ : a.val * u ∈ CongruenceSubgroup.Gamma0 q := by
    simpa only [mul_inv_rev, inv_inv] using (CongruenceSubgroup.Gamma0 q).inv_mem ha
  let γ : ↥(CongruenceSubgroup.Gamma0 q) := ⟨a.val * u, hγ⟩
  let δ : ↥(CongruenceSubgroup.Gamma0 q) := ⟨-(a.val * u), neg_mem_level hγ⟩
  have hne : γ ≠ δ := fun e => distinct_signs (a.val * u) (congrArg Subtype.val e)
  have hit : γ.val • z ∈ D := by
    refine mem_iUnion.mpr ⟨a.val, mem_iUnion.mpr ⟨a.property, u • z,
      ModularGroup.fdo_subset_fd hu, ?_⟩⟩
    exact (mul_smul a.val u z).symm
  have hit' : δ.val • z ∈ D := by
    change (-(a.val * u)) • z ∈ D
    rw [ModularGroup.SL_neg_smul]
    exact hit
  have only_two (η : ↥(CongruenceSubgroup.Gamma0 q)) (hη : η.val • z ∈ D) :
      η = γ ∨ η = δ := by
    obtain ⟨b, hb⟩ := mem_iUnion.mp hη
    obtain ⟨hb, v, hv, he⟩ := mem_iUnion.mp hb
    have hs := signs (b := b) (η := η.val) hu hv he
    have hbu : b * u ∈ CongruenceSubgroup.Gamma0 q := by
      rcases hs with h | h
      · rw [← h]
        exact η.property
      · have hn := neg_mem_level η.property
        rw [h, neg_neg] at hn
        exact hn
    have hrep : u⁻¹ * (⟨b, hb⟩ : ↥R).val⁻¹ ∈ CongruenceSubgroup.Gamma0 q := by
      simpa only [mul_inv_rev] using (CongruenceSubgroup.Gamma0 q).inv_mem hbu
    have hba : b = a.val := congrArg Subtype.val ((hr u⁻¹).unique hrep ha)
    rw [hba] at hs
    exact hs.imp (fun h => Subtype.ext h) (fun h => Subtype.ext h)
  change (∑' η : ↥(CongruenceSubgroup.Gamma0 q), D.indicator (fun _ => (1 : ℝ≥0∞))
    (η.val • z)) = 2
  rw [tsum_eq_sum (s := {γ, δ})]
  · rw [Finset.sum_pair hne, Set.indicator_of_mem hit, Set.indicator_of_mem hit',
      one_add_one_eq_two]
  · intro η hη
    apply Set.indicator_of_notMem
    exact fun hx => hη (Finset.mem_insert.mpr ((only_two η hx).imp_right Finset.mem_singleton.mpr))

/-- Simultaneously exclude every translate of the boundary before choosing a lift. -/
theorem two {q : ℕ} {R : Finset SL(2,ℤ)} (hr : Reps q R)
    (ha : ModularGroup.fd =ᵐ[(volume : Measure ℍ)] ModularGroup.fdo) :
    ∀ᵐ z : ℍ, ∑' γ : ↥(CongruenceSubgroup.Gamma0 q),
      ((⋃ a ∈ R, (fun w : ℍ => a • w) '' ModularGroup.fd) : Set ℍ).indicator
        (fun _ => (1 : ℝ≥0∞)) (γ.val • z) = 2 := by
  have inj : Function.Injective (fun g : SL(2,ℤ) => fun i j : Fin 2 => g i j) := by
    intro a b hab
    ext i j
    exact congrFun (congrFun hab i) j
  let : Countable SL(2,ℤ) := inj.countable
  have h0 : ∀ᵐ w : ℍ, w ∈ ModularGroup.fd → w ∈ ModularGroup.fdo := by
    filter_upwards [ha] with w hw
    exact hw.mp
  have hall : ∀ᵐ z : ℍ, ∀ u : SL(2,ℤ), u • z ∈ ModularGroup.fd → u • z ∈ ModularGroup.fdo := by
    refine ae_all_iff.mpr fun u => ?_
    exact (measurePreserving_smul (u : GL (Fin 2) ℝ) (volume : Measure ℍ)).quasiMeasurePreserving.ae h0
  filter_upwards [hall] with z hz
  obtain ⟨u, hu⟩ := ModularGroup.exists_smul_mem_fd z
  exact two_at hr (hz u hu)

#print axioms two
end GoldbachBelowTwo.Hydra051.ReturnTwo57
