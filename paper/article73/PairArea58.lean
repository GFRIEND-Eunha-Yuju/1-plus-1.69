import HydraJoint051
import Interior57
import TileVolume57
import Window207

/-! Identify the literal Petersson tile sum with the unnormalized area integral.
The central signs act identically, but cannot index distinct representatives. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
noncomputable section
open MeasureTheory
open Review207.Budget.Fold.Journal
open scoped UpperHalfPlane MatrixGroups ComplexConjugate Function

namespace GoldbachBelowTwo.Hydra051.PairArea58

private def tile (s : Set ℍ) (g : SL(2,ℤ)) : Set ℍ := (fun z : ℍ => g • z) '' s

private lemma tile_inv (s : Set ℍ) (g : SL(2,ℤ)) :
    tile s g = (fun z : ℍ => g⁻¹ • z) ⁻¹' s :=
  (Set.preimage_smul_inv g s).symm

private lemma preserve (g : SL(2,ℤ)) :
    MeasurePreserving (fun z : ℍ => g • z) volume volume :=
  measurePreserving_smul (g : GL (Fin 2) ℝ) (volume : Measure ℍ)

private lemma tile_ae (g : SL(2,ℤ)) :
    tile ModularGroup.fd g =ᵐ[volume] tile ModularGroup.fdo g := by
  rw [tile_inv, tile_inv]
  exact (preserve g⁻¹).quasiMeasurePreserving.preimage_ae_eq Interior57.fd_ae

/-- Meeting interiors imply `g = h` or `g = -h`. Both signs give the same
left coset since `-I` belongs to every level. -/
private lemma separate {q : ℕ} {R : Finset SL(2,ℤ)} (hr : Reps q R)
    {g h : SL(2,ℤ)} (hg : g ∈ R) (hh : h ∈ R) (hne : g ≠ h) :
    AEDisjoint volume (tile ModularGroup.fd g) (tile ModularGroup.fd h) := by
  have hd : Disjoint (tile ModularGroup.fdo g) (tile ModularGroup.fdo h) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, he⟩
    change h • y = g • x at he
    have hm : (h⁻¹ * g) • x ∈ ModularGroup.fdo := by
      rw [mul_smul, ← he, inv_smul_smul]
      exact hy
    have hs : g = h ∨ g = -h := by
      simpa only [inv_mul_eq_iff_eq_mul, mul_neg, mul_one] using
        ModularGroup.eq_one_or_neg_one_of_mem_fdo_mem_fdo hx hm
    rcases hs with hs | hs
    · exact hne hs
    have hgg : g * (⟨g,hg⟩ : ↥R).val⁻¹ ∈ CongruenceSubgroup.Gamma0 q := by simp
    have hgh : g * (⟨h,hh⟩ : ↥R).val⁻¹ ∈ CongruenceSubgroup.Gamma0 q := by
      change g * h⁻¹ ∈ CongruenceSubgroup.Gamma0 q
      rw [hs, neg_mul, mul_inv_cancel, CongruenceSubgroup.Gamma0_mem]
      change ((-((1 : SL(2,ℤ)) 1 0) : ℤ) : ZMod q) = 0
      simp
    exact hne (congrArg Subtype.val ((hr g).unique hgg hgh))
  exact (measure_congr (ae_eq_set_inter (tile_ae g) (tile_ae h))).trans hd.aedisjoint

/-- No multiplicities or covolume factors occur in the area of the closed union. -/
theorem area_sum {q : ℕ} (hq : 1 ≤ q) :
    areaAt q = ∑ g ∈ repsAt q, volume.restrict ((fun w : ℍ => g • w) '' ModularGroup.fd) := by
  let R := repsAt q
  have hd : Pairwise (AEDisjoint (volume : Measure ℍ) on
      (fun g : ↥R => tile ModularGroup.fd g.val)) := by
    intro g h hne
    exact separate (repsAt_ok hq) g.property h.property (Subtype.coe_ne_coe.mpr hne)
  have hm (g : ↥R) : NullMeasurableSet (tile ModularGroup.fd g.val) volume := by
    rw [tile_inv]
    exact (ModularGroup.isClosed_fd.measurableSet.preimage (preserve g.val⁻¹).measurable).nullMeasurableSet
  change volume.restrict (⋃ g ∈ (R : Set SL(2,ℤ)), tile ModularGroup.fd g) =
    ∑ g ∈ R, volume.restrict (tile ModularGroup.fd g)
  rw [Set.biUnion_eq_iUnion]
  refine (Measure.restrict_iUnion_ae hd hm).trans ?_
  rw [Measure.sum_fintype, ← R.sum_attach, Finset.attach_eq_univ]

private lemma int_tile (g : SL(2,ℤ)) {u v : ℍ → ℂ} (hu : Nice u) (hv : Nice v) :
    IntegrableOn (fun z => u z * conj (v z)) (tile ModularGroup.fd g) volume := by
  obtain ⟨B, hB⟩ := hu.bounded
  obtain ⟨C, hC⟩ := hv.bounded
  have hfin : volume (tile ModularGroup.fd g) < ⊤ := by
    rw [tile_inv, (preserve g⁻¹).measure_preimage ModularGroup.isClosed_fd.measurableSet.nullMeasurableSet]
    exact Review207.fd_finite
  have hc : IntegrableOn (fun _ : ℍ => B * C) (tile ModularGroup.fd g) volume :=
    integrableOn_const hfin.ne
  refine hc.integrable.mono' (hu.cont.mul (Complex.continuous_conj.comp hv.cont)).aestronglyMeasurable ?_
  filter_upwards with z
  rw [norm_mul, Complex.norm_conj]
  exact mul_le_mul (hB z) (hC z) (norm_nonneg _) ((norm_nonneg _).trans (hB z))

/-- The product is integrable on the actual, noncompact window. -/
theorem int {q : ℕ} (hq : 1 ≤ q) {u v : ℍ → ℂ} (hu : Nice u) (hv : Nice v) :
    Integrable (fun z => u z * conj (v z)) (areaAt q) := by
  rw [area_sum hq, integrable_finsetSum_measure]
  exact fun g _ => int_tile g hu hv

/-- The pairing is linear in the first slot and conjugate-linear in the second. -/
theorem pair {q : ℕ} (hq : 1 ≤ q) {u v : ℍ → ℂ} (hu : Nice u) (hv : Nice v) :
    pairing (repsAt q) u v = ∫ z, u z * conj (v z) ∂areaAt q := by
  rw [pairing, area_sum hq, integral_finsetSum_measure]
  · refine Finset.sum_congr rfl fun g _ => ?_
    rw [TileVolume57.overTile_eq_fd g hu hv]
    have he : MeasurableEmbedding (fun z : ℍ => g • z) :=
      measurableEmbedding_const_smul (g : GL (Fin 2) ℝ)
    exact ((preserve g).setIntegral_image_emb he (fun z => u z * conj (v z)) ModularGroup.fd).symm
  · exact fun g _ => int_tile g hu hv

#print axioms area_sum
#print axioms int
#print axioms pair

end GoldbachBelowTwo.Hydra051.PairArea58
