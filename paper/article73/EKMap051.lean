import Mathlib.MeasureTheory.Measure.Typeclasses.NoAtoms
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.VectorMeasure.WithDensity
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! EK.3 on the folded continuous spectrum. The parameter lives on the real
half-axis, not on the entire real line. We keep zero in the inverse formula,
then drop it only for measures which vanish on singletons. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
noncomputable section
open MeasureTheory Set Filter
namespace GoldbachBelowTwo.Hydra051.EKMap

/-- Compactifying coordinate on the real branch. -/
def x (t : ℝ) : ℝ := 1 / (2 + 4 * t ^ 2)

/-- Total Borel inverse; only its values on `(0,1/2]` are used. -/
def r (y : ℝ) : ℝ := Real.sqrt ((1 / y - 2) / 4)

theorem measurable_x : Measurable x := by unfold x; fun_prop

theorem measurable_r : Measurable r := by unfold r; fun_prop

theorem r_nonneg (y : ℝ) : 0 ≤ r y := Real.sqrt_nonneg _

theorem x_mem (t : ℝ) : x t ∈ Ioc (0 : ℝ) (1 / 2) := by
  unfold x
  exact ⟨by positivity, one_div_le_one_div_of_le (by norm_num) (by nlinarith [sq_nonneg t])⟩

theorem x_pos (t : ℝ) : 0 < x t := (x_mem t).1

theorem x_mem_Icc (t : ℝ) : x t ∈ Icc (0 : ℝ) 1 :=
  ⟨(x_pos t).le, (x_mem t).2.trans (by norm_num)⟩

theorem x_eq_half_iff (t : ℝ) : x t = 1 / 2 ↔ t = 0 := by
  unfold x
  rw [one_div, one_div, inv_inj]
  constructor
  · intro h; nlinarith
  · rintro rfl; norm_num

theorem r_x_abs (t : ℝ) : r (x t) = |t| := by
  unfold r x
  rw [one_div_one_div, show (2 + 4 * t ^ 2 - 2) / 4 = t ^ 2 by ring, Real.sqrt_sq_eq_abs]

theorem r_x {t : ℝ} (ht : 0 ≤ t) : r (x t) = t := (r_x_abs _).trans (abs_of_nonneg ht)

theorem x_r {y : ℝ} (hy : y ∈ Ioc (0 : ℝ) (1 / 2)) : x (r y) = y := by
  have hp : 0 ≤ (1 / y - 2) / 4 := by
    have h := (le_div_iff₀ hy.1).mpr (show 2 * y ≤ 1 by linarith [hy.2])
    exact div_nonneg (sub_nonneg.mpr h) (by norm_num)
  unfold x r
  rw [Real.sq_sqrt hp, show 2 + 4 * ((1 / y - 2) / 4) = 1 / y by ring, one_div_one_div]

theorem injOn_x : Set.InjOn x (Ici 0) := by
  intro t ht u hu e
  exact (r_x ht).symm.trans ((congrArg r e).trans (r_x hu))

theorem range_x : range (fun t : Ici (0 : ℝ) ↦ x t) = Ioc 0 (1 / 2) := by
  ext y
  exact ⟨by rintro ⟨t, rfl⟩; exact x_mem t, fun hy ↦ ⟨⟨r y, r_nonneg y⟩, x_r hy⟩⟩

/-- The half-axis, including its endpoint, embeds measurably into the ambient real line. -/
theorem embedding : MeasurableEmbedding (fun t : Ici (0 : ℝ) ↦ x t) := by
  apply MeasurableEmbedding.of_measurable_inverse (g := fun y ↦ ⟨r y, r_nonneg y⟩)
    (measurable_x.comp measurable_subtype_coe) (by
      change MeasurableSet (range fun t : Ici (0 : ℝ) ↦ x t)
      rw [range_x]; exact measurableSet_Ioc)
    measurable_r.subtype_mk
  exact fun t ↦ Subtype.ext (r_x t.property)

/-- Typed form of the same coordinate change, without any arbitrary extension at zero. -/
def equiv : Ici (0 : ℝ) ≃ᵐ Ioc (0 : ℝ) (1 / 2) where
  toFun t := ⟨x t, x_mem t⟩
  invFun y := ⟨r y, r_nonneg y⟩
  left_inv t := Subtype.ext (r_x t.property)
  right_inv y := Subtype.ext (x_r y.property)
  measurable_toFun := (measurable_x.comp measurable_subtype_coe).subtype_mk
  measurable_invFun := (measurable_r.comp measurable_subtype_coe).subtype_mk

variable {μ ν : Measure ℝ}

/-- The left-inverse input on the continuous branch of a mixed transform. -/
theorem ae_r_x_Ioi (μ : Measure ℝ) : ∀ᵐ t ∂μ.restrict (Ioi 0), r (x t) = t :=
  (ae_restrict_mem measurableSet_Ioi).mono fun _ ht ↦ r_x (le_of_lt ht)

/-- Left inversion for any measure carried by the closed half-axis. -/
theorem map_r_map_x (hμ : ∀ᵐ t ∂μ, 0 ≤ t) : (μ.map x).map r = μ := by
  rw [Measure.map_map measurable_r measurable_x]
  exact (Measure.map_congr (g := id) (hμ.mono fun _ ht ↦ r_x ht)).trans Measure.map_id

/-- Transport the folded density, with no choice of a Borel representative. -/
theorem integrable_r_iff (hμ : ∀ᵐ t ∂μ, 0 ≤ t) {f : ℝ → ℂ} :
    Integrable (fun y ↦ f (r y)) (μ.map x) ↔ Integrable f μ := by
  constructor
  · intro hf
    exact (hf.comp_measurable measurable_x).congr (hμ.mono fun _ ht ↦ congrArg f (r_x ht))
  · intro hf
    have hf' : Integrable f ((μ.map x).map r) := by rwa [map_r_map_x hμ]
    exact hf'.comp_measurable measurable_r

theorem integral_r_map_x (hμ : ∀ᵐ t ∂μ, 0 ≤ t) {f : ℝ → ℂ} (hf : Integrable f μ) :
    (∫ y, f (r y) ∂μ.map x) = ∫ t, f t ∂μ := by
  have hf' : Integrable f ((μ.map x).map r) := by rwa [map_r_map_x hμ]
  rw [← integral_map measurable_r.aemeasurable hf'.aestronglyMeasurable, map_r_map_x hμ]

theorem ae_mem_map (μ : Measure ℝ) : ∀ᵐ y ∂μ.map x, y ∈ Ioc (0 : ℝ) (1 / 2) := by
  apply (MeasureTheory.ae_map_iff measurable_x.aemeasurable measurableSet_Ioc).2
  exact Eventually.of_forall x_mem

/-- No measurability of the predicate is required: pull back in both directions. -/
theorem ae_map_x_iff (hμ : ∀ᵐ t ∂μ, 0 ≤ t) {P : ℝ → Prop} :
    (∀ᵐ y ∂μ.map x, P y) ↔ ∀ᵐ t ∂μ, P (x t) := by
  refine ⟨ae_of_ae_map measurable_x.aemeasurable, fun h ↦ ?_⟩
  rw [← map_r_map_x hμ] at h
  filter_upwards [ae_of_ae_map measurable_r.aemeasurable h, ae_mem_map μ] with y hp hy
  rwa [x_r hy] at hp

/-- Endpoint-preserving pullback, valid even for a mass at the central parameter. -/
theorem ae_pull_Ici_iff (μ : Measure ℝ) {P : ℝ → Prop} :
    (∀ᵐ y ∂(μ.restrict (Ici 0)).map x, P (r y)) ↔ ∀ᵐ t ∂μ, 0 ≤ t → P t := by
  have h : ∀ᵐ t ∂μ.restrict (Ici (0 : ℝ)), 0 ≤ t := ae_restrict_mem measurableSet_Ici
  rw [ae_map_x_iff h, ae_restrict_iff' measurableSet_Ici]
  exact eventually_congr (Eventually.of_forall fun t ↦ forall_congr' fun ht ↦ by rw [r_x ht])

/-- Direct bridge to the quantifiers of `FoldPairs.opposite`. -/
theorem ae_pull_iff (μ : Measure ℝ) {P : ℝ → Prop} :
    (∀ᵐ y ∂(μ.restrict (Ioi 0)).map x, P (r y)) ↔ ∀ᵐ t ∂μ, 0 < t → P t := by
  have h : ∀ᵐ t ∂μ.restrict (Ioi (0 : ℝ)), 0 ≤ t :=
    (ae_restrict_mem measurableSet_Ioi).mono fun _ ht ↦ le_of_lt ht
  rw [ae_map_x_iff h, ae_restrict_iff' measurableSet_Ioi]
  exact eventually_congr (Eventually.of_forall fun t ↦ forall_congr' fun ht ↦ by
    rw [r_x (le_of_lt ht)])

/-- A continuous summand may be dominated by a common measure containing discrete atoms. -/
theorem ae_pull {P : ℝ → Prop} (dom : (μ.restrict (Ioi 0)).map x ≪ ν)
    (h : ∀ᵐ y ∂ν, P (r y)) : ∀ᵐ t ∂μ, 0 < t → P t :=
  (ae_pull_iff μ).mp (dom.ae_le h)

/-- Point masses are not created by compactification on the folded branch. -/
theorem null_map_x [NullSingletonClass μ] (hμ : ∀ᵐ t ∂μ, 0 ≤ t) :
    NullSingletonClass (μ.map x) := by
  constructor
  intro y
  rw [Measure.map_apply measurable_x (measurableSet_singleton y)]
  apply le_antisymm _ (bot_le)
  refine le_trans (measure_mono_ae (t := {r y}) ?_) (measure_singleton _).le
  filter_upwards [hμ] with t ht he
  change x t = y at he
  exact show t = r y by rw [← he, r_x ht]

theorem null_map_Ioi (μ : Measure ℝ) [NullSingletonClass μ] :
    NullSingletonClass ((μ.restrict (Ioi 0)).map x) :=
  null_map_x ((ae_restrict_mem measurableSet_Ioi).mono fun _ ht ↦ le_of_lt ht)

theorem null_map_Ici (μ : Measure ℝ) [NullSingletonClass μ] :
    NullSingletonClass ((μ.restrict (Ici 0)).map x) :=
  null_map_x (ae_restrict_mem measurableSet_Ici)

/-- The continuous part misses any possible countable population of discrete poles,
including exceptional values, multiplicities and the central point `1/2`. -/
theorem ae_avoid (μ : Measure ℝ) [NullSingletonClass μ] {S : Set ℝ} (hS : S.Countable) :
    ∀ᵐ t ∂μ, 0 < t → x t ∉ S := by
  let := null_map_Ioi μ
  apply (ae_restrict_iff' (p := fun t ↦ x t ∉ S) (measurableSet_Ioi (a := (0 : ℝ)))).mp
  exact ae_of_ae_map measurable_x.aemeasurable (hS.ae_notMem _)

/-- In the real Borel sigma algebra, singleton nullity suffices under sigma finiteness.
An atom would have finite mass; every rational cut would decide it up to a null set.
The countable intersection then forces two distinct typical points to coincide. -/
theorem noAtoms_real (μ : Measure ℝ) [SigmaFinite μ] [NullSingletonClass μ] : NoAtoms μ := by
  constructor
  intro s ha
  have hs := ha.measurableSet
  obtain ⟨u, _, hus, hu, huf⟩ := Measure.exists_subset_measure_lt_top hs ha.pos
  have hfin : μ s ≠ ⊤ := by
    rw [← (ha.measure_eq_zero_or_eq hus).resolve_left hu.ne']
    exact huf.ne
  have cuts : ∀ᵐ t ∂μ.restrict s, ∀ q : ℚ, t < (q : ℝ) ↔ μ (s ∩ Iio (q : ℝ)) ≠ 0 := by
    apply ae_all_iff.mpr
    intro q
    rcases ha.measure_eq_zero_or_eq (t := s ∩ Iio (q : ℝ)) inter_subset_left with h | h
    · have hn : ∀ᵐ t ∂μ.restrict s, ¬t < (q : ℝ) := by
        rw [ae_iff]; simp only [not_not]
        change μ.restrict s (Iio (q : ℝ)) = 0
        rw [Measure.restrict_apply measurableSet_Iio, inter_comm, h]
      filter_upwards [hn] with t ht using iff_of_false ht (not_not.mpr h)
    · have he := ae_eq_of_subset_of_measure_ge inter_subset_left h.ge
        (hs.inter measurableSet_Iio).nullMeasurableSet hfin
      filter_upwards [ae_restrict_of_ae he, ae_restrict_mem hs] with t ht hts
      exact iff_of_true ((show t ∈ s ∩ Iio (q : ℝ) from ht.mpr hts).2)
        (h.symm ▸ ha.measure_ne_zero)
  have : (ae (μ.restrict s)).NeBot := ae_neBot.mpr (mt Measure.restrict_eq_zero.mp ha.measure_ne_zero)
  obtain ⟨a, ha'⟩ := cuts.exists
  obtain ⟨b, hb, hne⟩ := (cuts.and ((μ.restrict s).ae_ne a)).exists
  exact hne (eq_of_forall_lt_rat_iff_lt fun q ↦ (hb q).trans (ha' q).symm)

theorem sigmaFinite_map_x [SigmaFinite μ] (hμ : ∀ᵐ t ∂μ, 0 ≤ t) : SigmaFinite (μ.map x) :=
  SigmaFinite.of_map _ measurable_r.aemeasurable (by rw [map_r_map_x hμ]; infer_instance)

/-- No atoms in the stronger sense of `Measure.IsAtom`, not just singleton nullity. -/
theorem noAtoms_map_x [SigmaFinite μ] [NullSingletonClass μ] (hμ : ∀ᵐ t ∂μ, 0 ≤ t) :
    NoAtoms (μ.map x) := by
  have := sigmaFinite_map_x hμ
  have := null_map_x hμ
  exact noAtoms_real _

theorem noAtoms_Ici (μ : Measure ℝ) [SigmaFinite μ] [NullSingletonClass μ] :
    NoAtoms ((μ.restrict (Ici 0)).map x) := noAtoms_map_x (ae_restrict_mem measurableSet_Ici)

theorem noAtoms_Ioi (μ : Measure ℝ) [SigmaFinite μ] [NullSingletonClass μ] :
    NoAtoms ((μ.restrict (Ioi 0)).map x) := by
  rw [restrict_Ioi_eq_restrict_Ici]
  exact noAtoms_Ici μ

/-- Remove the countable discrete spectrum before reading off the continuous part.
The dominating measure `ν` may have atoms of its own. -/
theorem ae_pull_off_countable [NullSingletonClass μ] {P : ℝ → Prop} {S : Set ℝ}
    (hS : S.Countable) (dom : (μ.restrict (Ioi 0)).map x ≪ ν)
    (h : ∀ᵐ y ∂ν, y ∉ S → P (r y)) : ∀ᵐ t ∂μ, 0 < t → P t := by
  have := null_map_Ioi μ
  apply (ae_pull_iff μ).mp
  filter_upwards [dom.ae_le h, hS.ae_notMem _] with y hy hn using hy hn

/-- Input `zero` has exactly the form returned by `EKUnique.unique_seq` or `unique`.
Only the continuous part of the common density must be identified off the discrete set.
No division by the weight at t = 0 or uniform lower bound on the weight is used. -/
theorem recover [NullSingletonClass μ] {S : Set ℝ} {F w g h : ℝ → ℂ}
    (hS : S.Countable) (dom : (μ.restrict (Ioi 0)).map x ≪ ν)
    (zero : ∀ᵐ y ∂ν, F y = 0)
    (read : ∀ᵐ y ∂(μ.restrict (Ioi 0)).map x, y ∉ S →
      F y = w (r y) * (g (r y) - h (r y)))
    (hw : ∀ᵐ t ∂μ, 0 < t → w t ≠ 0) : ∀ᵐ t ∂μ, 0 < t → g t = h t := by
  have hx : ∀ᵐ t ∂μ, 0 < t → w t * (g t - h t) = 0 := by
    apply ae_pull_off_countable (P := fun t ↦ w t * (g t - h t) = 0) hS
      (Measure.AbsolutelyContinuous.refl _)
    filter_upwards [dom.ae_le zero, read] with y hy hr hn using (hr hn).symm.trans hy
  filter_upwards [hx, hw] with t ht hn hp
  exact sub_eq_zero.mp ((mul_eq_zero.mp (ht hp)).resolve_left (hn hp))

/-- Unweight an EK density already separated on the original half-axis. In particular,
`x` in the numerator of the resolvent is kept until this step. -/
theorem eq_of_weighted_Ioi {w g h : ℝ → ℂ}
    (hw : ∀ᵐ t ∂μ, 0 < t → w t ≠ 0)
    (zero : ∀ᵐ t ∂μ.restrict (Ioi 0), (x t : ℂ) * w t * (g t - h t) = 0) :
    ∀ᵐ t ∂μ, 0 < t → g t = h t := by
  filter_upwards [hw, (ae_restrict_iff' measurableSet_Ioi).mp zero] with t hn hz ht
  have hne := mul_ne_zero (Complex.ofReal_ne_zero.mpr (x_pos t).ne') (hn ht)
  exact sub_eq_zero.mp ((mul_eq_zero.mp (hz ht)).resolve_left hne)

/-- Vector-measure version: even before identifying a common density, vanishing of the
pushed complex measure off a countable set suffices for a.e. vanishing on the half-axis. -/
theorem ae_zero_of_map_off_countable [NullSingletonClass μ] {S : Set ℝ} {f : ℝ → ℂ}
    (hS : S.Countable) (hf : Integrable f (μ.restrict (Ioi 0)))
    (zero : ∀ B : Set ℝ, MeasurableSet B → Disjoint B S →
      ((μ.restrict (Ioi 0)).withDensityᵥ f).map x B = 0) :
    ∀ᵐ t ∂μ, 0 < t → f t = 0 := by
  apply (ae_restrict_iff' (p := fun t ↦ f t = 0) (measurableSet_Ioi (a := (0 : ℝ)))).mp
  apply hf.ae_eq_zero_of_forall_setIntegral_eq_zero
  intro A hA _
  let B := (r ⁻¹' A) \ S
  have hB : MeasurableSet B := (measurable_r hA).diff hS.measurableSet
  have hv := zero B hB (Set.disjoint_left.mpr fun _ hb hmem ↦ hb.2 hmem)
  have he : x ⁻¹' B =ᵐ[μ.restrict (Ioi 0)] A := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi, ae_restrict_of_ae (ae_avoid μ hS)]
      with t ht ho
    change (r (x t) ∈ A ∧ x t ∉ S) ↔ t ∈ A
    rw [r_x (le_of_lt ht), and_iff_left (ho ht)]
  rw [VectorMeasure.map_apply _ measurable_x hB, withDensityᵥ_apply hf (measurable_x hB),
    Measure.restrict_congr_set he] at hv
  exact hv

theorem ae_zero_of_map_eq_zero [NullSingletonClass μ] {f : ℝ → ℂ}
    (hf : Integrable f (μ.restrict (Ioi 0)))
    (zero : ((μ.restrict (Ioi 0)).withDensityᵥ f).map x = 0) :
    ∀ᵐ t ∂μ, 0 < t → f t = 0 := by
  apply ae_zero_of_map_off_countable countable_empty hf
  intro B _ _
  rw [zero]; rfl

end GoldbachBelowTwo.Hydra051.EKMap
