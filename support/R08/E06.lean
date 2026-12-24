import Direct7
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
namespace R8
open R7 R7.Published
open R6 R6.Sources R6.Page Article4 Article5 FullTest

namespace E06

variable {q m : ℕ} [NeZero q]

/-- Frequency-independent part of the normalized positive column estimate. -/
def price (q : ℕ) (C t : ℝ) : ℝ :=
  C * ((q : ℝ) * (1 + |t|)) ^ (1 / 4 : ℝ)

theorem price_nonneg {C : ℝ} (hC : 0 < C) (q : ℕ) (t : ℝ) : 0 ≤ price q C t := by
  unfold price
  positivity

/-- The diagonal contains k². The quarter power gives precisely the exponent of Square. -/
theorem split_price (q k : ℕ) (C t : ℝ) :
    C * ((q : ℝ) * (k : ℝ)^2 * (1 + |t|)) ^ (1 / 4 : ℝ) =
      price q C t * (k : ℝ) ^ (1 / 2 : ℝ) := by
  have hh : ((k : ℝ)^2) ^ (1 / 4 : ℝ) = (k : ℝ) ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_natCast_mul (Nat.cast_nonneg k)]
    norm_num
  rw [mul_right_comm (q : ℝ) ((k : ℝ)^2), Real.mul_rpow (by positivity) (by positivity),
    hh, price, mul_assoc]

/-- Transport all positive frequencies to the fixed seed set before taking
the countable intersection. The reflected parameter will be handled separately. -/
theorem seed_bound (cols : Column51.Columns) (q : ℕ) [NeZero q] :
    ∃ C : ℝ, 0 < C ∧ ∀ᵐ t : ℝ, ∀ k : ℕ, 0 < k → ∀ i : Review205.Seeds q,
      ‖observe critical i 1 k t‖ ^ 2 ≤ price q C t * (k : ℝ) ^ (1 / 2 : ℝ) := by
  obtain ⟨C, hC, h⟩ := cols (1 / 4) (by norm_num)
  refine ⟨C, hC, ae_all_iff.mpr ?_⟩
  intro k
  by_cases hk : 0 < k
  · have hq := NeZero.pos q
    have hd := Scalar208.root_pos hq
    filter_upwards [((h q hq k hk).transport hq hk (seedEquiv q)).2] with t ht _ i
    obtain ⟨a, rfl⟩ := (seedEquiv q).surjective i
    have hs := Finset.single_le_sum
      (f := fun j ↦ ‖Scalar208.leftCol (seedEquiv q) k j t‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ a)
    rw [← split_price]
    refine (hs.trans ht).trans ((div_le_iff₀ (Nat.cast_pos.mpr hd)).mpr ?_)
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.gcd_le_right k hd) (by positivity)
  · exact Eventually.of_forall fun _ hpos ↦ (hk hpos).elim

/-- The two branches use the same bound, without requiring any symmetry of a wave. -/
theorem folded_bound (cols : Column51.Columns) (q : ℕ) [NeZero q] :
    ∃ C : ℝ, 0 < C ∧ ∀ᵐ t : ℝ, ∀ k : ℕ, 0 < k → ∀ i : Both q,
      ‖FoldPairs.col q 1 k t i‖ ^ 2 ≤ price q C t * (k : ℝ) ^ (1 / 2 : ℝ) := by
  obtain ⟨C, hC, h⟩ := seed_bound cols q
  refine ⟨C, hC, ?_⟩
  have neg := (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving
  filter_upwards [h, neg.ae h] with t hp hn k hk i
  unfold FoldPairs.col
  split
  · simpa only [price, abs_neg] using hn k hk i.1
  · exact hp k hk i.1

/-- No measurability of the rows is needed. Use a continuous majorant, including k = 0. -/
theorem square_of_price {c : Coeff m} {C : ℝ} (hC : 0 < C) (q : ℕ)
    (h : ∀ᵐ t : ℝ, 0 < t → ∀ i, ∀ k : ℕ, k ≠ 0 →
      ‖printed c k t i‖ ^ 2 ≤ price q C t * (k : ℝ) ^ (1 / 2 : ℝ)) :
    Square c := by
  let w : ℝ → ℝ := fun t ↦ 4 * Real.cosh (Real.pi * t) * price q C t
  have hw (t : ℝ) : 0 ≤ w t :=
    mul_nonneg (mul_nonneg (by norm_num) (Real.cosh_pos _).le) (price_nonneg hC q t)
  have hc : Continuous w := by
    unfold w price
    fun_prop (disch := positivity)
  refine ⟨fun k t ↦ w t * (k : ℝ) ^ (1 / 2 : ℝ),
    fun k t ↦ mul_nonneg (hw t) (by positivity), ?_, ?_⟩
  · intro B _
    refine ⟨∫ t in Ioc (0 : ℝ) B, w t, fun k ↦ ⟨?_, ?_⟩⟩
    · exact (hc.mul continuous_const).integrableOn_Icc.mono_set Ioc_subset_Icc_self
    · exact (integral_mul_const _ w).le
  · filter_upwards [h] with t ht hp i k hk
    unfold w
    rw [squareT_row, mul_assoc (4 * Real.cosh (Real.pi * t))]
    exact mul_le_mul_of_nonneg_left (ht hp i k hk)
      (mul_nonneg (by norm_num) (Real.cosh_pos _).le)

/-- A family read from actual rows at infinity, with arbitrary finite indexing.
The expansions need hold only almost everywhere on the positive axis. -/
theorem square_actual (cols : Column51.Columns) (e : Fin m → Both q) {c : Coeff m}
    (h : ∀ᵐ t : ℝ, 0 < t → ∀ i, Fourier t (ReadLine.actual q t (e i)) (c t i)) :
    Square c := by
  obtain ⟨C, hC, hc⟩ := folded_bound cols q
  apply square_of_price hC q
  filter_upwards [hc, h] with t ht ha hp i k hk
  have hn := Int.natCast_ne_zero.mpr hk
  have he : FoldPairs.col q 1 k t (e i) = printed c k t i :=
    (read_col hp 1 hn (e i)).trans
      (readChart (w := ReadLine.actual q t (e i)) (ρ := c t i) 1
        (by simpa only [one_smul] using ha hp i) hn)
  rw [← he]
  exact ht k (Nat.pos_of_ne_zero hk) (e i)

#print axioms seed_bound
#print axioms folded_bound
#print axioms square_of_price
#print axioms square_actual

/-- Identify every row on the entire real axis, then fold. An exceptional set
on either branch is harmless. This also handles arbitrary finite relabellings. -/
theorem square_expansion (cols : Column51.Columns) (e : Fin m → IndexB q) {c : Coeff m}
    (h : ∀ᵐ t : ℝ, ∀ i, Fourier t (fun z ↦ Regular60.E (e i) z (spectral t)) (c t i)) :
    Square (foldCoeff c) := by
  let label (j : Fin (Fintype.card (Fin m × Bool))) : Both q :=
    let p := (Fintype.equivFin (Fin m × Bool)).symm j
    (seed (e p.1), p.2)
  apply square_actual cols label
  have neg := (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving
  filter_upwards [h, neg.ae h] with t hp hn _ j
  obtain ⟨⟨i, b⟩, rfl⟩ := (Fintype.equivFin (Fin m × Bool)).surjective j
  have wave (r : ℝ) : Review205.wave critical (seed (e i)) r =
      fun z ↦ Regular60.E (e i) z (spectral r) := funext (Regular60.wave _ _)
  cases b
  · simpa [label, ReadLine.actual, foldCoeff, wave] using hp i
  · have hf : Fourier (-t) (fun z ↦ Regular60.E (e i) z (spectral (-t))) (c (-t) i) :=
      hn i
    simpa [label, ReadLine.actual, foldCoeff, wave] using hf.neg

/-- The exact coefficient convention used in T17Data, from the existing spatial rows.
Retain both charts, and allow the shared exceptional-set modification of maskCharts. -/
theorem square_spatial (g : Audit217.StandardGRH) {c d : Unscaled q}
    (hs : SpatialRows c d) (e : Fin m → IndexB q) {c' : Coeff m}
    (he : c' =ᵐ[volume] fun t i ↦ c t (e i)) :
    Square (foldCoeff c') := by
  apply square_expansion (Axis53.recover (Cut59.raw60 (Bridge75.standard g))) e
  filter_upwards [he, hs] with t ht hr i
  rw [ht]
  exact (hr (e i)).1

/-- In particular the canonical rows require no additional moment hypothesis. -/
theorem square_infinity (g : Audit217.StandardGRH) (e : Fin m → IndexB q) :
    Square (foldCoeff (fun t i ↦ infinityW q t (e i))) :=
  square_spatial g (spatial_constructed q) e EventuallyEq.rfl

/-- For any incident family used by Page.One, the same result holds after
reindexing and changing values on a null set, simultaneously at all frequencies. -/
theorem square_incident (g : Audit217.StandardGRH) (J : Article5.Incident q)
    (a : Fin m → J.ι) {c : Coeff m} (hc : c =ᵐ[volume] fun t i ↦ J.X t (a i)) :
    Square (foldCoeff c) := by
  obtain ⟨e, he⟩ := J.matching
  apply square_expansion (Axis53.recover (Cut59.raw60 (Bridge75.standard g))) (e ∘ a)
  filter_upwards [hc, spatial_constructed q, ae_all_iff.mpr (fun i ↦ he (a i))] with t ht hs ha i
  rw [ht]
  exact fourier_congr_coeff (hs (e (a i))).1 (fun k hk ↦ (ha i k hk).1.symm)

/-- All chart quantifiers here are pointwise, including t = 0. Only agreement
with the prescribed data uses a.e. equality. The indexing equivalence retains every cusp. -/
theorem charts_square (g : Audit217.StandardGRH) {c d : Unscaled q}
    (hs : SpatialRows c d) (e : Fin m ≃ IndexB q) :
    ∃ (U : Family m) (x y : Coeff m),
      U =ᵐ[volume] (fun t i z ↦ Regular60.E (e i) z (spectral t)) ∧
      x =ᵐ[volume] (fun t i ↦ c t (e i)) ∧ y =ᵐ[volume] (fun t i ↦ d t (e i)) ∧
      AtChart (foldFamily U) 1 (foldCoeff x) ∧
      AtChart (foldFamily U) (fricke q (NeZero.pos q)) (foldCoeff y) ∧
      Square (foldCoeff x) := by
  obtain ⟨U, x, y, hi, hw, hu, hx, hy⟩ := maskCharts
    (fun t i z ↦ Regular60.E (e i) z (spectral t))
    (fun t i ↦ c t (e i)) (fun t i ↦ d t (e i)) (fricke q (NeZero.pos q)) (by
      filter_upwards [hs] with t ht i
      simpa only [one_smul] using ht (e i))
  exact ⟨U, x, y, hu, hx, hy, hi.fold, hw.fold, square_spatial g hs e hx⟩

#print axioms square_expansion
#print axioms square_spatial
#print axioms square_infinity
#print axioms square_incident
#print axioms charts_square

open scoped ENNReal

/-- On each window Tonelli gives summability itself for the weighted majorant. -/
theorem summable_window {μ : Measure ℝ} (D : ℕ → ℝ → ℝ)
    (nn : ∀ k t, 0 ≤ D k t) (C : ℝ)
    (h : ∀ k : ℕ, Integrable (D k) μ ∧
      (∫ t, D k t ∂μ) ≤ C * (k : ℝ) ^ (1 / 2 : ℝ)) :
    ∀ᵐ t ∂μ, Summable (fun k : ℕ ↦ D k t / (k : ℝ)^2) := by
  let F := fun (k : ℕ) (t : ℝ) ↦ D k t / (k : ℝ)^2
  have hn (k : ℕ) (t : ℝ) : 0 ≤ F k t := div_nonneg (nn k t) (sq_nonneg _)
  have hi (k : ℕ) : Integrable (F k) μ := (h k).1.div_const _
  have hs : Summable (fun k ↦ ∫ t, F k t ∂μ) := by
    have hp : Summable (fun k : ℕ ↦ C * (k : ℝ) ^ ((1 / 2 : ℝ) - 2)) :=
      (Real.summable_nat_rpow.mpr (by norm_num : (1 / 2 : ℝ) - 2 < -1)).mul_left _
    refine hp.of_nonneg_of_le (fun k ↦ integral_nonneg (hn k)) ?_
    intro k
    by_cases hk : k = 0
    · subst k
      norm_num [F, Real.zero_rpow]
    have pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
    dsimp [F]
    rw [integral_div, Real.rpow_sub pos, Real.rpow_two, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (h k).2 (sq_nonneg _)
  let G := fun k t ↦ ENNReal.ofReal (F k t)
  have hm (k : ℕ) : AEMeasurable (G k) μ := (hi k).aemeasurable.ennreal_ofReal
  have hu : (∫⁻ t, ∑' k, G k t ∂μ) ≠ (⊤ : ℝ≥0∞) := by
    rw [lintegral_tsum hm]
    have he (k : ℕ) : (∫⁻ t, G k t ∂μ) = ENNReal.ofReal (∫ t, F k t ∂μ) :=
      (ofReal_integral_eq_lintegral_ofReal (hi k) (Eventually.of_forall (hn k))).symm
    rw [funext he]
    exact hs.tsum_ofReal_ne_top
  filter_upwards [ae_lt_top' (AEMeasurable.tsum hm) hu] with t ht
  simpa only [G, ENNReal.toReal_ofReal (hn _ _), F] using ENNReal.summable_toReal ht.ne

/-- Consequence for every original Square witness. No measurability of c is assumed. -/
theorem weighted_summable {c : Coeff m} (h : Square c) :
    ∀ᵐ t : ℝ, 0 < t → ∀ i, Summable (fun k : ℕ ↦
      ‖2 * (Real.sqrt k : ℂ) * c t i (Review101.idx false k)‖ ^ 2 / (k : ℝ)^2) := by
  obtain ⟨D, nn, hd, hb⟩ := h
  have hall (n : ℕ) : ∀ᵐ t : ℝ, t ∈ Ioc (0 : ℝ) (↑(n + 1 : ℕ) : ℝ) →
      Summable (fun k : ℕ ↦ D k t / (k : ℝ)^2) := by
    obtain ⟨C, hC⟩ := hd (n + 1) (by omega)
    exact (ae_restrict_iff' measurableSet_Ioc).mp (summable_window D nn C hC)
  filter_upwards [ae_all_iff.mpr hall, hb] with t ht hrow hp i
  obtain ⟨n, hn⟩ := exists_nat_gt t
  have hs := ht n ⟨hp, hn.le.trans (by push_cast; linarith)⟩
  apply hs.of_nonneg_of_le (fun _ ↦ div_nonneg (sq_nonneg _) (sq_nonneg _))
  intro k
  by_cases hk : k = 0
  · simp [hk]
  exact div_le_div_of_nonneg_right (hrow hp i k hk) (sq_nonneg _)

#print axioms price_nonneg
#print axioms split_price
#print axioms summable_window
#print axioms weighted_summable
end E06
end R8
end GoldbachBelowTwo.Hydra051.Independent
