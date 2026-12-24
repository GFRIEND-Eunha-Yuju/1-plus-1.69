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

namespace E16

variable {q m h : ℕ} [NeZero q] {d : ℤ}

/-- Use the given order of the incoming rows at every frequency, for both signs. -/
abbrev c (e : Fin m ≃ IndexB q) : Coeff m := fun t j ↦ infinityW q t (e j)

/-- At every real t the quotients at fixed integer heights are eventually equal to the
original coefficient. This does not require measurability of the chosen test height. -/
theorem measurable_infinityW (i : IndexB q) (hd : d ≠ 0) :
    Measurable (fun t : ℝ ↦ infinityW q t i d) := by
  let F : ℕ → ℝ → ℂ := fun k t ↦
    if hk : 0 < (k : ℝ) then
      RealProjection.coeff (Regular60.E i) d hk (spectral t) / Wzero t k d.natAbs
    else 0
  refine measurable_of_tendsto_metrizable (f := F) ?_ (tendsto_pi_nhds.mpr ?_)
  · intro k
    by_cases hk : 0 < (k : ℝ)
    · simp only [F, dite_eq_left hk, RealProjection.div]
      have hs : Measurable spectral := by unfold spectral; fun_prop
      exact (((RealProjection.entire i d hk).continuous.measurable.comp hs).div
        ((Packet60.entire_D q).continuous.measurable.comp hs)).div
          (Scalar208.measurable_W d.natAbs k)
    · simp only [F, dite_eq_right hk]
      exact measurable_const
  · intro t
    apply tendsto_const_nhds.congr'
    filter_upwards [Scalar208.uniform_W t (Int.natAbs_pos.mpr hd),
      eventually_gt_atTop (0 : ℕ)] with k hw hk
    have hp : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
    simp only [F, dite_eq_left hp]
    exact ((div_eq_iff hw).mpr (RealProjection.signed i hp t d hd)).symm

variable (e : Fin m ≃ IndexB q)

/-- The zero mode of printed is zero by its normalisation. -/
theorem measurable_printed (d : ℤ) (j : Fin m) :
    Measurable (fun t : ℝ ↦ printed (c e) d t j) := by
  by_cases hd : d = 0
  · simp [hd, printed, fromW]
  have hm : Measurable Review208.measureFactor := by unfold Review208.measureFactor; fun_prop
  exact (measurable_const.mul (measurable_infinityW (e j) hd)).div hm

theorem measurable_printed_pair (d l : ℤ) :
    Measurable (fun t : ℝ ↦ ∑ j, conj (printed (c e) d t j) * printed (c e) l t j) := by
  apply Finset.measurable_fun_sum
  intro j _
  exact (Complex.continuous_conj.measurable.comp (measurable_printed e d j)).mul
    (measurable_printed e l j)

/-- The raw convention erases the central parameter. Keep the printed value unchanged. -/
theorem rawF_eq (d : ℤ) (j : Fin m) (t : ℝ) :
    rawF q d t (seedEquiv q (e j)) = if t = 0 then 0 else printed (c e) d t j := by
  by_cases ht : t = 0
  · simp [ht, rawF, observe]
  rw [ite_eq_right ht]
  by_cases hd : d = 0
  · simp [hd, rawF, observe, printed, fromW]
  exact Regular60.read (e j) 1 ht hd

variable [Fintype (Review205.Seeds q)]

theorem raw_pair_eq (d l : ℤ) (t : ℝ) :
    FoldPairs.product (rawF q d) (rawF q l) t =
      if t = 0 then 0 else ∑ j, conj (printed (c e) d t j) * printed (c e) l t j := by
  unfold FoldPairs.product
  rw [← Equiv.sum_comp (e.trans (seedEquiv q))]
  by_cases ht : t = 0 <;> simp [Equiv.trans_apply, rawF_eq, ht]

include e in
theorem measurable_raw_pair (d l : ℤ) :
    Measurable (FoldPairs.product (rawF q d) (rawF q l)) := by
  have eq := funext (raw_pair_eq e d l)
  rw [eq]
  exact Measurable.ite (measurableSet_singleton (0 : ℝ)) measurable_const
    (measurable_printed_pair e d l)

theorem raw_pair_ae (d l : ℤ) :
    FoldPairs.product (rawF q d) (rawF q l) =ᵐ[volume]
      FoldPairs.product (printed (c e) d) (printed (c e) l) := by
  filter_upwards [Measure.ae_ne (volume : Measure ℝ) 0] with t ht
  rw [raw_pair_eq e d l t, ite_eq_right ht]
  rfl

/-- Both signs, with the same cusp label in the two factors and no reflection of t. -/
theorem signed_pair (b : Bool) (h n : ℕ) (t : ℝ) (ht : t ≠ 0) :
    FoldPairs.product (rawF q h) (rawF q (Review101.idx b n)) t =
      ∑ j, conj (printed (c e) h t j) * printed (c e) (Review101.idx b n) t j :=
  (raw_pair_eq e h (Review101.idx b n) t).trans (ite_eq_right ht)

variable {T : Maa} {H : HolData}

private theorem weighted_eq {L R : ℝ → ℂ} (a : L =ᵐ[volume] R)
    (b : Bool) (f : ℝ → ℂ) :
    (fun t ↦ L t * Scalar208.kernel b f t) =ᵐ[volume]
      (fun t ↦ R t * Scalar208.kernel b f t) := by
  filter_upwards [a] with t ht
  rw [ht]

private theorem value_eq {L R : ℝ → ℂ} (a : L =ᵐ[volume] R)
    (b : Bool) (f : ℝ → ℂ) : axisVal L b f = axisVal R b f := by
  unfold axisVal
  rw [integral_congr_ae (weighted_eq a b f)]

omit [NeZero q] [Fintype (Review205.Seeds q)] in
private theorem move_plus {L R : ℕ → ℝ → ℂ} (a : ∀ n, L n =ᵐ[volume] R n)
    (p : AxisPlus T H q h L) : AxisPlus T H q h R := by
  intro n hn f hf
  obtain ⟨u,v,hu,hv,hi,he⟩ := p n hn f hf
  rw [value_eq (a n) false f] at he
  exact ⟨u,v,hu,hv,hi.congr (weighted_eq (a n) false f),he⟩

omit [NeZero q] [Fintype (Review205.Seeds q)] in
private theorem move_minus {L R : ℕ → ℝ → ℂ} (a : ∀ n, L n =ᵐ[volume] R n)
    (mr : ∀ n, Measurable (R n)) (p : AxisMinus T q h L) : AxisMinus T q h R := by
  intro n hn
  refine ⟨mr n, ?_⟩
  intro f hf
  obtain ⟨u,hu,hi,he⟩ := (p n hn).2 f hf
  rw [value_eq (a n) true f] at he
  exact ⟨u,hu,hi.congr (weighted_eq (a n) true f),he⟩

theorem axisPlus_iff :
    AxisPlus T H q h (fun n ↦ FoldPairs.product (rawF q h) (rawF q n)) ↔
    AxisPlus T H q h (fun n ↦ FoldPairs.product (printed (c e) h) (printed (c e) n)) :=
  ⟨move_plus (fun n ↦ raw_pair_ae e h n), move_plus (fun n ↦ (raw_pair_ae e h n).symm)⟩

theorem axisMinus_iff :
    AxisMinus T q h (fun n ↦ FoldPairs.product (rawF q h) (rawF q (Review101.idx true n))) ↔
    AxisMinus T q h (fun n ↦ FoldPairs.product (printed (c e) h)
      (printed (c e) (Review101.idx true n))) :=
  ⟨move_minus (fun n ↦ raw_pair_ae e h (Review101.idx true n))
      (fun n ↦ measurable_printed_pair e h (Review101.idx true n)),
    move_minus (fun n ↦ (raw_pair_ae e h (Review101.idx true n)).symm)
      (fun n ↦ measurable_raw_pair e h (Review101.idx true n))⟩

/-- The two full-axis formulas on the original T,H, in the order used in Common23. -/
theorem axes_iff :
    (AxisMinus T q h (fun n ↦ FoldPairs.product (rawF q h) (rawF q (Review101.idx true n))) ∧
      AxisPlus T H q h (fun n ↦ FoldPairs.product (rawF q h) (rawF q n))) ↔
    (AxisMinus T q h (fun n t ↦ ∑ j, conj (printed (c e) h t j) *
        printed (c e) (Review101.idx true n) t j) ∧
      AxisPlus T H q h (fun n t ↦ ∑ j, conj (printed (c e) h t j) * printed (c e) n t j)) :=
  and_congr (axisMinus_iff e) (axisPlus_iff e)

/-- One order e works simultaneously for all positive left frequencies. -/
theorem same_basis :
    (∀ h : ℕ, 0 < h →
      AxisMinus T q h (fun n ↦ FoldPairs.product (rawF q h) (rawF q (Review101.idx true n))) ∧
      AxisPlus T H q h (fun n ↦ FoldPairs.product (rawF q h) (rawF q n))) ↔
    (∀ h : ℕ, 0 < h →
      AxisMinus T q h (fun n ↦ FoldPairs.product (printed (c e) h)
        (printed (c e) (Review101.idx true n))) ∧
      AxisPlus T H q h (fun n ↦ FoldPairs.product (printed (c e) h) (printed (c e) n))) :=
  forall_congr' fun _ ↦ forall_congr' fun _ ↦ axes_iff e

#print axioms measurable_infinityW
#print axioms measurable_printed
#print axioms measurable_printed_pair
#print axioms rawF_eq
#print axioms raw_pair_eq
#print axioms measurable_raw_pair
#print axioms raw_pair_ae
#print axioms signed_pair
#print axioms axisPlus_iff
#print axioms axisMinus_iff
#print axioms axes_iff
#print axioms same_basis
end E16
end R8
end GoldbachBelowTwo.Hydra051.Independent
