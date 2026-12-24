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

namespace E08
open BesselPort214.Ord.T17Paper

variable {q h n : ℕ} [NeZero q]

/-- Near a given ordinate, use its one fixed nonvanishing height. No
regularity of the choice of sampling height as a function of t is needed. -/
theorem continuous_measuredW (i : IndexB q) (hn : 0 < n) :
    Continuous (measuredW (Regular60.E i) 1 n) := by
  refine continuous_iff_continuousAt.mpr fun t => ?_
  let k := testHeight t
  have hk : 0 < k := testHeight_pos t
  have hs : Continuous spectral := by unfold spectral; fun_prop
  have ha : AnalyticAt ℂ (Axis53.A (Regular60.E i) n k) (spectral t) := by
    unfold Regular60.E
    rw [Moments60.moment_div]
    exact ((Height60.moment i n k).analyticAt _).div ((Packet60.entire_D q).analyticAt _)
      (Regular60.denominator q t)
  have hw := Axis53.disk hn hk t (spectral t) (Metric.mem_ball_self one_pos)
  have hnz : Axis53.W n k (spectral t) ≠ 0 := by
    rw [Axis53.evalW]
    simpa only [Int.natAbs_natCast] using (signed_W (Int.natCast_ne_zero.mpr hn.ne') t).1
  refine ((ha.div hw hnz).continuousAt.comp (hs.continuousAt (x := t))).congr ?_
  filter_upwards [(hw.continuousAt.comp (hs.continuousAt (x := t))).eventually_ne hnz]
    with r hr
  change Axis53.W n k (spectral r) ≠ 0 at hr
  change Axis53.A (Regular60.E i) n k (spectral r) / Axis53.W n k (spectral r) = _
  rw [div_eq_iff hr, Axis53.evalW]
  exact Height60.at_height i hn hk r

/-- The raw column retains its prescribed value at zero. -/
theorem measurable_rawF (hn : 0 < n) (S : Review205.Seeds q) :
    Measurable (fun t => rawF q n t S) := by
  obtain ⟨i,rfl⟩ := (seedEquiv q).surjective S
  have he : (fun t => rawF q n t (seedEquiv q i)) =
      fun t => if t = 0 then (0 : ℂ) else PairRead60.slot i 1 n t := by
    funext t
    split
    · next ht => simp [ht, rawF, observe]
    · next ht => exact Regular60.read i 1 ht (Int.natCast_ne_zero.mpr hn.ne')
  rw [he]
  refine Measurable.ite (measurableSet_singleton 0) measurable_const ?_
  have hd : Continuous measureFactor := by unfold measureFactor; fun_prop
  exact (measurable_const.mul (continuous_measuredW i hn).measurable).div hd.measurable

private theorem signed_reading (b : Bool) (n : ℕ) (t : ℝ) (S : Review205.Seeds q) :
    rawF q (Review101.idx b n) t S =
      Scalar208.leftCol (if b then reflPerm q else Equiv.refl _) n S t := by
  cases b
  · rfl
  · exact infinity_sign (NeZero.pos q) S t n

variable [Fintype (Review205.Seeds q)]

/-- Borel measurability of the unweighted product at the identity chart. -/
theorem measurable_product (hh : 0 < h) (hn : 0 < n) (b : Bool) :
    Measurable (FoldPairs.product (rawF q h) (rawF q (Review101.idx b n))) := by
  unfold FoldPairs.product
  refine Finset.measurable_fun_sum _ fun i _ => ?_
  simp_rw [signed_reading]
  exact (Complex.continuous_conj.measurable.comp (measurable_rawF hh i)).mul
    (measurable_rawF hn ((if b then reflPerm q else Equiv.refl _) i))

/-- The two diagonal bounds are transported to identity-chart columns.
For negative frequency the right column uses the reflected seed numbering. -/
theorem integrable_product (u : Topa24) (g : R7.GRH)
    (hh : 0 < h) (hn : 0 < n) (b : Bool) {f : ℝ → ℂ} (hf : FoldPairs.test f) :
    Integrable (fun t => FoldPairs.product (rawF q h) (rawF q (Review101.idx b n)) t *
      Scalar208.kernel b f t) := by
  have hp := (Transfer37.page_of_whole (estimate24 u)).lemma24
  obtain ⟨C,_,cols⟩ := Axis53.recover (Cut59.raw60 g) _ (show (0:ℝ) < 1/4 by norm_num)
  have hq := NeZero.pos q
  let J := Equiv.refl (Review205.Seeds q)
  let K := if b then reflPerm q else J
  have dl := (cols q hq h hh).diag hq hh J
  have dr := (cols q hq n hn).diag hq hn K
  let P := fun w => regular b w ∧
    Integrable (fun t => FoldPairs.product (rawF q h) (rawF q (Review101.idx b n)) t *
      Scalar208.kernel b w t)
  suffices P f from this.2
  refine pieces (P := P) ?_ ?_ hf.1 hf.2.1 hf.2.2
  · intro X hx B w hw
    refine ⟨regular_bump hx hw b, ?_⟩
    obtain ⟨G,L,H,_,_,est⟩ := hp.uniform_printed B
    have bounds := (((est X hx w hw).sign b).axis hx).real hx
    have major := Scalar208.from_positive (F := Scalar208.kernel b w) hx (le_max_left 1 G)
      (le_max_left 0 (max L H)) (show 0 ≤ (1/4 : ℝ) by norm_num) (by norm_num)
      (fun t _ => congrArg norm (Scalar208.kernel_even b w t)) bounds.1 bounds.2
    let R := Scalar208.prod (Scalar208.leftCol J h) (Scalar208.leftCol K n)
      (Scalar208.kernel b w)
    have hm (i : Review205.Seeds q) : AEStronglyMeasurable (R i) volume := by
      exact (((Complex.continuous_conj.measurable.comp (measurable_rawF hh (J i))).mul
        (measurable_rawF hn (K i))).mul
        (Scalar208.kernel_meas hw.1.continuous.measurable b)).aestronglyMeasurable
    have hi := (Scalar208.trace_bound hx (le_max_left 1 G) (le_max_left 0 (max L H))
      (show 0 ≤ (1/4 : ℝ) by norm_num) hm dl dr major).1
    have he : (fun t => FoldPairs.product (rawF q h) (rawF q (Review101.idx b n)) t *
        Scalar208.kernel b w t) = fun t => ∑ i, R i t := by
      funext t
      rw [FoldPairs.product, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [signed_reading]
      rfl
    rw [he]
    exact integrable_finsetSum (f := R) Finset.univ (fun i _ => hi i)
  · intro a c ha hc
    obtain ⟨reg,add⟩ := ha.1.add hc.1
    refine ⟨reg, ?_⟩
    simp only [add, mul_add]
    exact ha.2.add hc.2

/-- Whole real axis, both frequencies read at infinity, with either sign. -/
theorem same_cusp (q : ℕ) [NeZero q] [Fintype (Review205.Seeds q)]
    (h n : ℕ) (hh : 0 < h) (hn : 0 < n) (b : Bool) (f : ℝ → ℂ) (hf : FoldPairs.test f)
    (u : Topa24) (g : R7.GRH) :
    Measurable (FoldPairs.product (rawF q h) (rawF q (Review101.idx b n))) ∧
    Integrable (fun t => FoldPairs.product (rawF q h) (rawF q (Review101.idx b n)) t *
      Scalar208.kernel b f t) :=
  ⟨measurable_product hh hn b, integrable_product u g hh hn b hf⟩

end E08
end R8
end GoldbachBelowTwo.Hydra051.Independent
