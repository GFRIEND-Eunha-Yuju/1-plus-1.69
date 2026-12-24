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

namespace E03

/-- Integrate a linear majorant on the whole symmetric window, including V = 1. -/
private theorem linear_window {f : ℝ → ℝ} {K : ℝ} (hk : 0 ≤ K)
    (hf : AEStronglyMeasurable f volume) (hn : ∀ t, 0 ≤ f t)
    (hb : ∀ᵐ t : ℝ, f t ≤ K * (1 + |t|)) (V : ℝ) (hv : 1 ≤ V) :
    IntegrableOn f (Icc (-V) V) ∧ (∫ t in Icc (-V) V, f t) ≤ 4 * K * V^2 := by
  have hw : ∀ᵐ t ∂volume.restrict (Icc (-V) V), f t ≤ K * (2 * V) := by
    filter_upwards [ae_restrict_of_ae hb, ae_restrict_mem measurableSet_Icc] with t ht hm
    have ha : |t| ≤ V := abs_le.mpr hm
    exact ht.trans (mul_le_mul_of_nonneg_left (by linarith) hk)
  have hc : IntegrableOn (fun _ : ℝ => K * (2 * V)) (Icc (-V) V) :=
    integrableOn_const isCompact_Icc.measure_ne_top
  have hi : IntegrableOn f (Icc (-V) V) := by
    refine Integrable.mono' hc hf.restrict ?_
    filter_upwards [hw] with t ht
    rwa [Real.norm_of_nonneg (hn t)]
  refine ⟨hi, (integral_mono_ae hi hc hw).trans_eq ?_⟩
  rw [setIntegral_const, Real.volume_real_Icc, max_eq_left (by linarith : 0 ≤ V - -V),
    smul_eq_mul]
  ring

variable {q : ℕ} [NeZero q] [Fintype (Review205.Seeds q)]

/-- Reflection permutes the incoming cusps. No parity assumption on a single row. -/
theorem raw_square_sign (b : Bool) (n : ℕ) (t : ℝ) :
    squareCol (rawF q (Review101.idx b n)) t = squareCol (rawF q n) t := by
  cases b
  · rfl
  · unfold squareCol
    rw [← Equiv.sum_comp (seedEquiv q), ← Equiv.sum_comp (seedEquiv q)
      (fun i => ‖rawF q n t i‖ ^ 2)]
    refine Eq.trans ?_ (Equiv.sum_comp (NegHeight61.mirror q)
      (fun i => ‖rawF q n t (seedEquiv q i)‖ ^ 2))
    exact Finset.sum_congr rfl fun i _ =>
      congrArg (fun z : ℂ => ‖z‖ ^ 2) (NegHeight61.observe_mirror i n t)

/-- A single exponent suffices since the diagonal constant may depend on q and n. -/
theorem symmetric (g : R7.GRH) {n : ℕ} (hn : 0 < n) :
    SymmetricBound (rawF q n) := by
  obtain ⟨C,hC,h⟩ := Axis53.recover (Cut59.raw60 g) 1 one_pos
  obtain ⟨hm,hb⟩ := BMAt.transport (NeZero.pos q) hn (h q (NeZero.pos q) n hn)
    (Equiv.refl (Review205.Seeds q))
  let K := C * ((q : ℝ) * (n : ℝ)^2) * (Nat.gcd n (Scalar208.root q) : ℝ) /
    (Scalar208.root q : ℝ)
  refine ⟨4 * K, linear_window (K := K) (by unfold K; positivity) ?_ ?_ ?_⟩
  · exact Finset.aestronglyMeasurable_fun_sum (f := fun i t => ‖rawF q n t i‖ ^ 2)
      Finset.univ fun i _ => (hm i).norm.pow 2
  · exact fun t => Finset.sum_nonneg fun i _ => sq_nonneg _
  · filter_upwards [hb] with t ht
    rw [Real.rpow_one] at ht
    exact ht.trans_eq (by unfold K; ring)

/-- Both signs use the same positive-frequency symmetric majorant. -/
theorem signed (g : R7.GRH) (b : Bool) {n : ℕ} (hn : 0 < n) :
    ContEstimate (col q 1 (Review101.idx b n)) := by
  obtain ⟨C,h⟩ := symmetric (q := q) g hn
  apply contEstimate_of_symmetric (rawF q n) _ h
  intro t
  rw [squareCol_rawF, raw_square_sign b n t, raw_square_sign b n (-t)]

/-- Exactly the two continuous conjuncts of FDiagonal, for any enumeration. -/
theorem continuous (g : R7.GRH) (q : ℕ) [NeZero q] (h : ℕ) (hh : 0 < h) :
    ∀ [Fintype (Review205.Seeds q)], ContEstimate (col q 1 h) ∧
      ∀ j : ℕ, ContEstimate (col q 1 (Review101.idx true (j+1))) := by
  intro inst
  exact ⟨signed g false hh, fun j => signed g true (Nat.succ_pos j)⟩

/-- Under GRH the remaining requirements of the original FDiagonal are discrete. -/
theorem fDiagonal_iff (g : R7.GRH) (F : Maa) (q : ℕ) [NeZero q] (h : ℕ) (hh : 0 < h) :
    FDiagonal F q h ↔ (∀ i, 0 < F.ev i) ∧ DiscEstimate F false h ∧
      ∀ j, DiscEstimate F true (j+1) := by
  constructor
  · intro d
    let : Finite (Review205.Seeds q) := finite_seeds (NeZero.pos q)
    let : Fintype (Review205.Seeds q) := Fintype.ofFinite _
    obtain ⟨hp,hl,hr,_⟩ := d
    exact ⟨hp,hl,hr⟩
  · rintro ⟨hp,hl,hr⟩ inst
    exact ⟨hp,hl,hr,continuous g q h hh⟩

#print axioms raw_square_sign
#print axioms symmetric
#print axioms signed
#print axioms continuous
#print axioms fDiagonal_iff
end E03
end R8
end GoldbachBelowTwo.Hydra051.Independent
