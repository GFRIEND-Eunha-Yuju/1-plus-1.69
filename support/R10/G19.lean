import Same9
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
namespace R10
open R9
open R7 R7.Published
open R6 R6.Sources R6.Page Article4 Article5 FullTest

namespace G19
open R8

variable {q : ℕ} [NeZero q]

/-- The constant is chosen after the level, before any frequency or spectral window. -/
theorem fixed_A (q : ℕ) [NeZero q] :
    ∃ A : ℝ, 0 < A ∧ ∀ n : ℕ, 0 < n → BMAt A (1 / 4) q n := by
  obtain ⟨E, hE, inv⟩ := R9.F06.partial_fixed q
  exact R9.F06.fixed_bm hE inv

/-- Local version of the R8 seed estimate. Intersect over frequencies only. -/
theorem seed_bound_fixed (q : ℕ) [NeZero q] :
    ∃ A : ℝ, 0 < A ∧ ∀ᵐ t : ℝ, ∀ k : ℕ, 0 < k → ∀ i : Review205.Seeds q,
      ‖observe critical i 1 k t‖ ^ 2 ≤ E06.price q A t * (k : ℝ) ^ (1 / 2 : ℝ) := by
  obtain ⟨A, hA, h⟩ := fixed_A q
  refine ⟨A, hA, ae_all_iff.mpr ?_⟩
  intro k
  by_cases hk : 0 < k
  · have hq := NeZero.pos q
    have hd := Scalar208.root_pos hq
    filter_upwards [((h k hk).transport hq hk (seedEquiv q)).2] with t ht _ i
    obtain ⟨a, rfl⟩ := (seedEquiv q).surjective i
    have hs := Finset.single_le_sum
      (f := fun j ↦ ‖Scalar208.leftCol (seedEquiv q) k j t‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ a)
    rw [← E06.split_price]
    refine (hs.trans ht).trans ((div_le_iff₀ (Nat.cast_pos.mpr hd)).mpr ?_)
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.gcd_le_right k hd) (by positivity)
  · exact Eventually.of_forall fun _ hpos ↦ (hk hpos).elim

/-- Both branches of the original enumeration, using the same fixed-level price. -/
theorem squared (q : ℕ) [NeZero q] : Independent.Square (E02.c q) := by
  obtain ⟨A, hA, hb⟩ := seed_bound_fixed q
  apply E06.square_of_price hA q
  have neg := (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving
  filter_upwards [hb, neg.ae hb] with t hp hn ht j k hk
  rw [E02.printed_eq_col q (E02.charts q).1 ht (Int.natCast_ne_zero.mpr hk)]
  unfold FoldPairs.col
  split
  · simpa only [E06.price, abs_neg] using hn k (Nat.pos_of_ne_zero hk) (E02.enum q j).1
  · exact hp k (Nat.pos_of_ne_zero hk) (E02.enum q j).1

#print axioms fixed_A
#print axioms seed_bound_fixed
#print axioms squared

-- R8.E03.linear_window is private. Repeat its integration argument here.
/-- Integrate a linear majorant on the whole symmetric window, including V = 1. -/
private theorem linear_window {f : ℝ → ℝ} {K : ℝ} (hk : 0 ≤ K)
    (hf : AEStronglyMeasurable f volume) (hn : ∀ t, 0 ≤ f t)
    (hb : ∀ᵐ t : ℝ, f t ≤ K * (1 + |t|)) (V : ℝ) (hv : 1 ≤ V) :
    IntegrableOn f (Icc (-V) V) ∧ (∫ t in Icc (-V) V, f t) ≤ 4 * K * V^2 := by
  have hw : ∀ᵐ t ∂volume.restrict (Icc (-V) V), f t ≤ K * (2 * V) := by
    filter_upwards [ae_restrict_of_ae hb, ae_restrict_mem measurableSet_Icc] with t ht hm
    have ha : |t| ≤ V := abs_le.mpr hm
    exact ht.trans (mul_le_mul_of_nonneg_left (by linarith) hk)
  have hc : IntegrableOn (fun _ : ℝ ↦ K * (2 * V)) (Icc (-V) V) :=
    integrableOn_const isCompact_Icc.measure_ne_top
  have hi : IntegrableOn f (Icc (-V) V) := by
    refine Integrable.mono' hc hf.restrict ?_
    filter_upwards [hw] with t ht
    rwa [Real.norm_of_nonneg (hn t)]
  refine ⟨hi, (integral_mono_ae hi hc hw).trans_eq ?_⟩
  rw [setIntegral_const, Real.volume_real_Icc, max_eq_left (by linarith : 0 ≤ V - -V),
    smul_eq_mul]
  ring

/-- On a fixed level the quarter power in time is bounded by a linear weight. -/
theorem symmetric_fixed [Fintype (Review205.Seeds q)] {n : ℕ} (hn : 0 < n) :
    SymmetricBound (rawF q n) := by
  obtain ⟨A, hA, h⟩ := fixed_A q
  obtain ⟨hm, hb⟩ := BMAt.transport (NeZero.pos q) hn (h n hn)
    (Equiv.refl (Review205.Seeds q))
  let K := A * ((q : ℝ) * (n : ℝ)^2) ^ (1 / 4 : ℝ) * (Nat.gcd n (Scalar208.root q) : ℝ) /
    (Scalar208.root q : ℝ)
  refine ⟨4 * K, linear_window (K := K) (by unfold K; positivity) ?_ ?_ ?_⟩
  · exact Finset.aestronglyMeasurable_fun_sum (f := fun i t ↦ ‖rawF q n t i‖ ^ 2)
      Finset.univ fun i _ ↦ (hm i).norm.pow 2
  · exact fun t ↦ Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  · filter_upwards [hb] with t ht
    have ht1 : 1 ≤ 1 + |t| := le_add_of_nonneg_right (abs_nonneg t)
    have ht4 : (1 + |t|) ^ (1 / 4 : ℝ) ≤ 1 + |t| :=
      (Real.rpow_le_rpow_of_exponent_le ht1 (by norm_num : (1 / 4 : ℝ) ≤ 1)).trans_eq
        (Real.rpow_one _)
    refine ht.trans (le_trans (b := K * (1 + |t|) ^ (1 / 4 : ℝ)) ?_
      (mul_le_mul_of_nonneg_left ht4 (by unfold K; positivity)))
    unfold K
    rw [Real.mul_rpow (by positivity : 0 ≤ (q : ℝ) * (n : ℝ)^2)
      (by positivity : 0 ≤ 1 + |t|)]
    exact le_of_eq (by ring)

/-- Reflection acts on the full cusp sum, for both signs. -/
theorem signed_fixed [Fintype (Review205.Seeds q)] (b : Bool) {n : ℕ} (hn : 0 < n) :
    ContEstimate (col q 1 (Review101.idx b n)) := by
  obtain ⟨C, h⟩ := symmetric_fixed (q := q) hn
  apply contEstimate_of_symmetric (rawF q n) _ h
  intro t
  rw [squareCol_rawF, E03.raw_square_sign b n t, E03.raw_square_sign b n (-t)]

/-- Keep the discrete large sieve and every enumeration in the original FDiagonal. -/
theorem diagonal_all (s : Sieve) (L : Bare q) {h : ℕ} (hh : 0 < h) :
    FDiagonal L.F q h := by
  intro inst
  obtain ⟨a, b⟩ := E04.discrete s L hh
  exact ⟨L.rows.positive, a, b, signed_fixed false hh, fun j ↦ signed_fixed true (Nat.succ_pos j)⟩

/-- Transfer the continuous estimate to the original printed coefficients as in R8.Atlas8. -/
theorem cont_printed (b : Bool) {n : ℕ} (hn : 0 < n) :
    ContEstimate (printed (E02.c q) (Review101.idx b n)) := by
  let : Finite (Review205.Seeds q) := finite_seeds (NeZero.pos q)
  let : Fintype (Review205.Seeds q) := Fintype.ofFinite _
  obtain ⟨C,hC,H⟩ := signed_fixed (q := q) b hn
  have e : squareCol (printed (E02.c q) (Review101.idx b n)) =ᵐ[plusMeasure]
      squareCol (col q 1 (Review101.idx b n)) := by
    filter_upwards [ae_restrict_mem (measurableSet_Ioi (a:=(0:ℝ)))] with t ht
    unfold squareCol
    rw [← Equiv.sum_comp (E02.enum q) (fun i ↦ ‖col q 1 (Review101.idx b n) t i‖ ^ 2)]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [E02.printed_eq_col q (E02.charts q).1 ht (idx_ne b hn)]
  refine ⟨C,hC,?_⟩
  intro V hV
  obtain ⟨hi,he⟩ := H V hV
  exact ⟨hi.congr (ae_restrict_of_ae e.symm),(integral_congr_ae (ae_restrict_of_ae e)).trans_le he⟩

theorem diagonals_all (s : Sieve) (L : Bare q) {h : ℕ} (hh : 0 < h) :
    Diagonals L.F h (printed (E02.c q) h)
      (fun j ↦ printed (E02.c q) (Review101.idx true (j+1))) := by
  obtain ⟨a,b⟩ := E04.discrete s L hh
  exact ⟨L.rows.positive,a,b,cont_printed false hh,fun j ↦ cont_printed true (Nat.succ_pos j)⟩

#check @squared
#check @diagonal_all
#check @diagonals_all
#print axioms symmetric_fixed
#print axioms signed_fixed
#print axioms cont_printed
#print axioms diagonal_all
#print axioms diagonals_all

end G19
end R10
end GoldbachBelowTwo.Hydra051.Independent
