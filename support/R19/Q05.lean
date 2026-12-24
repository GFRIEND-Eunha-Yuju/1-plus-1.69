import Finish18
import Matrices18
import Local18
import Anchor17
import Printed17
import Final17
import Pinned16
import Disjoint15
import Article15
import Journal14
import Printed13
import I14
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
namespace R19
open R18
open R17
open R16
open R15
open R14
open R13
open R12
open R9 R10 R11
open R7 R7.Published
open R6 R6.Sources R6.Page Article4 Article5 FullTest

open GoldbachBelowTwo.External.Zhu.A10.CuspPair
open GoldbachBelowTwo.Spectral.R1
open Reverse64.Phase R8 R10.Journal R10.Kuz R11.Sampling R11.H10 R14.Fixed14
open Pairing ClassicalSeries Moves Papers

namespace Q05

variable {f g : ℝ → ℂ}

theorem test_zero : FoldPairs.test (0 : ℝ → ℂ) :=
  ⟨contDiff_const, HasCompactSupport.zero, by simp⟩

theorem test_add (hf : FoldPairs.test f) (hg : FoldPairs.test g) :
    FoldPairs.test (f + g) :=
  B15.test_add hf hg

theorem test_smul (a : ℂ) (hf : FoldPairs.test f) : FoldPairs.test (a • f) :=
  B15.test_smul hf a

theorem test_sum {ι : Type*} (I : Finset ι) (F : ι → ℝ → ℂ)
    (hF : ∀ i ∈ I, FoldPairs.test (F i)) :
    FoldPairs.test (∑ i ∈ I, F i) := by
  induction I using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using test_zero
  | @insert i I hi ih =>
    rw [Finset.sum_insert hi]
    exact test_add (hF i (Finset.mem_insert_self i I))
      (ih fun j hj => hF j (Finset.mem_insert_of_mem hj))

/- The private extension argument in R16.M07 also applies to the mixed chart.
   The discrete spectrum can contain the central parameter, so we need equality
   there as well as on the punctured neighbourhood. -/
private theorem extend_zero {F G : ℂ → ℂ} (hF : ContinuousAt F 0) (hG : ContinuousAt G 0)
    (e : ∀ z : ℂ, z ≠ 0 → F z = G z) (t : ℂ) : F t = G t := by
  by_cases ht : t = 0
  · subst t
    refine tendsto_nhds_unique (continuousAt_iff_punctured_nhds.mp hF) ?_
    refine (continuousAt_iff_punctured_nhds.mp hG).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact (e z hz).symm
  exact e t ht

private theorem kernel_add (b : Bool) (hf : FoldPairs.test f) (hg : FoldPairs.test g) (t : ℂ) :
    kernel151 b (f + g) t = kernel151 b f t + kernel151 b g t := by
  cases b
  · refine extend_zero (cont_zero (test_add hf hg)) ((cont_zero hf).add (cont_zero hg)) ?_ t
    intro z hz
    simpa only [Pi.add_apply, kernel151, Z216.Fold.Print.T17.transform, Bool.false_eq_true,
      ite_false, ite_eq_right hz] using B15.transform_add hf hg hz
  · exact B16.transform_true_add hf hg t

private theorem kernel_smul (b : Bool) (a : ℂ) (hf : FoldPairs.test f) (t : ℂ) :
    kernel151 b (a • f) t = a * kernel151 b f t := by
  cases b
  · refine extend_zero (cont_zero (test_smul a hf))
      ((continuousAt_const (y := a)).mul (cont_zero hf)) ?_ t
    intro z hz
    simpa only [Pi.mul_apply, kernel151, Z216.Fold.Print.T17.transform, Bool.false_eq_true,
      ite_false, ite_eq_right hz] using B15.transform_smul f a hz
  · exact B16.transform_true_smul a f t

variable {q h n : ℕ} [NeZero q]

private theorem continuous_part (J : Incident q) (b : Bool) (h n : ℕ) (hf : FoldPairs.test f) :
    Integrable (H12.weighted J b h n (kernel151 b f)) ∧
    Kuz.continuous J b h n (Kuz.transform b f) =
      (1 / (4 * Real.pi) : ℂ) * ∫ t : ℝ, H12.weighted J b h n (kernel151 b f) t := by
  rw [Kuz.normalized]
  have it := H12.term_integrable J b Proven.topa hf h n
  exact ⟨H12.weighted_integrable J b h n _ it, H12.continuous_eq J b h n _ it⟩

private theorem hol_part (D : Original.Bases) (s : Rotate.Infinity D) (b : Bool)
    (hh : 0 < h) (hn : 0 < n) (hf : FoldPairs.test f) :
    HasSum (H11.row q (D.atQ q).H b f h n) (Kuz.hol q (D.atQ q).H b h n f) := by
  rw [H11.hol_eq]
  exact (H11.row_sum (selected (classical_large (unpack (Rotate.sieve D s))))
    (D.atQ q).area b hh hn hf).hasSum

/-- Additivity of the mixed spectral side for both signs. -/
theorem side_add (D : Original.Bases) (s : Rotate.Infinity D) (b : Bool)
    (hh : 0 < h) (hn : 0 < n) (hf : FoldPairs.test f) (hg : FoldPairs.test g) :
    R11.Moves.side (D q) (D.atQ q).H (D.atQ q).J b (f + g) h n =
      R11.Moves.side (D q) (D.atQ q).H (D.atQ q).J b f h n +
      R11.Moves.side (D q) (D.atQ q).H (D.atQ q).J b g h n := by
  have m := fun {x : ℝ → ℂ} (hx : FoldPairs.test x) =>
    H17.hasSum (D q) Proven.topa (Rotate.sieve D s) b h n hx
  have dm := (m (test_add hf hg)).unique ((m hf).add (m hg) |>.congr_fun (by
    intro i
    simp only [H17.term, H17.weight, Kuz.normalized, kernel_add b hf hg, add_div, mul_add]))
  let J := (D.atQ q).J
  have dc : Kuz.continuous J b h n (Kuz.transform b (f + g)) =
      Kuz.continuous J b h n (Kuz.transform b f) +
      Kuz.continuous J b h n (Kuz.transform b g) := by
    obtain ⟨ifn, ef⟩ := continuous_part J b h n hf
    obtain ⟨ign, eg⟩ := continuous_part J b h n hg
    rw [(continuous_part J b h n (test_add hf hg)).2, ef, eg,
      ← mul_add, ← integral_add ifn ign]
    simp only [H12.weighted, kernel_add b hf hg, add_div, mul_add]
  have r := fun {x : ℝ → ℂ} (hx : FoldPairs.test x) => hol_part (q := q) D s b hh hn hx
  have dr := (r (test_add hf hg)).unique ((r hf).add (r hg) |>.congr_fun (by
    intro k
    cases b <;> simp [H11.row, H11.weight, B15.holo_add hf hg, mul_add, add_mul]))
  unfold R11.Moves.side
  rw [dm, dc, dr]
  abel

/-- Complex homogeneity, including the central value of the J transform. -/
theorem side_smul (D : Original.Bases) (s : Rotate.Infinity D) (b : Bool)
    (hh : 0 < h) (hn : 0 < n) (a : ℂ) (hf : FoldPairs.test f) :
    R11.Moves.side (D q) (D.atQ q).H (D.atQ q).J b (a • f) h n =
      a * R11.Moves.side (D q) (D.atQ q).H (D.atQ q).J b f h n := by
  have m := fun {x : ℝ → ℂ} (hx : FoldPairs.test x) =>
    H17.hasSum (D q) Proven.topa (Rotate.sieve D s) b h n hx
  have dm := (m (test_smul a hf)).unique (((m hf).mul_left a).congr_fun (by
    intro i
    simp only [H17.term, H17.weight, Kuz.normalized, kernel_smul b a hf, mul_div_assoc]
    ring))
  let J := (D.atQ q).J
  have dc : Kuz.continuous J b h n (Kuz.transform b (a • f)) =
      a * Kuz.continuous J b h n (Kuz.transform b f) := by
    rw [(continuous_part J b h n (test_smul a hf)).2, (continuous_part J b h n hf).2,
      mul_left_comm a]
    apply congrArg ((1 / (4 * Real.pi) : ℂ) * ·)
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact Eventually.of_forall fun t => by
      simp only [H12.weighted, kernel_smul b a hf, mul_div_assoc]
      ring
  have r := fun {x : ℝ → ℂ} (hx : FoldPairs.test x) => hol_part (q := q) D s b hh hn hx
  have dr := (r (test_smul a hf)).unique (((r hf).mul_left a).congr_fun (by
    intro k
    cases b
    · simp only [H11.row, H11.weight, Bool.false_eq_true, ite_false, B15.holo_smul]
      ring
    · simp [H11.row]))
  unfold R11.Moves.side
  rw [dm, dc, dr, mul_add, mul_add]

theorem side_zero (D : Original.Bases) (s : Rotate.Infinity D) (b : Bool)
    (hh : 0 < h) (hn : 0 < n) :
    R11.Moves.side (D q) (D.atQ q).H (D.atQ q).J b 0 h n = 0 := by
  simpa only [zero_smul, zero_mul] using side_smul (q := q) D s b hh hn 0 test_zero

theorem side_sum (D : Original.Bases) (s : Rotate.Infinity D) (b : Bool)
    (hh : 0 < h) (hn : 0 < n) {ι : Type*} (I : Finset ι) (F : ι → ℝ → ℂ)
    (hF : ∀ i ∈ I, FoldPairs.test (F i)) :
    R11.Moves.side (D q) (D.atQ q).H (D.atQ q).J b (∑ i ∈ I, F i) h n =
      ∑ i ∈ I, R11.Moves.side (D q) (D.atQ q).H (D.atQ q).J b (F i) h n := by
  induction I using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    exact side_zero D s b hh hn
  | @insert i I hi ih =>
    have hI := fun j (hj : j ∈ I) => hF j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      side_add D s b hh hn (hF i (Finset.mem_insert_self i I)) (test_sum I F hI), ih hI]

theorem test_sum_smul {ι : Type*} (I : Finset ι) (a : ι → ℂ) (F : ι → ℝ → ℂ)
    (hF : ∀ i ∈ I, FoldPairs.test (F i)) :
    FoldPairs.test (∑ i ∈ I, a i • F i) :=
  test_sum I (fun i => a i • F i) fun i hi => test_smul (a i) (hF i hi)

theorem side_sum_smul (D : Original.Bases) (s : Rotate.Infinity D) (b : Bool)
    (hh : 0 < h) (hn : 0 < n) {ι : Type*} (I : Finset ι) (a : ι → ℂ) (F : ι → ℝ → ℂ)
    (hF : ∀ i ∈ I, FoldPairs.test (F i)) :
    R11.Moves.side (D q) (D.atQ q).H (D.atQ q).J b (∑ i ∈ I, a i • F i) h n =
      ∑ i ∈ I, a i * R11.Moves.side (D q) (D.atQ q).H (D.atQ q).J b (F i) h n := by
  rw [side_sum D s b hh hn I (fun i => a i • F i) (fun i hi => test_smul (a i) (hF i hi))]
  exact Finset.sum_congr rfl fun i hi => side_smul D s b hh hn (a i) (hF i hi)

/-- The domain enforces exactly the test condition used in the series and integral estimates. -/
def testSpace : Submodule ℂ (ℝ → ℂ) where
  carrier := {x | FoldPairs.test x}
  zero_mem' := test_zero
  add_mem' := fun {_ _} hx hy => test_add hx hy
  smul_mem' := fun a _ hx => test_smul a hx

/-- The mixed spectral functional, with no geometric identity as an input. -/
def sideLinear (D : Original.Bases) (s : Rotate.Infinity D) (q : ℕ) [NeZero q] (b : Bool)
    (hh : 0 < h) (hn : 0 < n) : testSpace →ₗ[ℂ] ℂ where
  toFun x := R11.Moves.side (D q) (D.atQ q).H (D.atQ q).J b x.val h n
  map_add' x y := side_add (q := q) (f := x.val) (g := y.val) D s b hh hn x.property y.property
  map_smul' a x := side_smul (q := q) (f := x.val) D s b hh hn a x.property

theorem sideLinear_apply (D : Original.Bases) (s : Rotate.Infinity D) (q : ℕ) [NeZero q]
    (b : Bool) (hh : 0 < h) (hn : 0 < n) (x : testSpace) :
    sideLinear D s q b hh hn x =
      R11.Moves.side (D q) (D.atQ q).H (D.atQ q).J b x.val h n := rfl

#print axioms test_sum_smul
#print axioms side_sum_smul
#print axioms testSpace
#print axioms sideLinear
#print axioms sideLinear_apply
#print axioms test_zero
#print axioms test_add
#print axioms test_smul
#print axioms test_sum
#print axioms extend_zero
#print axioms kernel_add
#print axioms kernel_smul
#print axioms continuous_part
#print axioms hol_part
#print axioms side_add
#print axioms side_smul
#print axioms side_zero
#print axioms side_sum

end Q05
end R19
end GoldbachBelowTwo.Hydra051.Independent
