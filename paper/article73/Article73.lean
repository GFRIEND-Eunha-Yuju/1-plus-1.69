import Article72
import Article65
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 6500000
set_option maxRecDepth 150000
noncomputable section
open scoped UpperHalfPlane MatrixGroups Classical ContDiff ComplexConjugate
open Filter Topology MeasureTheory GoldbachBelowTwo.V7Port.Spectral
open Review207.Budget.Fold.Journal Review207.Budget.Fold.Journal.Book
open Z216.Fold.Print.T17 Z216.Fold.Modes.Edge051 Review200.PrintedRaw Geo208.BookSieve
open Audit236 Geo208.BookSieve.Grid212 BesselPort214.Ord.T17Paper
open Z216.Fold.Print (realLine)
open GoldbachBelowTwo.Audit209.Budget (HeightDiagonals)
namespace GoldbachBelowTwo.Hydra051
open DirichletCharacter Audit217 Satake Window Paper39 FixedP WitnessMove
open Calibration Calibration.Split
open FoldPairs Transfer37
open Review207.Scalar216 (endpoint P26)
open Audit255.Paper12 (lhs)
open FoldPairs.EKBlock FoldPairs.ReadLine FoldPairs.RaySum Review208
open Bridge38
open Bridge39
open Bridge40
open Forum40 Bridge41
open Joint41
open Review207.Scalar216 (rate14)
open FoldPairs.ReadLine Review208 Bridge38 Bridge39 Bridge40 Forum40 Bridge41 Joint41
open GoldbachBelowTwo.Zhu
namespace Cut59
open Shift56 Column51 Single49 Axis53
open GoldbachBelowTwo.V7Port.Lichtman (card_divisors_le_rpow)
open Review207.Scalar216 (gap_iff_theta)
open Review189 Review161 PairRead60 Gauge62
open RealCut68


/- Construct the sieve before constructing Source62. The zero test here is a scalar identity. -/
private def cutoff73 (X : ℝ) (a : ℕ → ℂ) (n : ℕ) : ℂ :=
  if n ∈ dyadic X then a n else 0

private theorem cutoff73_support {X : ℝ} (hX : 1/2 ≤ X) (a : ℕ → ℂ) (n : ℕ)
    (hn : cutoff73 X a n ≠ 0) : X < (n:ℝ) ∧ (n:ℝ) ≤ 2*X := by
  apply (dyadic_ends n hX).mp
  by_contra h
  exact hn (if_neg h)

private theorem cutoff73_norm (X : ℝ) (a : ℕ → ℂ) :
    (∑' n : ℕ, ‖cutoff73 X a n‖^2) = ∑ n ∈ dyadic X, ‖a n‖^2 := by
  rw [tsum_eq_sum (s := dyadic X)]
  · refine Finset.sum_congr rfl fun n hn => ?_
    rw [cutoff73, if_pos hn]
  · intro n hn
    simp [cutoff73, hn]

private theorem cutoff73_form {ι : Type} (S : Finset ι) (W : ι → ℝ)
    (x : ι → ℕ → ℂ) (X : ℝ) (a : ℕ → ℂ) :
    form22 S W x X (cutoff73 X a) = form22 S W x X a := by
  unfold form22
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : (∑ n ∈ dyadic X, cutoff73 X a n * x i n) =
      ∑ n ∈ dyadic X, a n * x i n := by
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [cutoff73, if_pos hn]
  rw [e]

/-- The same zero-test table suffices for both existential witnesses of
`Local39`. Truncation costs no constant and keeps the endpoint X = 1/2. -/
theorem local39_of_scalar73 (tr : Scalar63) (r : Raw39) : WitnessMove.Local39 := by
  intro δ hδ
  obtain ⟨C,bands⟩ := r δ hδ
  refine ⟨C,?_⟩
  intro q hq σ hσ Y hY X hX a
  obtain ⟨F,K,b0,ei,ew,p⟩ := frame65 tr q hq
  have bi : AtM (table F K) q 1 := ⟨b0,fun i => ei.read (b0.pos i) K⟩
  have bw : AtM (table F K) q (sigmaCusp q 1) := ⟨b0,fun i => ew.read (b0.pos i) K⟩
  have b : AtM (table F K) q σ := by
    rcases hσ with rfl | rfl
    · exact bi
    · exact bw
  obtain ⟨hm,hh⟩ := bands q hq σ hσ Y (by linarith) X hX
    (cutoff73 X a) (cutoff73_support hX a)
  refine ⟨⟨table F K,b,?_⟩,⟨F,K,p,?_⟩⟩
  · simpa only [cutoff73_form, cutoff73_norm] using hm (table F K) b
  · simpa only [cutoff73_form, cutoff73_norm] using hh F K p


/-- Only the unshifted scalar formula, not a joint truncation. Still conditional. -/
theorem exact_article73
    (T24 : ∃ C G L H : ℝ,
    ∀ X Y : ℝ, 0 < X → 0 < Y → C*Y < X → ∀ g, Test24 X Y g →
    ∀ t : ℝ, 0 < t → Est24 G L H X Y t (tildeJ g t) ∧ Est24 G L H X Y t (checkK g t))
    (trace : Fricke64.Formula) (sieve : Raw39)
    (R27 : Raw27) (M28 : MichelRaw72) (H28 : BHMRaw72)
    (grh : ∀ (n : ℕ) [NeZero n] (χ : DirichletCharacter ℂ n) (z : ℂ),
      0 < z.re → z.re < 1 → LFunction χ z = 0 → z.re = 1 / 2)
    (ks : KSReal58.RealGap) :
    ∃ T : ℕ, ∀ N : ℕ, Even N → T ≤ N →
      LiLiu ((1.69719243072854 : ℝ) - 1) N ∧
      (∃ p : ℕ, Nat.Prime p ∧ p < N ∧ ((∃ q : ℕ, Nat.Prime q ∧ N = p + q) ∨
        ∃ r q : ℕ, Nat.Prime r ∧ Nat.Prime q ∧ r < q ∧ N = p + r*q ∧
          r^100000000000000 < q^69719243072854)) := by
  have bare := Fricke64.scalar64 trace
  have loc := local39_of_scalar73 bare sieve
  have bands := bands65 bare loc
  have tr := source_of_py62 (py_of_scalar63 T24 bare bands grh ks)
  exact exact_direct62 T24 (paired_of_source62 T24 grh tr) loc
    (books65 bare (local27_of_raw72 tr R27) (local28_of_raw72 tr M28 H28)) grh ks

#print axioms local39_of_scalar73
#print axioms exact_article73
end Cut59
end GoldbachBelowTwo.Hydra051
