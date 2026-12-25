import Canonical72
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

/-- The zero test supplies a common frame. No simultaneous choice for
    positive tests, the point estimates or the large sieve is needed. -/
theorem books72 (tr : Source62) (r : Local27) (u : Local28) : PtBook62 := by
  intro d hd
  obtain ⟨A,B,s⟩ := r d hd
  obtain ⟨C,D,w⟩ := u d hd
  refine ⟨A,B,C,D,?_⟩
  intro q hq h hh Y hy
  obtain ⟨F,K,b,i,_,p,_⟩ := tr q hq false 0
    (show ContDiff ℝ ∞ (fun _ : ℝ ↦ (0:ℂ)) from contDiff_const)
    (by simp [HasCompactSupport, tsupport]) (by simp [tsupport]) 1 1 one_pos one_pos
  exact ⟨⟨F,K,b,i,p,point65 hq hh b i p (s q hq Y hy h hh)⟩,
    ⟨F,K,b,i,p,point65 hq hh b i p (w q hq Y hy h hh)⟩⟩

theorem exact_direct72
    (T24 : ∃ C G L H : ℝ,
    ∀ X Y : ℝ, 0 < X → 0 < Y → C*Y < X → ∀ g, Test24 X Y g →
    ∀ t : ℝ, 0 < t → Est24 G L H X Y t (tildeJ g t) ∧ Est24 G L H X Y t (checkK g t))
    (trace : Canonical72) (sieve : Local39)
    (R27 : Local27) (H28 : Local28)
    (grh : ∀ (n : ℕ) [NeZero n] (χ : DirichletCharacter ℂ n) (z : ℂ),
      0 < z.re → z.re < 1 → LFunction χ z = 0 → z.re = 1 / 2)
    (ks : KSReal58.RealGap) :
    ∃ T : ℕ, ∀ N : ℕ, Even N → T ≤ N →
      LiLiu ((1.69719243072854 : ℝ) - 1) N ∧
      (∃ p : ℕ, Nat.Prime p ∧ p < N ∧ ((∃ q : ℕ, Nat.Prime q ∧ N = p + q) ∨
        ∃ r q : ℕ, Nat.Prime r ∧ Nat.Prime q ∧ r < q ∧ N = p + r*q ∧
          r^100000000000000 < q^69719243072854)) := by
  have tr := source72 trace
  exact exact_direct62 T24 (paired_of_source62 T24 grh tr) sieve
    (books72 tr R27 H28) grh ks

#print axioms books72
#print axioms exact_direct72
end Cut59
end GoldbachBelowTwo.Hydra051
