import PtBook62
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

/-- Each point lemma may use its own system. The matching of the two slots
    of the trace is not a matching of either one with the point lemma. -/
theorem local_points62 (p : PtBook62) : Local27 ∧ Local28 := by
  constructor
  · intro d hd
    obtain ⟨A,B,_,_,levels⟩ := p d hd
    refine ⟨A,B,?_⟩
    intro q hq Y hy h hh
    obtain ⟨F,K,base,ei,pe,rm,rh⟩ := (levels q hq h hh Y hy).1
    exact ⟨⟨table F K, ⟨base,fun i => ei.read (base.pos i) K⟩,rm⟩,⟨F,K,pe,rh⟩⟩
  · intro d hd
    obtain ⟨_,_,C,D,levels⟩ := p d hd
    refine ⟨C,D,?_⟩
    intro q hq Y hy h hh
    obtain ⟨F,K,base,ei,pe,rm,rh⟩ := (levels q hq h hh Y hy).2
    exact ⟨⟨table F K, ⟨base,fun i => ei.read (base.pos i) K⟩,rm⟩,⟨F,K,pe,rh⟩⟩

/-- Use the native two-cusp sieve. No inverse Fricke companion or common
    basis across the sieve, the trace, and the point lemmas is assumed. -/
theorem exact_direct62
    (T24 : ∃ C G L H : ℝ,
    ∀ X Y : ℝ, 0 < X → 0 < Y → C*Y < X → ∀ g, Test24 X Y g →
    ∀ t : ℝ, 0 < t → Est24 G L H X Y t (tildeJ g t) ∧ Est24 G L H X Y t (checkK g t))
    (t : Paired151) (sieve : WitnessMove.Local39) (pts : PtBook62)
    (grh : ∀ (n : ℕ) [NeZero n] (χ : DirichletCharacter ℂ n) (z : ℂ),
      0 < z.re → z.re < 1 → LFunction χ z = 0 → z.re = 1 / 2)
    (ks : KSReal58.RealGap) :
    ∃ T : ℕ, ∀ N : ℕ, Even N → T ≤ N →
      LiLiu ((1.69719243072854 : ℝ) - 1) N ∧
      (∃ p : ℕ, Nat.Prime p ∧ p < N ∧ ((∃ q : ℕ, Nat.Prime q ∧ N = p + q) ∨
        ∃ r q : ℕ, Nat.Prime r ∧ Nat.Prime q ∧ r < q ∧ N = p + r*q ∧
          r^100000000000000 < q^69719243072854)) := by
  have frames : ∀ q : ℕ, 1 ≤ q → ∃ (F : Maa) (K : HolData), (table F K).BasisAt q := by
    intro q hq
    obtain ⟨F,K,w,_⟩ := t.frames hq
    exact ⟨F,K,w.left.basis⟩
  have basis : ∀ q : ℕ, 1 ≤ q → ∃ B : Book, B.BasisAt q := by
    intro q hq
    obtain ⟨F,K,hb⟩ := frames q hq
    exact ⟨table F K,hb⟩
  have ma := ma_of_basis frames
  have hol : HolLaw58.GoalH := by
    refine HolLaw58.fhol_of_sheets ?_ (fun _ hq _ hp hc => Hecke58.sheets hq hp hc)
    intro q hq
    obtain ⟨_,K,_,pe⟩ := t.frames hq
    exact ⟨K,pe⟩
  have gap : P26 firstValue := by
    obtain ⟨_,_,hb⟩ := frames 1 le_rfl
    exact KSReal58.p26_iff_real.mpr ⟨⟨firstValue 1,(firstValue_least hb).1⟩,ks⟩
  have strip : Direct57.Narrow := by
    apply Direct57.narrow_of_rows
    intro q hq
    obtain ⟨F,K,w,_⟩ := t.frames hq
    exact ⟨table F K,w.right.basis,w.right.read⟩
  obtain ⟨p27,p28⟩ := local_points62 pts
  exact Direct57.local_columns grh (page_of_whole T24)
    (Axis53.recover (Cut59.raw60 grh))
    (Forum39.maaF (Forum40.maLine ma) gap basis)
    (Forum39.holF (Forum40.holLine hol)) t sieve strip p27 p28

#print axioms local_points62
#print axioms exact_direct62
end Cut59
end GoldbachBelowTwo.Hydra051
