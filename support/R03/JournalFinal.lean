import SquareInput
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2200000
set_option maxRecDepth 125000
noncomputable section
open scoped Classical ComplexConjugate ContDiff UpperHalfPlane MatrixGroups
open MeasureTheory Filter Topology Set
open GoldbachBelowTwo.V7Port.Spectral Review207.Budget.Fold.Journal
open Review207.Budget.Fold.Journal.Book Audit236 Z216.Fold.Print.T17

open Z216.Fold.Modes.Edge051 Review200.PrintedRaw Geo208.BookSieve
open Geo208.BookSieve.Grid212 BesselPort214.Ord.T17Paper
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
namespace Independent
open Review189 Review161 Cut59
/-- The first article uses only its own cusp forms and waves.
The two opposite-frequency traces are not compared in this input. -/
def T17Data : Prop := ∀ (q : ℕ) [NeZero q], ∀ b : Bool, ∀ f : ℝ → ℂ, test f →
    ∀ h n : ℕ, 0 < h → 0 < n →
    ∃ (T : Maa) (H : HolData) (_dt : (table T H).Discrete) (m : ℕ) (U : Family m) (c d : Coeff m),
      Expansion T 1 ∧ Expansion T (fricke q (NeZero.pos q)) ∧
      (∀ i, ∃ κ : ℂ, IsMaassCuspForm q κ (T.form i)) ∧
      (∀ᵐ t : ℝ, 0 < t → ∀ i, SmoothRow q (U t i)) ∧
      AtChart U 1 c ∧ AtChart U (fricke q (NeZero.pos q)) d ∧ Square c ∧
      Diagonals T h (printed c h) (fun j => printed c (Review101.idx true (j+1))) ∧
      NegativeSeries T q h (fun j => product (printed c h)
        (printed c (Review101.idx true (j+1)))) ∧
      (b = false → (∀ k : Weights false, ∀ i, IsHoloCuspForm q k.val (H.form k.val i)) ∧
        Plus T H q h (fun l => product (printed c h) (printed c l))) ∧
      Across q T H b h n f (product (printed c h)
        (printed d (Review101.idx b n)))

/-- The reference article uses no mixed trace, only its own two signs at infinity. -/
def F07Data : Prop := ∀ (q : ℕ) [NeZero q], ∀ h : ℕ, 0 < h →
    ∃ (F : Maa) (K : HolData) (_base : (table F K).BasisAt q),
      Expansion F 1 ∧ Expansion F (fricke q (NeZero.pos q)) ∧ Petersson (areaAt q) q K ∧
      ClassicalRows q ∧
      FDiagonal F q h ∧ NegativeSeries F q h (infinityCol q h) ∧ Plus F K q h (sameII q h)


theorem first (s : T17Data) : Topa := by
  intro q hq b f hf h n hh hn
  obtain ⟨T,H,dt,m,U,c,d,et,ut,ct,sm,atI,atW,sq,diag,nt,pt,mc⟩ := s q b f hf h n hh hn
  exact ⟨T,H,dt,m,U,c,d,et,ut,ct,sm,atI,atW,sq,fromSquares diag (fun _ _ => rfl) nt,pt,mc⟩

theorem second (s : F07Data) : Forum := by
  intro q hq h hh
  obtain ⟨F,K,base,ei,ew,p,wf,diag,nf,pf⟩ := s q h hh
  exact ⟨F,K,base,ei,ew,p,wf,forumSquares diag nf,pf⟩

/-- A comparison is derived here, not included in either of the two inputs. -/
theorem trace (t : T17Data) (f : F07Data) : TwoRoot75.Trace :=
  Independent.join (first t) (second f)

#print axioms trace
end Independent
namespace Cut59
open Shift56 Column51 Single49 Axis53
open GoldbachBelowTwo.V7Port.Lichtman (card_divisors_le_rpow)
open Review207.Scalar216 (gap_iff_theta)
open Review189 Review161 PairRead60 Gauge62
open RealCut68




theorem exact_journals
    (T24 : ∃ C G L H : ℝ,
    ∀ X Y : ℝ, 0 < X → 0 < Y → C*Y < X → ∀ g, Test24 X Y g →
    ∀ t : ℝ, 0 < t → Est24 G L H X Y t (tildeJ g t) ∧ Est24 G L H X Y t (checkK g t))
    (tr : Independent.T17Data) (ref : Independent.F07Data) (sieve : Projection.Lemma39)
    (R27 : Projection.Lemma38) (M28 : MichelRaw72) (H28 : BHMRaw72)
    (grh : Audit217.StandardGRH)
    (ks : KSReal58.RealGap) :
    ∃ T : ℕ, ∀ N : ℕ, Even N → T ≤ N →
      LiLiu ((1.69719243072854 : ℝ) - 1) N ∧
      (∃ p : ℕ, Nat.Prime p ∧ p < N ∧ ((∃ q : ℕ, Nat.Prime q ∧ N = p + q) ∨
        ∃ r q : ℕ, Nat.Prime r ∧ Nat.Prime q ∧ r < q ∧ N = p + r*q ∧
          r^100000000000000 < q^69719243072854)) := by
  exact TwoRoot75.exact_two75 T24 (Independent.trace tr ref) (Projection.sieve sieve)
    (Projection.point R27) M28 H28 grh ks

theorem journals_b170
    (T24 : ∃ C G L H : ℝ,
    ∀ X Y : ℝ, 0 < X → 0 < Y → C*Y < X → ∀ g, Test24 X Y g →
    ∀ t : ℝ, 0 < t → Est24 G L H X Y t (tildeJ g t) ∧ Est24 G L H X Y t (checkK g t))
    (tr : Independent.T17Data) (ref : Independent.F07Data) (sieve : Projection.Lemma39)
    (R27 : Projection.Lemma38) (M28 : MichelRaw72) (H28 : BHMRaw72)
    (grh : Audit217.StandardGRH)
    (ks : KSReal58.RealGap) :
    ∃ T : ℕ, ∀ N : ℕ, Even N → T ≤ N → LiLiu b170 N := by
  obtain ⟨T,hT⟩ := exact_journals T24 tr ref sieve R27 M28 H28 grh ks
  exact ⟨T, fun N e h => weaken_prints (hT N e h).1⟩

theorem journals_strict
    (T24 : ∃ C G L H : ℝ,
    ∀ X Y : ℝ, 0 < X → 0 < Y → C*Y < X → ∀ g, Test24 X Y g →
    ∀ t : ℝ, 0 < t → Est24 G L H X Y t (tildeJ g t) ∧ Est24 G L H X Y t (checkK g t))
    (tr : Independent.T17Data) (ref : Independent.F07Data) (sieve : Projection.Lemma39)
    (R27 : Projection.Lemma38) (M28 : MichelRaw72) (H28 : BHMRaw72)
    (grh : Audit217.StandardGRH)
    (ks : KSReal58.RealGap) :
    StrictPair.pairs := by
  obtain ⟨T, ok⟩ := exact_journals T24 tr ref sieve R27 M28 H28 grh ks
  refine ⟨T, ?_⟩
  intro N e he
  obtain ⟨p,hp,hn,h⟩ := (ok N e he).2
  refine ⟨p,hp,hn,?_⟩
  rcases h with a|⟨r,q,hr,hq,l,w,ineq⟩
  · exact Or.inl a
  · exact Or.inr ⟨r,q,hr,hq,l,w,ineq,StrictPair.descend hq ineq⟩

#print axioms journals_strict
end Cut59
end GoldbachBelowTwo.Hydra051

open GoldbachBelowTwo.Hydra051
#print axioms Cut59.exact_journals
#print axioms Cut59.journals_b170

