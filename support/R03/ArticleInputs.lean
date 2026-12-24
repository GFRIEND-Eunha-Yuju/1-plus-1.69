import PaperMoments
import ExceptionalBasis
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
namespace GoldbachBelowTwo.Hydra051.Independent
open FoldPairs FoldPairs.EKBlock Review208 Review189 Review161
open Z216.Fold.Print (holo)
open Z216.Fold.Modes.Edge051 Review200.PrintedRaw Geo208.BookSieve
open GoldbachBelowTwo.Zhu
open GoldbachBelowTwo.Hydra051.Cut59 Shift56 Column51 Single49 Axis53 PairRead60 Gauge62 RealCut68
open FoldPairs.ReadLine FoldPairs.RaySum EKUnique

/-- The mixed Kuznetsov formula with the two single-cusp tests, in its own
Whittaker normalization. The two mean squares use the original symmetric cut. -/
def TopaPublication : Prop := ∀ (q : ℕ) [NeZero q],
  ∃ (T : Maa) (H : HolData) (_dt : (table T H).Discrete) (m : ℕ) (U : Family m) (c d : Coeff m),
    Expansion T 1 ∧ Expansion T (fricke q (NeZero.pos q)) ∧
    (∀ i, ∃ κ : ℂ, IsMaassCuspForm q κ (T.form i)) ∧
    (∀ i, 0 < T.ev i) ∧
    (∀ k : Weights false, ∀ i, IsHoloCuspForm q k.val (H.form k.val i)) ∧
    (∀ᵐ t : ℝ, ∀ i,
      (∀ γ ∈ CongruenceSubgroup.Gamma0 q, ∀ z : ℍ, U t i (γ • z) = U t i z) ∧
      ContDiffOn ℝ 1 (↑ₕ (U t i)) UpperHalfPlane.upperHalfPlaneSet ∧
      Fourier t (U t i) (c t i) ∧
      Fourier t (fun z => U t i (fricke q (NeZero.pos q) • z)) (d t i)) ∧
    Discrete27 q T ∧ Continuous26 q c ∧
    ∀ h : ℕ, 0 < h →
      AxisMinus T q h (fun j => FoldPairs.product (printed c h)
        (printed c (Review101.idx true j))) ∧
      AxisPlus T H q h (fun l => FoldPairs.product (printed c h) (printed c l)) ∧
      ∀ (b : Bool) (n : ℕ), 0 < n → ∀ f, test f →
        AxisAcross q T H b h n f (FoldPairs.product (printed c h) (printed d (Review101.idx b n)))


/-- Reference expansion at infinity. The critical line here belongs to the
particular coset series constructed by Regular60. -/
def ForumPublication : Prop := ∀ (q : ℕ) [NeZero q],
  ∃ (F : Maa) (K : HolData) (_base : (table F K).BasisAt q) (η : ℕ → ℂ)
      (m : ℕ) (e : Fin m ≃ IndexB q) (D : ℝ → Fin m → ℤ → ℂ),
    Expansion F 1 ∧
    (∀ i z, F.form i (fricke q (NeZero.pos q) • z) = η i * F.form i z) ∧
    Petersson (areaAt q) q K ∧ SeedExpansion e D ∧
    Discrete27 q F ∧ Continuous26 q (whK D) ∧
    ∀ h : ℕ, 0 < h →
      AxisMinus F q h (fun j => FoldPairs.product (printed (whK D) h)
        (printed (whK D) (Review101.idx true j))) ∧
      AxisPlus F K q h (fun l => FoldPairs.product (printed (whK D) h) (printed (whK D) l))


/-- Weight-zero exceptional spectral parameter bound, on a complete basis. -/
def ParameterBound : Prop := ∀ q : ℕ, 1 ≤ q → ∀ B : Book, B.BasisAt q → BoundKS B

theorem topa_moments (p : TopaPublication) : TPaper := by
  intro q hq
  obtain ⟨T,H,dt,m,U,c,d,ei,ew,ct,hp,hol,row,disc,mom,fm⟩ := p q
  exact ⟨T,H,dt,m,U,c,d,ei,ew,ct,hp,hol,row,discrete27 dt hp disc,moment26 mom,fm⟩

theorem forum_moments (p : ForumPublication) : FPaper := by
  intro q hq
  obtain ⟨F,K,base,η,m,e,D,ei,eigen,pt,ex,bd,sg,fm⟩ := p q
  exact ⟨F,K,base,η,m,e,D,ei,eigen,pt,ex,discrete27 base.discrete base.pos bd,
    moment26 sg,fm⟩

theorem makeT (p : TopaPublication) : T17Data := t17Data_of_axis (topa_moments p)
theorem makeF (p : ForumPublication) : F07Data := f07Data_of_axis (forum_moments p)

theorem trace_axes (t : TopaPublication) (f : ForumPublication) : TwoRoot75.Trace :=
  Independent.trace (makeT t) (makeF f)

theorem uniform_gap (p : ForumPublication) (b : ParameterBound) : KSReal58.RealGap := by
  apply real_gap_of_books
  intro q hq
  let : NeZero q := ⟨(Nat.ne_of_gt hq)⟩
  obtain ⟨F,K,base,_⟩ := p q
  exact ⟨table F K,base,b q hq _ base⟩

#print axioms makeT
#print axioms makeF
#print axioms trace_axes
#print axioms uniform_gap
end GoldbachBelowTwo.Hydra051.Independent
