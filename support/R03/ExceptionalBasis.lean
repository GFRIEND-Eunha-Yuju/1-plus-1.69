import ForumAxis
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

/-- The bound is needed only at exceptional entries of one complete basis. -/
def BoundKS (B : Book) : Prop :=
  ∀ i : ℕ, B.ev i < 1/4 → Real.sqrt (1/4 - B.ev i) ≤ 7/64

theorem in_book {q : ℕ} {B : Book} (base : B.BasisAt q)
    {κ : ℂ} {f : ℍ → ℂ} (hf : IsMaassCuspForm q κ f) (hn : f ≠ 0)
    {a : ℝ} (ha : 0 < a) (he : (a : ℂ) = 1/4 + κ^2) :
    ∃ i : ℕ, B.ev i = a := by
  have hs : IsMaassCuspForm q (spec a) f := by
    refine ⟨hf.smooth,hf.invariant,?_,hf.bounded,hf.cuspidal⟩
    intro z hz
    rw [hf.eigen z hz, spec_sq, he]
  by_contra missing
  apply hn
  rw [← Submodule.mem_bot (R := ℂ)]
  refine Submodule.span_le.mpr ?_ (base.span a ha f hs)
  rintro _ ⟨⟨i,hi⟩,rfl⟩
  exact False.elim (missing ⟨i,hi⟩)

theorem gap_one {q : ℕ} {B : Book} (base : B.BasisAt q) (bound : BoundKS B)
    {κ : ℂ} {f : ℍ → ℂ} (hf : IsMaassCuspForm q κ f) (hn : f ≠ 0)
    {a : ℝ} (ha : 0 < a) (hb : a < 1/4) (he : (a : ℂ) = 1/4 + κ^2) :
    975/4096 ≤ a := by
  obtain ⟨i,rfl⟩ := in_book base hf hn ha he
  have h := bound i hb
  nlinarith [Real.sq_sqrt (sub_nonneg.mpr hb.le),Real.sqrt_nonneg (1/4 - B.ev i)]

theorem real_gap_of_books (s : ∀ q : ℕ, 1 ≤ q → ∃ B : Book, B.BasisAt q ∧ BoundKS B) :
    KSReal58.RealGap := by
  intro q hq κ f hf hn a ha hb he
  obtain ⟨B,base,ks⟩ := s q hq
  exact gap_one base ks hf hn ha hb he

#print axioms in_book
#print axioms gap_one
#print axioms real_gap_of_books
end GoldbachBelowTwo.Hydra051.Independent
