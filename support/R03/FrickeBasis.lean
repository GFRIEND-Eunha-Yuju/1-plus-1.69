import JournalFinal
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

/-- The upper left entry distinguishes the matrices even at level one. -/
theorem fricke_ne_identity (q : ℕ) (hq : 0 < q) : fricke q hq ≠ 1 := by
  intro e
  have h := congrArg (fun g : SL2R ↦ g.val 0 0) e
  change (0 : ℝ) = 1 at h
  exact zero_ne_one h

/-- Replace just the Fricke column of the raw Whittaker coefficients. -/
def frickeTable (F : Maa) (q : ℕ) [NeZero q] (η : ℕ → ℂ) : Maa :=
  { F with
    rhoW := fun i ↦
      Function.update (F.rhoW i) (fricke q (NeZero.pos q)) (fun m ↦ η i * F.rhoW i 1 m) }

variable (F : Maa) (q : ℕ) [NeZero q] (η : ℕ → ℂ)

theorem frickeTable_form : (frickeTable F q η).form = F.form := rfl

theorem frickeTable_ev : (frickeTable F q η).ev = F.ev := rfl

theorem frickeTable_rho_other (i : ℕ) {σ : SL2R} (hσ : σ ≠ fricke q (NeZero.pos q)) :
    (frickeTable F q η).rhoW i σ = F.rhoW i σ :=
  by simp only [frickeTable, Function.update_of_ne hσ]

theorem frickeTable_rho_one (i : ℕ) : (frickeTable F q η).rhoW i 1 = F.rhoW i 1 :=
  frickeTable_rho_other F q η i (fricke_ne_identity q (NeZero.pos q)).symm

theorem frickeTable_rho_W (i : ℕ) :
    (frickeTable F q η).rhoW i (fricke q (NeZero.pos q)) = fun m ↦ η i * F.rhoW i 1 m :=
  by simp only [frickeTable, Function.update_self]

/-- Scale every finite symmetric Fourier polynomial before taking its limit. -/
theorem sym150_const_mul {a : ℝ} {r : ℤ → ℂ} {f : ℍ → ℂ} (c : ℂ) (h : Sym150 a r f) :
    Sym150 a (fun m ↦ c * r m) (fun z ↦ c * f z) := by
  intro y hy x
  have scale (m : ℤ) : mode150 a (fun n ↦ c * r n) y m = c * mode150 a r y m := by
    by_cases hm : m = 0 <;> simp [mode150, hm, mul_assoc]
  simpa only [Review200.PrintedRaw.poly, zero_add, scale, Finset.mul_sum, mul_assoc] using
    (h y hy x).const_mul c

/-- Keep the original basis and derive both expansions on a single table. -/
theorem frickeBasis (K : HolData) (base : (table F K).BasisAt q)
    (ei : Audit236.Expansion F 1)
    (eigen : ∀ i z, F.form i (fricke q (NeZero.pos q) • z) = η i * F.form i z) :
    (table (frickeTable F q η) K).BasisAt q ∧
    Audit236.Expansion (frickeTable F q η) 1 ∧
    Audit236.Expansion (frickeTable F q η) (fricke q (NeZero.pos q)) := by
  refine ⟨⟨base.discrete, base.pos, base.cusp, base.gram, base.span⟩, ?_, ?_⟩
  · intro i
    rw [frickeTable_rho_one]
    exact ei i
  · intro i
    rw [frickeTable_rho_W]
    simpa only [frickeTable_ev, frickeTable_form, eigen i, one_smul] using
      sym150_const_mul (η i) (ei i)

/-- Feed the infinity data and a Fricke eigenbasis directly to the existing F07 interface. -/
theorem f07Data_of_fricke
    (s : ∀ (q : ℕ) [NeZero q], ∀ h : ℕ, 0 < h →
      ∃ (F : Maa) (K : HolData) (_base : (table F K).BasisAt q) (η : ℕ → ℂ),
        Audit236.Expansion F 1 ∧
        (∀ i z, F.form i (fricke q (NeZero.pos q) • z) = η i * F.form i z) ∧
        Petersson (areaAt q) q K ∧ ClassicalRows q ∧ FDiagonal F q h ∧
        NegativeSeries F q h (infinityCol q h) ∧ Plus F K q h (sameII q h)) :
    F07Data := by
  intro q hq h hh
  obtain ⟨F, K, base, η, ei, eigen, p, wf, diag, nf, pf⟩ := s q h hh
  obtain ⟨bk, e1, ew⟩ := frickeBasis F q η K base ei eigen
  refine ⟨frickeTable F q η, K, bk, e1, ew, p, wf, ?_, ?_, ?_⟩
  · intro inst
    simpa only [Diagonals, DiscEstimate, disc, frickeTable_ev, frickeTable_rho_one] using
      (@diag inst)
  · simpa only [NegativeSeries, EKBlock.atom, EKBlock.pair, frickeTable_ev,
      frickeTable_rho_one] using nf
  · simpa only [Plus, EKBlock.pair, frickeTable_ev, frickeTable_rho_one] using pf

#print axioms fricke_ne_identity
#print axioms frickeTable_form
#print axioms frickeTable_ev
#print axioms frickeTable_rho_other
#print axioms frickeTable_rho_one
#print axioms frickeTable_rho_W
#print axioms sym150_const_mul
#print axioms frickeBasis
#print axioms f07Data_of_fricke

end Independent
end GoldbachBelowTwo.Hydra051
