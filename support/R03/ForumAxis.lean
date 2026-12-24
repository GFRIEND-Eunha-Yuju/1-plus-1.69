import CanonicalF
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

open Projective59

/-- An expansion of the *specific* meromorphic continuation already constructed
in Regular60. No continuation, normalizing matrix, or regularity in s is requested. -/
def SeedExpansion {q m : ℕ} [NeZero q] (e : Fin m ≃ IndexB q)
    (D : ℝ → Fin m → ℤ → ℂ) : Prop :=
  ∀ᵐ t : ℝ, ∀ i,
    ContDiffOn ℝ 1 (↑ₕ (fun z ↦ Regular60.E (e i) z (spectral t)))
      UpperHalfPlane.upperHalfPlaneSet ∧
    ∃ p r : ℂ, ∀ v : ℍ, HasSum (fun n : {n : ℤ // n ≠ 0} ↦
      D t i n.val * Review208.radial t v.im n.val * eAdd ((n.val : ℝ) * v.re))
        (Regular60.E (e i) v (spectral t) -
          dc (1/2 + (t:ℂ)*Complex.I) (1/2 - (t:ℂ)*Complex.I) p r v.im)

theorem canonical_of_seed {q m : ℕ} [NeZero q] {e : Fin m ≃ IndexB q}
    {D : ℝ → Fin m → ℤ → ℂ} (s : SeedExpansion e D) :
    Canonical (e.trans (seedEquiv q)) (fun i => Regular60.E (e i)) D := by
  refine ⟨fun i => Regular60.extends_seed (e i),?_⟩
  filter_upwards [s] with t ht i
  exact ⟨fun z => Regular60.analytic (e i) z t,ht i⟩

/-- At infinity only. The two spectral sums are written before folding.
The extra frequency growth condition of ClassicalRows is absent. -/
def FPaper : Prop := ∀ (q : ℕ) [NeZero q],
  ∃ (F : Maa) (K : HolData) (base : (table F K).BasisAt q) (η : ℕ → ℂ)
      (m : ℕ) (e : Fin m ≃ IndexB q) (D : ℝ → Fin m → ℤ → ℂ),
    Expansion F 1 ∧
    (∀ i z, F.form i (fricke q (NeZero.pos q) • z) = η i * F.form i z) ∧
    Petersson (areaAt q) q K ∧ SeedExpansion e D ∧
    DiscreteBound base.discrete ∧ SignedMoment (whK D) ∧
    ∀ h : ℕ, 0 < h →
      AxisMinus F q h (fun j => FoldPairs.product (printed (whK D) h)
        (printed (whK D) (Review101.idx true j))) ∧
      AxisPlus F K q h (fun l => FoldPairs.product (printed (whK D) h) (printed (whK D) l))

theorem f07Data_of_axis (s : FPaper) : F07Data := by
  apply f07Data_of_fricke
  intro q hq h hh
  obtain ⟨F,K,base,η,m,e,D,ei,eigen,pt,ex,bd,sg,fm⟩ := s q
  have r := realize (canonical_of_seed ex)
  obtain ⟨mi,pl⟩ := fm h hh
  refine ⟨F,K,base,η,ei,eigen,pt,classic_realized r sg,?_,?_,?_⟩
  · intro inst
    exact ⟨base.pos,disk_bound base.pos bd false h hh,
      fun j => disk_bound base.pos bd true (j+1) (Nat.succ_pos j),
      real_cont r sg false hh,fun j => real_cont r sg true (Nat.succ_pos j)⟩
  · exact neg_axis mi (fun j => real_pair r (Int.natCast_ne_zero.mpr hh.ne')
      (Z216.Fold.Print.T17.idx_ne true (Nat.succ_pos j)))
  · exact pos_axis pl (fun l hl => real_pair r (Int.natCast_ne_zero.mpr hh.ne')
      (Int.natCast_ne_zero.mpr hl.ne'))

#print axioms canonical_of_seed
#print axioms f07Data_of_axis
end GoldbachBelowTwo.Hydra051.Independent
