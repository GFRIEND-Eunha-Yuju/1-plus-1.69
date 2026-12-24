import Band15
import Read15
import L02
import L03
import L04
import L08
import L09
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
namespace R15
open R14
open R13
open R12
open R9 R10 R11
open R7 R7.Published
open R6 R6.Sources R6.Page Article4 Article5 FullTest

namespace Rotate
open GoldbachBelowTwo.External.Zhu.A10.CuspPair
open GoldbachBelowTwo.Spectral.R1
open Reverse64.Phase
open P39
variable {q : ℕ} [NeZero q]

theorem hol_rows {H : HolData} (a : B2.AreaHol q H) (k : Weights false) :
    ∃ A : Fin (H.dim k.val) → Fin (H.dim k.val) → ℂ,
      (∀ i j, ∑ l, A i l * conj (A j l) = if i=j then 1 else 0) ∧
      ∀ n : ℕ, 0 < n → ∀ i, P39.slashCoeff H (sigmaCusp q 1) k i n =
        L05.phase q n * ∑ j, A i j * P39.slashCoeff H 1 k j n := by
  obtain ⟨A,funA,coeffA⟩ := L04.fricke_onb_coeff a k
  refine ⟨A,?_,fun n hn i => (phase_h a k i n hn).trans (congrArg _ (coeffA i n))⟩
  have e := L08.gram (areaAt q) (fun z => z.im ^ k.val)
    (H.form k.val) (fun i => slashH (fricke q (NeZero.pos q)) k.val (H.form k.val i))
    A (L09.hol_integrable_real_pow a k) (fun i j => by
      have x := (a k).2.2 i j
      by_cases hij : i = j <;> simpa [hij] using x) (fun i j => by
      have x := L03.integral_fricke_gram a k i j
      by_cases hij : i = j <;> simpa [hij] using x) funA
  intro i j
  by_cases hij : i = j <;> simpa [hij] using e i j

theorem maa_rows (C : Spatial.CuspBasis q) (a : ℝ) [Fintype (H17.Block C a)] :
    ∃ A : H17.Block C a → H17.Block C a → ℂ,
      (∀ i j, ∑ l, A i l * conj (A j l) = if i=j then 1 else 0) ∧
      ∀ n : ℕ, 0 < n → ∀ i : H17.Block C a, C.rows.coeff (sigmaCusp q 1) i n =
        L05.phase q n * ∑ j, A i j * C.rows.coeff 1 j n := by
  let A := fun i j : H17.Block C a => L02.frickeEntry C (NeZero.pos q) i j
  refine ⟨A,?_,?_⟩
  · intro i j
    simpa only [tsum_fintype] using L02.fricke_unitary C (NeZero.pos q) i j
  · intro n hn i
    have eq (z : ℍ) : C.form i (fricke q (NeZero.pos q) • z) = ∑ j, A i j * C.form j z := by
      simpa only [tsum_fintype] using L02.fricke_expansion C (NeZero.pos q) i z
    rw [phase_m C i n hn,Coeff.scaled C i (A i) eq n]

#print axioms hol_rows
#print axioms maa_rows
end Rotate
end R15
end GoldbachBelowTwo.Hydra051.Independent
