import SplitR33
import SourcesR32
import Z30U24
import FinalR30
import FinalR29
import FinalR28
import UnitGateR27
import GreenFrontR26
import FrontR25
import Front23
import Finish22
import Push21
import Finish20
import R26
import R22
import Joint20
import Opposite20
import Positive20
import OrbitSum19
import Common19
import Read19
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
namespace R34
open R33
open R32 R31
open R30
open R29
open R28
open R27
open R26
open R25
open R24
open R23
open R22
open R21
open R20
open R19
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
namespace Lemma09
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x

/-- The identity matrix, regarded as an element of Γ₀(q). -/
def unitG (q : ℕ) : GammaAt q :=
  ⟨1, (1 : Matrix (Fin 2) (Fin 2) ℤ), by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [ent], by simp⟩

/-- The lower-left entry vanishes precisely on the identity coset at the same cusp. -/
theorem diagonal {q : ℕ} [NeZero q] (J : Incident q) (j l : J.ι) (γ : GammaAt q) :
    ent ((J.σ j)⁻¹ * γ.1 * J.σ l) 1 0 = 0 ↔
      j = l ∧ (Quotient.mk (parabolicRel (J.hs j)) γ : Cosets (J.hs j)) =
        Quotient.mk _ (unitG q) := by
  rw [Quotient.eq]
  change _ ↔ j = l ∧ ent ((J.σ j)⁻¹ * (γ.1 * (1 : SL2R)⁻¹) * J.σ j) 1 0 = 0
  rw [inv_one, mul_one]
  constructor
  · intro h
    have hjl : j = l := by
      apply J.hi j l
      unfold SameCusp
      exact ⟨γ.1, γ.2, h⟩
    subst l
    exact ⟨rfl, h⟩
  · rintro ⟨rfl, h⟩
    exact h

#print axioms diagonal

/-- In the scaling coordinate, the identity coset contributes the height power. -/
theorem cosetTerm_diagonal {q : ℕ} [NeZero q] (J : Incident q) (j : J.ι)
    (z : ℍ) (s : HalfPlane) :
    cosetTerm (J.hs j) (J.σ j • z) s (Quotient.mk _ (unitG q)) = (z.im : ℂ) ^ s.1 := by
  change (((((J.σ j)⁻¹ * (1 : SL2R)) • (J.σ j • z) : ℍ).im : ℂ) ^ s.1) = _
  rw [mul_one, inv_smul_smul]

#print axioms cosetTerm_diagonal

/-- The same evaluation holds for every representative with lower-left entry zero. -/
theorem cosetTerm_of_zero {q : ℕ} [NeZero q] (J : Incident q) (j l : J.ι) (γ : GammaAt q)
    (h : ent ((J.σ j)⁻¹ * γ.1 * J.σ l) 1 0 = 0) (z : ℍ) (s : HalfPlane) :
    cosetTerm (J.hs j) (J.σ l • z) s (Quotient.mk _ γ) = (z.im : ℂ) ^ s.1 := by
  obtain ⟨rfl, he⟩ := (diagonal J j l γ).mp h
  rw [he, cosetTerm_diagonal]

#print axioms cosetTerm_of_zero

end Lemma09
end R34
end GoldbachBelowTwo.Hydra051.Independent
