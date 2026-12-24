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
namespace R31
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
namespace Lemma05
open R18.ClassicalTrace
attribute [local instance] Incident.fin
variable {q : ℕ} [NeZero q]

/-- Only the selected incident index contributes to the mode. -/
lemma single_mode (J : Incident q) (j : J.ι) (k : ℕ) (d t : ℝ) (z : ℍ) :
    SpectrumR25.mode J (fun t i ↦ if i = j then (d : ℂ)⁻¹ * (t : ℂ)^k else 0) t z =
      (d : ℂ)⁻¹ * (t : ℂ)^k * J.E j z (spectral t) := by
  unfold SpectrumR25.mode
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
  · simp
  · intro i _ hij
    simp [hij]

/-- The energy is the squared norm of the sole nonzero coefficient. -/
lemma single_energy (J : Incident q) (j : J.ι) (k : ℕ) (d t : ℝ) :
    SpectrumR25.energy (fun t i ↦ if i = j then (d : ℂ)⁻¹ * (t : ℂ)^k else 0) t =
      ‖(d : ℂ)⁻¹ * (t : ℂ)^k‖^2 := by
  unfold SpectrumR25.energy
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
  · simp
  · intro i _ hij
    simp [hij]

/-- Extract the constant coefficient from the single-mode wave on the half-open band. -/
lemma single (J : Incident q) (j : J.ι) (k : ℕ) (d : ℝ) (hd : 0 < d) (z : ℍ) :
    SpectrumR25.wave J (fun t i ↦ if i = j then (d : ℂ)⁻¹ * (t : ℂ)^k else 0)
        (Set.Ioc (d / 2) d) z =
      (SpectrumR25.factor : ℂ) * ((d : ℂ)⁻¹ *
        ∫ t in Set.Ioc (d / 2) d, (t : ℂ)^k * J.E j z (spectral t)) := by
  clear hd
  simp only [SpectrumR25.wave, single_mode, mul_assoc, integral_const_mul]

#print axioms single_mode
#print axioms single_energy
#print axioms single
end Lemma05
end R31
end GoldbachBelowTwo.Hydra051.Independent
