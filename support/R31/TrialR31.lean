import Z31U04
import Z31U05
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
namespace TrialR31
open R18.ClassicalTrace R26.ScatterR26
attribute [local instance] Incident.fin Packet24.finite_area
variable {q : ℕ} [NeZero q] {J : Incident q} {A : Frame q true} {S : Set ℝ}

def band (n : ℕ) := Set.Ioc (Lemma04.scale n/2) (Lemma04.scale n)
def coeff (J : Incident q) (j : J.ι) (k n : ℕ) (t : ℝ) (i : J.ι) : ℂ :=
  if i=j then (Lemma04.scale n:ℂ)⁻¹ * (t:ℂ)^k else 0
def trial (J : Incident q) (j : J.ι) (k n : ℕ) : ℍ → ℂ :=
  SpectrumR25.wave J (coeff J j k n) (band n)
def Isometry (J : Incident q) := ∀ (b : ℝ → J.ι → ℂ) (S : Set ℝ), Band S →
    SpectrumR25.Sq S b →
    MemLp (SpectrumR25.wave J b S) 2 (areaAt q) ∧
    (∫ z, ‖SpectrumR25.wave J b S z‖^2 ∂areaAt q) =
      SpectrumR25.factor * ∫ t in S,SpectrumR25.energy b t

theorem slice (n : ℕ) : Band (band n) := Lemma04.shell _ (Lemma04.pos n) (Lemma04.le_one n)
theorem cost (j : J.ι) {k : ℕ} (hk : 0 < k) (n : ℕ) :
    ∀ t ∈ band n, SpectrumR25.energy (coeff J j k n) t ≤ 1 := by
  intro t ht
  unfold coeff
  rw [Lemma05.single_energy]
  exact pow_le_one₀ (norm_nonneg _) (Lemma04.norm_weight hk _ _ (Lemma04.pos n) (Lemma04.le_one n) ht)

theorem continuous (j : J.ι) (k n : ℕ) : Continuous (SpectrumR25.energy (coeff J j k n)) := by
  have he : SpectrumR25.energy (coeff J j k n) =
      (fun t : ℝ => ‖(Lemma04.scale n:ℂ)⁻¹ * (t:ℂ)^k‖^2) := by
    exact funext (Lemma05.single_energy J j k (Lemma04.scale n))
  rw [he]
  fun_prop
theorem one (j : J.ι) (k n : ℕ) (z : ℍ) :
    trial J j k n z = (SpectrumR25.factor : ℂ)*((Lemma04.scale n : ℂ)⁻¹ *
      ∫ t in band n,(t:ℂ)^k * J.E j z (spectral t)) :=
  Lemma05.single J j k _ (Lemma04.pos n) z
#print axioms slice
#print axioms cost
#print axioms continuous
#print axioms one
end TrialR31
end R31
end GoldbachBelowTwo.Hydra051.Independent
