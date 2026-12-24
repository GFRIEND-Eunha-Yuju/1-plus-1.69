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
namespace R33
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
namespace Lemma14
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x

/-- One full-measure set for both spatial continuity and invariance of the incident wave. -/
theorem incident_regular {q : ℕ} [NeZero q] (J : Incident q) (j : J.ι) :
    ∀ᵐ t : ℝ, Continuous (RealizationR27.E J j t) ∧
      Space23.invariant q (RealizationR27.E J j t) := by
  let S : Review205.Seeds q := ⟨Review205.orbit q (J.σ j), J.σ j, J.hs j, rfl⟩
  have hc : ContinuesCosets S (J.E j) := by
    refine ⟨J.σ j, J.hs j, rfl, fun z ↦ ?_⟩
    exact ⟨(J.cont j z).1, fun s ↦ ((J.cont j z).2 s).tsum_eq.symm⟩
  filter_upwards [J.coeff j] with t ht
  constructor
  · have h := (R8.E13.contDiffOn_of_fourier ht.2.1).continuousOn.comp_continuous
      UpperHalfPlane.continuous_coe (fun z ↦ z.im_pos)
    change Continuous (fun z : ℍ ↦ J.E j z (spectral t))
    simpa only [Function.comp_def, UpperHalfPlane.ofComplex_apply] using h
  · intro γ hγ z
    unfold RealizationR27.E
    rw [← hc.at_regular (γ • z) (ht.1 _), ← hc.at_regular z (ht.1 _)]
    exact Review205.wave_invariant hγ critical S t z

/-- Restriction to every scaled horizontal line preserves continuity. -/
theorem scaling {q : ℕ} [NeZero q] (J : Incident q) :
    ∀ j, ∀ᵐ t : ℝ, 0 < t → ∀ z : ℍ, ∀ l,
      Space23.invariant q (RealizationR27.E J j t) ∧
        Continuous (fun x : ℝ ↦ RealizationR27.E J j t
          (OrbitR27.point J ((Fintype.equivFin J.ι) l, z.im) x)) := by
  intro j
  filter_upwards [incident_regular J j] with t ht _ z l
  refine ⟨ht.2, ht.1.comp ?_⟩
  have hl : Continuous (fun x : ℝ ↦ hpt x (VolumeR27.height z.im) (VolumeR27.pos z.im)) := by
    apply UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr
    simp only [Function.comp_def, hpt]
    fun_prop
  unfold OrbitR27.point
  simp only [Equiv.symm_apply_apply]
  exact hl.const_smul (J.σ l)

#print axioms incident_regular
#print axioms scaling

end Lemma14
end R33
end GoldbachBelowTwo.Hydra051.Independent
