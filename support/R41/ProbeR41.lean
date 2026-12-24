import Z41U01
import Z41U05
import Z41U07
import Z41U08
import PublishedR40
import PublishedR39
import PublishedR38
import PublishedR37
import PublishedR36
import LimitR36
import GroundR35
import GroundR34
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
namespace R41
open R40
open R39
open R38
open R37
open R36
open R35
open R34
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
namespace ProbeR41
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x
variable {q : ℕ} [NeZero q] {A : Frame q true} {J : Incident q}
open R23.Columns23 R23.Parse23 R21.Cell24
open R33.FixedR33
variable {X Y : ℍ → ℂ} {F H : ℝ → ℂ}
set_option maxHeartbeats 500000

open R25.SpectrumR25 R25.BisectR25 R38.WavesR38
variable {o : Bool} {S T : Set ℝ}

variable {G : ℍ → ℂ}
theorem pairing (hj : A.J = incident q) (hg : RepR39.Auto q G)
    (hk : Small24.CompactMod q G) (hs : segment S) (b : ℝ → A.J.ι → ℂ) (hb : Sq S b) :
    (∫ z, SpectrumR25.wave A.J b S z * conj (G z) ∂areaAt q) =
      (SpectrumR25.factor:ℂ) * ∫ t in S, ∑ j, b t j * Columns23.e A.J G t j := by
  have hi : ∀ᵐ t : ℝ, ∀ j, Integrable (fun z => A.J.E j z (spectral t) * conj (G z)) (areaAt q) :=
    ae_all_iff.mpr fun j => (Lemma07.dual A hj hg.meas hg.two hk j).1
  have hf := Lemma01.joint A hj hg.meas hg.two hk b hs hb
  have h := (R25.Lemma06.conj_atom (areaAt q) G (fun t j z => A.J.E j z (spectral t))
    (Columns23.e A.J G) b (volume.restrict S) (ae_restrict_of_ae hi) (fun _ _ => rfl) hf).2
  simp only [SpectrumR25.wave, SpectrumR25.mode, mul_assoc (SpectrumR25.factor:ℂ)]
  rw [integral_const_mul,h]

theorem null_axis (hj : A.J = incident q) (hg : KernelR40.Silent q o G)
    (hk : Small24.CompactMod q G) (j : A.J.ι) :
    ∀ᵐ t ∂volume.restrict (side o), Columns23.e A.J G t j = 0 := by
  have hw : KernelR40.annihilates A.J o G := hj.symm ▸ hg.waves
  apply Lemma08.cover_ae o _ 
  intro S hs ht
  exact Lemma05.localize hw j hs ht ((Lemma07.dual A hj hg.auto.meas hg.auto.two hk j).2 hs)
    (pairing hj hg.auto hk hs)

#print axioms pairing
#print axioms null_axis

end ProbeR41
end R41
end GoldbachBelowTwo.Hydra051.Independent
