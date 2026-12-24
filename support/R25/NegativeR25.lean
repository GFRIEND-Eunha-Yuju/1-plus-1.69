import MirrorR25
import CuspOrtR25
import Z25U22
import Z25U24
import CuspPatch24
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
namespace R25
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
namespace NegativeR25
open SpectrumR25 BisectR25 R18.ClassicalTrace Columns23
attribute [local instance] Incident.fin Packet24.finite_area
variable {q : ℕ} [NeZero q] {A : Frame q true} {X : ℍ → ℂ}
variable {o : Bool} {S T : Set ℝ}

open MirrorR25
theorem transfer (hp : SpectrumR25.Orthogonal A true) : SpectrumR25.Orthogonal A false := by
  constructor
  intro b S hs hn hb
  obtain ⟨ht,hbnd,hpos⟩ := Lemma24.neg_to_pos hs.1 hs.2 hn
  have heq : volume.restrict (rev (S \ {0})) = volume.restrict (rev S) := by
    have eq : rev (S \ {0}) = rev S \ {0} := by
      ext t
      simp [rev]
    rw [eq,Lemma24.restrict_sdiff_zero]
  have sq : SpectrumR25.Sq (rev (S \ {0})) (MirrorR25.flip b) := by
    intro j
    rw [heq]
    exact Lemma22.flip_restrict _ _ (hb j)
  obtain ⟨hi,hm,hg,ho⟩ := hp.packet (MirrorR25.flip b) (rev (S \ {0})) ⟨ht,hbnd⟩ hpos sq
  have hW : SpectrumR25.wave A.J (MirrorR25.flip b) (rev (S \ {0})) =
      fun z => conj (SpectrumR25.wave A.J b S z) := by
    funext z
    rw [wave_rev]
    unfold SpectrumR25.wave
    rw [Lemma24.restrict_sdiff_zero]
  rw [hW] at hm hg ho
  have hconj : MemLp (SpectrumR25.wave A.J b S) 2 (areaAt q) := by
    simpa only [Pi.star_def,Complex.star_def,starRingEnd_self_apply]
      using hm.star
  refine ⟨?_,hconj,?_,CuspOrtR25.reverse_pair A.C hm ho⟩
  · filter_upwards [hi] with z hz
    apply (integrable_rev A.J b S z).mp
    unfold IntegrableOn at hz
    rwa [heq] at hz
  · rw [energy_rev,Lemma24.restrict_sdiff_zero] at hg
    simpa only [Complex.norm_conj] using hg

#print axioms transfer
end NegativeR25
end R25
end GoldbachBelowTwo.Hydra051.Independent
