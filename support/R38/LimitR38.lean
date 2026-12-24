import WavesR38
import Z38U06
import Z38U08
import Z38U10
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
namespace R38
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
namespace LimitR38
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x
variable {q : ℕ} [NeZero q] {A : Frame q true} {J : Incident q}
open R23.Columns23 R23.Parse23 R21.Cell24
open R33.FixedR33
variable {X Y : ℍ → ℂ} {F H : ℝ → ℂ}
set_option maxHeartbeats 500000

open R25.SpectrumR25 R25.BisectR25
variable {o : Bool} {S T : Set ℝ}

/-- Strong spatial convergence. No norm equality or trace input. -/
def Converges (q : ℕ) (P : ℕ → ℍ → ℂ) (Z : Lp ℂ 2 (areaAt q)) :=
  ∃ p : ∀ n, MemLp (P n) 2 (areaAt q), Tendsto (fun n => (p n).toLp (P n)) atTop (𝓝 Z)

theorem unique {P : ℕ → ℍ → ℂ} {Z V : Lp ℂ 2 (areaAt q)}
    (hz : Converges q P Z) (hv : Converges q P V) : Z = V := by
  obtain ⟨p,hz⟩ := hz
  obtain ⟨r,hv⟩ := hv
  exact tendsto_nhds_unique hz hv

theorem limit (A : Frame q true) (ho : ∀ o, SpectrumR25.Orthogonal A o)
    (hx : Space23.Good q X) :
    ∃ Z : Lp ℂ 2 (areaAt q), Converges q (Packet24.packet A.C A.J X) Z := by
  obtain ⟨hd,he,_⟩ := UpperR25.upper A hx ho
  have hs : Summable (fun i => ‖BisectR25.left A.C X i‖ ^ 2) := by
    simpa only [BisectR25.left,Complex.norm_conj] using hd
  have hb : ∀ j, MemLp (fun t => reflected A.J X t j) 2 volume := fun j => (he j).star
  obtain ⟨f,hf⟩ := IncrementR38.disc A.C _ hs
  obtain ⟨g,hg⟩ := WavesR38.cauchy (ho true) _ hb
  obtain ⟨k,hk⟩ := WavesR38.cauchy (ho false) _ hb
  obtain ⟨p,hp⟩ := Lemma10.pack (P:=Packet24.packet A.C A.J X) f g k
    (Lemma08.packet_phase A hx ho) hf hg hk
  obtain ⟨Z,hZ⟩ := cauchySeq_tendsto_of_complete hp
  exact ⟨Z,p,hZ⟩

theorem canonical (C : Spatial.CuspBasis q) (hx : Space23.Good q X) :
    ∃! Z : Lp ℂ 2 (areaAt q), Converges q (Packet24.packet C (incident q) X) Z := by
  obtain ⟨A,hC,hJ,ho⟩ := FrameR36.obtain_frame C
  obtain ⟨Z,hZ⟩ := limit A ho hx
  rw [hC,hJ] at hZ
  exact ⟨Z,hZ,fun _ h => unique h hZ⟩

def output (C : Spatial.CuspBasis q) (hx : Space23.Good q X) :=
  (canonical C hx).exists.choose

theorem converges (C : Spatial.CuspBasis q) (hx : Space23.Good q X) :
    Converges q (Packet24.packet C (incident q) X) (output C hx) :=
  (canonical C hx).exists.choose_spec

theorem subseq (C : Spatial.CuspBasis q) (hx : Space23.Good q X) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ z ∂areaAt q,
      Tendsto (fun n => Packet24.packet C (incident q) X (φ n) z)
        atTop (𝓝 (output C hx z)) := by
  obtain ⟨p,h⟩ := converges C hx
  exact Lemma06.subseq _ p _ h

#print axioms unique
#print axioms limit
#print axioms canonical
#print axioms converges
#print axioms subseq
end LimitR38
end R38
end GoldbachBelowTwo.Hydra051.Independent
