import LimitR38
import Z38U12
import Z38U13
import Z38U14
import Z38U15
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
namespace MixedR38
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x
variable {q : ℕ} [NeZero q] {A : Frame q true} {J : Incident q}
open R23.Columns23 R23.Parse23 R21.Cell24
open R33.FixedR33
variable {X Y : ℍ → ℂ} {F H : ℝ → ℂ}
set_option maxHeartbeats 500000

open LimitR38
def rhs (C : Spatial.CuspBasis q) (J : Incident q) (X Y : ℍ → ℂ) : ℂ :=
  (∑' i, conj (d C X i) * d C Y i) +
    (1/(4*Real.pi):ℂ) * (∫ t : ℝ, ∑ j, conj (e J X t j) * e J Y t j)

theorem truncated (C : Spatial.CuspBasis q) (hx : Space23.Good q X)
    (hy : Space23.Good q Y) (hk : Small24.CompactMod q Y) (N : ℕ) :
    (∫ z, Packet24.packet C (incident q) X N z * conj (Y z) ∂areaAt q) =
      (∑ i ∈ Finset.range N, conj (d C X i) * d C Y i) +
      (1/(4*Real.pi):ℂ) * (∫ t in Icc (-(N:ℝ)) N,
        ∑ j, conj (e (incident q) X t j) * e (incident q) Y t j) := by
  obtain ⟨A,hC,hJ,_⟩ := FrameR36.obtain_frame C
  have eq := Lemma14.cross A hy N (Lemma13.fubini hJ hx hy hk N)
  rw [hC,hJ] at eq
  exact eq

/-- Mixed identity with the actual spatial limit in the first column. -/
theorem cross (C : Spatial.CuspBasis q) (hx : Space23.Good q X)
    (hy : Space23.Good q Y) (hk : Small24.CompactMod q Y) :
    rhs C (incident q) X Y = ∫ z, output C hx z * conj (Y z) ∂areaAt q := by
  obtain ⟨hd,he,_⟩ := FrameR36.upper C hx
  obtain ⟨hp,hr,_⟩ := FrameR36.upper C hy
  obtain ⟨p,hl⟩ := LimitR38.converges C hx
  exact tendsto_nhds_unique ((Lemma15.spectral _ _ _ _ hd hp he hr).congr'
    (Eventually.of_forall (fun n => (truncated C hx hy hk n).symm)))
    (Lemma12.paired _ p _ hl Y hy.two)

theorem residual (C : Spatial.CuspBasis q) (hx : Space23.Good q X)
    (hy : Space23.Good q Y) (hk : Small24.CompactMod q Y) :
    (∫ z, X z * conj (Y z) ∂areaAt q) - rhs C (incident q) X Y =
    (∫ z, (X z - output C hx z) * conj (Y z) ∂areaAt q) := by
  rw [cross C hx hy hk]
  simp only [sub_mul]
  exact (integral_sub (f:=fun z => X z * conj (Y z)) (g:=fun z => output C hx z * conj (Y z))
    (hx.two.integrable_mul hy.two.star)
    ((Lp.memLp (output C hx)).integrable_mul hy.two.star)).symm

#print axioms truncated
#print axioms cross
#print axioms residual
end MixedR38
end R38
end GoldbachBelowTwo.Hydra051.Independent
