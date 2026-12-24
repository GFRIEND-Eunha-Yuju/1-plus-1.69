import EisR31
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
namespace DeriveR31
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x
variable {q : ℕ} [NeZero q] {A : Frame q true} {ι : Type} [Fintype ι] {S T : Set ℝ}
open EdgeR27 LimitPairR27 RealizationR27 LocalBoundR26
structure Inputs (A : Frame q true) where
  b : RawR31.Exterior A
  eigen : EisR31.Eigen A
  pair : ∀ S, Band S → ∀ j k, ∀ᵐ p ∂sqμ S, EdgeR27.Green A.J b.a
    (RealizationR27.E A.J j p.1) (RealizationR27.E A.J k p.2) ((p.1:ℂ)^2 - (p.2:ℂ)^2)
  cusp : ∀ i j, ∀ᵐ t : ℝ, 0 < t → EdgeR27.Green A.J b.a
    (RealizationR27.E A.J j t) (A.C.form i) (Complex.ofReal ((1/4:ℝ)+t^2 - A.C.ev i))

variable (e : Inputs A)
theorem pair : RawR31.MainGreen e.b := by
  intro S hs j k
  filter_upwards [e.pair S hs j k, R26.Lemma04.mem_prod S hs.seg.1,
      CrossR31.first (S:=S) (ae_restrict_of_ae (EisR31.trace e.b e.eigen j)),
      CrossR31.second (S:=S) (ae_restrict_of_ae (EisR31.trace e.b e.eigen k))] with p hg hp ht hu
  have L := JetsR28.limit A.J _ _ _ _ _ _ (ht (ScatterR26.positive hs hp.1))
    (hu (ScatterR26.positive hs hp.2))
  refine L.congr' ?_
  filter_upwards [hg] with N hn
  rw [hn]
  rfl

theorem cusp : RawR31.CuspGreen e.b := by
  intro i j
  have hnull : ∀ᵐ t : ℝ, t ≠ Real.sqrt (A.C.ev i-1/4) := by simp [ae_iff]
  filter_upwards [e.cusp i j,EisR31.trace e.b e.eigen j,hnull] with t hg ht hx hp
  have hd : (1/4:ℝ)+t^2-A.C.ev i ≠ 0 := by
    intro hz
    apply hx
    rw [show A.C.ev i-1/4 = t^2 from by linarith, Real.sqrt_sq hp.le]
  apply EdgeR27.zero_limit (Complex.ofReal_ne_zero.mpr hd)
  have L := JetsR28.limit A.J _ _ _ _ _ _ (ht hp) (TransferR28.cusp A i)
  simp only [map_zero,mul_zero,sub_zero,Finset.sum_const_zero] at L
  refine L.congr' ?_
  filter_upwards [hg hp] with N hn
  exact hn.symm
#print axioms pair
#print axioms cusp
end DeriveR31
end R31
end GoldbachBelowTwo.Hydra051.Independent
