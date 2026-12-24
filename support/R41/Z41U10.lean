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
namespace Lemma10
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x

-- The representative calculation of R23.Unfold23.term for an arbitrary incident cusp.
private theorem term_eq {q : ℕ} [NeZero q] (J : Incident q) (j : J.ι)
    {G : ℍ → ℂ} (hi : Space23.invariant q G) (s : HalfPlane) (z : ℍ)
    (i : Cosets (J.hs j)) :
    ((Cosets21.point i z).im : ℂ) ^ s.val * conj (G (J.σ j • Cosets21.point i z)) =
      cosetTerm (J.hs j) z s i * conj (G z) := by
  have h : J.σ j • Cosets21.point i z = i.out.val • z := by
    unfold Cosets21.point
    rw [mul_smul, smul_inv_smul]
  rw [h, hi _ i.out.property]
  exact congrArg (fun t => cosetTerm (J.hs j) z s t * conj (G z)) (Quotient.out_eq i)

theorem sum {q : ℕ} [NeZero q] (J : Incident q) (j : J.ι)
    {G : ℍ → ℂ} (hi : Space23.invariant q G) (s : HalfPlane) (z : ℍ) :
    HasSum (fun i : Cosets (J.hs j) =>
      ((Cosets21.point i z).im : ℂ) ^ s.val * conj (G (J.σ j • Cosets21.point i z)))
      (J.E j z s.val * conj (G z)) := by
  exact (((J.cont j z).2 s).mul_right (conj (G z))).congr_fun (term_eq J j hi s z)

#print axioms sum

theorem major {q : ℕ} [NeZero q] (J : Incident q) (j : J.ι)
    {G : ℍ → ℂ} (hi : Space23.invariant q G) (s w : HalfPlane)
    (hw : w.val = (s.val.re : ℂ)) (z : ℍ) :
    HasSum (fun i : Cosets (J.hs j) =>
      ‖((Cosets21.point i z).im : ℂ) ^ s.val * conj (G (J.σ j • Cosets21.point i z))‖)
      ((J.E j z w.val).re * ‖G z‖) := by
  refine ((R34.Lemma11.positive J j s w hw z).mul_right ‖G z‖).congr_fun ?_
  intro i
  rw [term_eq J j hi s z i, norm_mul, Complex.norm_conj]

#print axioms major

end Lemma10
end R41
end GoldbachBelowTwo.Hydra051.Independent
