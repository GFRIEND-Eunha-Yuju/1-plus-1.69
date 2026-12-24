import TermsR34
import Z34U17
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
namespace BoundR34
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x
variable {q : ℕ} [NeZero q] {A : Frame q true} {J : Incident q}
open Review208 TermsR34
set_option maxHeartbeats 580000
theorem entry (J : Incident q) (j l : J.ι) (x : ℝ) (s : HalfPlane) (n : ℕ)
    (i : Cosets (J.hs j)) :
    vals J j l x s n i =
      cosetTerm (J.hs j) (ExplicitR33.curve J l n x) s i / SeedR33.powY n s.val := by
  rw [Lemma17.point]
  rfl

theorem major (J : Incident q) (j l : J.ι) (x : ℝ) (s : HalfPlane) (n : ℕ)
    (i : Cosets (J.hs j)) :
    ‖vals J j l x s n i‖ ≤ ‖cosetTerm (J.hs j) (ExplicitR33.curve J l 0 x) s i‖ := by
  have h0 : cosetTerm (J.hs j) (ExplicitR33.curve J l 0 x) s i = vals J j l x s 0 i := by
    rw [entry]
    simp [SeedR33.powY]
  rw [h0]
  refine Quotient.inductionOn i ?_
  intro γ
  by_cases hc : ent ((J.σ j)⁻¹ * γ.1 * J.σ l) 1 0 = 0
  · rw [TermsR34.diag J j l x s γ hc,TermsR34.diag J j l x s γ hc]
  · rw [TermsR34.sigma,TermsR34.sigma]
    have z0 : LimitR34.z x 0 = hpt x 1 zero_lt_one := by
      apply UpperHalfPlane.coe_injective
      change (x:ℂ) + (VolumeR27.height 0:ℂ) * Complex.I = (x:ℂ) + ((1:ℝ):ℂ) * Complex.I
      rw [Lemma17.height_zero]
    have eq (σ : SL2R) : LimitR34.ratio σ x s 0 =
        ((σ • hpt x 1 zero_lt_one : ℍ).im : ℂ)^s.val := by
      simp [LimitR34.ratio,z0,SeedR33.powY]
    rw [eq]
    exact LimitR34.bound _ _ _ _ hc (Lemma17.height_ge n)

theorem total (J : Incident q) (j l : J.ι) (x : ℝ) (s : HalfPlane) (n : ℕ) :
    HasSum (vals J j l x s n)
      (J.E j (ExplicitR33.curve J l n x) s.1 / SeedR33.powY n s.val) :=
  by
    have he : vals J j l x s n = fun i => cosetTerm (J.hs j)
        (ExplicitR33.curve J l n x) s i / SeedR33.powY n s.val :=
      funext (entry J j l x s n)
    rw [he]
    exact ((J.cont j (ExplicitR33.curve J l n x)).2 s).div_const (SeedR33.powY n s.val)

#print axioms entry
#print axioms major
#print axioms total
end BoundR34
end R34
end GoldbachBelowTwo.Hydra051.Independent
