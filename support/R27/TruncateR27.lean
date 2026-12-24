import ChartR27
import CutoffR27
import Z27U03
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
namespace R27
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
namespace TruncateR27
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x
variable {q : ℕ} [NeZero q] {A : Frame q true} {ι : Type} [Fintype ι] {S T : Set ℝ}
open AtlasR27 ChartR27 CutoffR27
attribute [local instance] Atlas.sf AtlasR27.sf
variable (a : Atlas q ι) (N : ℕ)
def strip (F : ℍ → ℂ) (r : Base ι) (x : ℝ) := F (a.z (r,x))
def rem (F : ℍ → ℂ) (r : Base ι) (x : ℝ) := strip a F r x - avg a F r

theorem model (F : ℍ → ℂ) :
    ∀ᵐ r ∂μ a N, ∀ᵐ x ∂CollarR26.dx, cut a N F (a.z (r,x)) = rem a F r x := by
  filter_upwards [coords a N] with r hr
  filter_upwards [hr.2] with x hx
  rw [horizontal a N F hx, if_neg (not_le.mpr hr.1)]
  rfl

theorem mean (F : ℍ → ℂ) (h : ∀ᵐ r ∂a.ν, Integrable (strip a F r) CollarR26.dx) :
    zero_mean (ChartR27.collar a N) (cut a N F) := by
  change ∀ᵐ r ∂μ a N, (∫ x, cut a N F (a.z (r,x)) ∂CollarR26.dx) = 0
  filter_upwards [ae_restrict_of_ae h,model a N F] with r hi he
  exact (integral_congr_ae he).trans (Lemma03.subtract_mean _ hi)

theorem constant (M : ℕ) (F : ℍ → ℂ) :
    constant_tail (ChartR27.collar a M) (cut a N F - cut a M F) := by
  change ∀ᵐ r ∂μ a M, ∃ w, ∀ᵐ x ∂CollarR26.dx, (cut a N F - cut a M F) (a.z (r,x)) = w
  filter_upwards [coords a M] with r hr
  refine ⟨avg a F r - (if r.2 ≤ N then 0 else avg a F r),?_⟩
  filter_upwards [hr.2] with x hx
  rw [Pi.sub_apply,horizontal a N F hx,horizontal a M F hx,if_neg (not_le.mpr hr.1)]
  abel
#print axioms model
#print axioms mean
#print axioms constant
end TruncateR27
end R27
end GoldbachBelowTwo.Hydra051.Independent
