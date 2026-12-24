import DecomposeR27
import VolumeR27
import BalanceR27
import Z27U23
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
namespace ShellR27
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x
variable {q : ℕ} [NeZero q] {A : Frame q true} {ι : Type} [Fintype ι] {S T : Set ℝ}
open AtlasR27 DecomposeR27 CutoffR27 VolumeR27 BalanceR27
variable (P : Scattering ι) (j k : ι) (t s : ℝ)
theorem volume_pair (M N : ℕ) (hm : M ≤ N) :
    (∫ r in AnnulusR27.band M N, avg0 P j t r * conj (avg0 P k s r) ∂cyl ι) =
    ∑ l, ∫ x in (M:ℝ)..N, stripMain P j k t s l x := by
  let e := (Fintype.equivFin ι).symm
  let f := fun l => stripMain P j k t s (e l)
  have H := Lemma23.shell f (a := (M:ℝ)) (b := (N:ℝ)) (by positivity)
    (by exact_mod_cast hm) (fun l => nice P j k t s (e l) M N)
  unfold cyl
  rw [Lemma24.weighted _ Prod.snd measurable_snd]
  refine Eq.trans (integral_congr_ae ?_) (Eq.trans H ?_)
  · filter_upwards with r
    exact VolumeR27.cancel P j k t s r
  · exact Equiv.sum_comp e (fun l => ∫ x in (M:ℝ)..N, stripMain P j k t s l x)

theorem boundary (a : Atlas q ι) (ha : a.ν = cyl ι)
    (F G : ℍ → ℂ)
    (hF : ∀ᵐ r ∂a.ν, avg a F r = avg0 P j t r)
    (hG : ∀ᵐ r ∂a.ν, avg a G r = avg0 P k s r)
    (M N : ℕ) (hm : M ≤ N) :
    ((t:ℂ)^2 - (s:ℂ)^2) * DecomposeR27.main a M N F G =
      FluxR26.flux P j k N t s - FluxR26.flux P j k M t s := by
  unfold DecomposeR27.main AnnulusR27.slice
  rw [← BalanceR27.difference P j k t s M N, ← volume_pair P j k t s M N hm, ← ha]
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae hF,ae_restrict_of_ae hG] with r h1 h2
  rw [h1,h2]

#print axioms volume_pair
#print axioms boundary
end ShellR27
end R27
end GoldbachBelowTwo.Hydra051.Independent
